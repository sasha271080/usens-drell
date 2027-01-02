/**
  ******************************************************************************
  * @file    mc.c
  * @brief   Ядро контроллера ДПТ — каскадная структура управления.
  *
  *        ┌──────────┐  rpm_ref  ┌──────────────┐  i_ref  ┌────────────┐ duty
  *  PA2 → │  рампа   │──────────▶│ контур       │────────▶│ контур     │────▶ ШИМ
  *        │ уставки  │           │ СКОРОСТИ ПИД │  клип   │ ТОКА  ПИ   │
  *        └──────────┘           └──────────────┘    ▲    └────────────┘
  *                                      ▲            │           ▲
  *                                 rpm_meas      PA3 / защиты   i_meas
  *                                 (энкодер)                   (PA0-PA1)
  *
  *  Смысл переделки: внешний контур больше НЕ управляет ШИМ напрямую. Он
  *  просит ТОК. Ток — это момент, поэтому «ограничение момента»,
  *  «пусковой ток» и «тяговый режим» становятся одним и тем же действием —
  *  клипом уставки тока. Пусковой ток ограничен по построению, а не
  *  таймерами и min-селекторами.
  ******************************************************************************
  */

#include "main.h"
#include "mc.h"
#include "mc_wifi.h"
#include "enc_abs.h"
#include "usbd_cdc_if.h"
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>

/* Версия прошивки MCU для телеметрии (mfw): семейство + номер сборки.
   При каждом изменении прошивки увеличивать MCU_FW_VERSION. */
#define MCU_FW_VERSION "1.13"
#define MCU_FW "drell1-" MCU_FW_VERSION

extern ADC_HandleTypeDef hadc1;
extern TIM_HandleTypeDef htim1;

/* ==========================================================================
 *  БУФЕР АЦП
 *
 *  ИСПРАВЛЕНА ГОНКА. Раньше DMA работал в CIRCULAR и непрерывно писал в
 *  буфер, а process_frame() читал этот же буфер целиком — первые отсчёты
 *  кадра затирались прямо во время расчёта. Теперь обрабатывается та
 *  половина, в которую DMA в данный момент НЕ пишет.
 * ========================================================================== */
volatile uint32_t mc_adc_buf[ADC_BUF_LEN];

static volatile uint8_t  half_ready = 0;
static volatile uint8_t  full_ready = 0;
static volatile uint16_t adc_seq = 0;       /* сколько полубуферов выдал DMA */
static uint16_t          adc_seq_seen = 0;  /* сколько обработал главный цикл */
static volatile uint32_t adc_overrun = 0;   /* не успели обработать */

/* ==========================================================================
 *  ВРЕМЯ: TIM2 расширен до 32 бит
 *
 *  Раньше период энкодера считался по 16-битному TIM2->CNT: на оборотах
 *  ниже ~15 об/мин счётчик переполнялся и rpm вычислялся из мусора.
 * ========================================================================== */
static volatile uint32_t tim2_high = 0;

void mc_tim2_overflow(void)
{
  tim2_high++;
}

uint32_t mc_us(void)
{
  uint32_t h, cnt;
  uint32_t pm = __get_PRIMASK();
  __disable_irq();

  cnt = TIM2->CNT;
  h   = tim2_high;

  /* ВАЖНО: проверка UIF, а не сравнение tim2_high до/после.
     Мы можем быть внутри EXTI энкодера (приоритет 0), который перебивает
     TIM2 (приоритет 1) — обработчик переполнения ЗАПУСТИТЬСЯ НЕ МОЖЕТ,
     и tim2_high гарантированно отстаёт. Сравнение h1!=h2 этот случай не
     видит (оба чтения дают одно старое значение), время прыгает назад на
     65536 мкс, в mc_enc_edge беззнаковое вычитание даёт период ~4.29e9,
     кольцо забивается мусором и rpm залипает на нуле -> ложный TRIP_ENC. */
  if (TIM2->SR & TIM_SR_UIF)
  {
    cnt = TIM2->CNT;   /* мог обнулиться между строками — перечитываем */
    h++;
  }

  if (!pm) __enable_irq();
  return (h << 16) | cnt;
}

/* ==========================================================================
 *  ЭНКОДЕР: M/T-метод
 *
 *  Было: rpm = 1e6 / период_одного_импульса, пересчёт только по фронту.
 *  Две беды — шум квантования на малых оборотах и, главное, ЗАМИРАНИЕ
 *  показаний при остановке вала (фронтов нет -> rpm_meas навсегда держит
 *  последнее значение, регулятор считает, что мотор крутится).
 *
 *  Стало:
 *    - в прерывании только накопление: счётчик импульсов и суммарное время;
 *    - расчёт в контуре скорости: rpm = 60e6 * N / (PPR * dt);
 *    - фронтов не было дольше ENC_TIMEOUT_US — обороты 0, честно;
 *    - между фронтами показание сползает вниз по физическому потолку.
 * ========================================================================== */
/* ==========================================================================
 *  ЭНКОДЕР: M/T-метод с кольцевым буфером на ПОЛНЫЙ ОБОРОТ
 *
 *  Проблема исходного кода: окно ~12 мс ловило случайный кусок периода
 *  биения диска (осевое качание в оптопаре). Биение повторяется раз за
 *  оборот — это синусоида, и её интеграл за период равен нулю.
 *  Усреднение ровно по ENC_PPR импульсам (полный оборот) убирает биение
 *  тождественно, без калибровки и без фазовой привязки.
 * ========================================================================== */
static volatile uint32_t enc_ring[ENC_PPR];   /* кольцо периодов */
static volatile uint32_t enc_ring_sum = 0;    /* сумма периодов в кольце */
static volatile uint8_t  enc_ring_cnt = 0;    /* сколько накоплено (до 60) */
static volatile uint8_t  enc_ring_idx = 0;    /* индекс записи */
static volatile uint8_t  enc_med_cnt = 0;     /* принято периодов после таймаута (до 3) */
static volatile uint8_t  enc_anom_cnt = 0;    /* подряд аномальных периодов */
static volatile uint32_t enc_last_us = 0;
static volatile uint8_t  enc_first   = 1;
static volatile uint32_t enc_glitch  = 0;
static volatile uint32_t enc_good    = 0;
static volatile uint32_t enc_gl_timeout = 0;  /* период > ENC_TIMEOUT_US   */
static volatile uint32_t enc_gl_short   = 0;  /* период < ENC_MIN_PULSE_US */
static volatile uint32_t enc_gl_width   = 0;  /* ширина импульса вне допуска */
static volatile uint32_t enc_gl_anom    = 0;  /* антиглитч кольца          */
static volatile uint32_t enc_last_d     = 0;  /* последний принятый период, мкс */
static volatile uint8_t  enc_med_active = 0;  /* 1 = работает медиана 3     */
static volatile uint8_t  enc_moved      = 0;  /* привод уже вращался с пуска */
static volatile uint8_t  enc_reason     = 0;  /* 0 нет; 1 обрыв на ходу; 2 вне диапазона; 3 пуск не подтв.; 4 потеря скорости при насыщении (docs/15) */

/* --- Диагностика энкодера для телеметрии и панели -------------------- */
uint32_t mc_get_enc_age_us(void) { return mc_us() - enc_last_us; }
uint32_t mc_get_enc_period_us(void) { return enc_last_d; }
uint32_t mc_get_enc_med_active(void) { return enc_med_active; }
uint32_t mc_get_enc_reason(void) { return enc_reason; }
uint32_t mc_get_enc_gl(uint8_t k)
{
  switch (k)
  {
    case 0u: return enc_gl_timeout;
    case 1u: return enc_gl_short;
    case 2u: return enc_gl_width;
    default: return enc_gl_anom;
  }
}

/* EW — целевое окно усреднения периода, мкс. Было жёстко 60000 с полом
   в 4 периода: на 60 об/мин это 67 мс задержки и просадка под нагрузкой,
   которую контур физически не успевает отработать. 6000 = 1..2 периода. */
volatile uint32_t enc_win_us = 6000;

/* --- измерение по ЦЕНТРАМ прорезей ------------------------------------
   У щелевого датчика плавает ШИРИНА импульса (порог компаратора, засветка,
   фреза, RC на входе), а не положение прорези. Всё это симметрично
   раздвигает/сжимает края, центр прорези при этом стоит — он задан
   делением окружности на ЧПУ. Меряем разность соседних центров:
   постоянный сдвиг в разности исчезает, остаётся честная геометрия.
   ENC_USE_CENTER в mc.h: 1 = метод центров, 0 = старый (по нарастающим). */
static volatile uint32_t enc_t_rise    = 0;   /* время нарастающего фронта */
static volatile uint8_t  enc_have_rise = 0;   /* фронт поймали, ждём спад  */
static volatile uint32_t enc_prev_ctr  = 0;   /* центр предыдущей прорези  */
static volatile uint8_t  enc_have_ctr  = 0;   /* есть с чем сравнивать     */
static volatile uint32_t enc_last_w    = 0;   /* ширина, для диагностики   */

/* --- Тестовая инъекция периодов энкодера (стендовая проверка фильтров) --
   0 = ВЫКЛЮЧЕНО: блок не компилируется, штатная работа и размер не меняются.
   1 = включено: вместо реального периода берётся синтетическая
   последовательность enc_test_seq (мкс) — можно «прокрутить» помехи
   (лишний фронт, потерянный фронт, дребезг) без реального датчика.
   Включать ТОЛЬКО в тестовой сборке (gcc -DENC_TEST_INJECT=1). */
#ifndef ENC_TEST_INJECT
#define ENC_TEST_INJECT 0
#endif
#if ENC_TEST_INJECT
static const uint32_t enc_test_seq[] =
  { 4310u, 4310u, 2155u, 2155u, 4310u, 4310u, 8620u, 4310u };
static uint16_t enc_test_i = 0u;
#endif

/* Приём готового периода в кольцо. Логика НЕ ИЗМЕНЕНА — это дословно
   прежний блок из mc_enc_edge, только период приходит параметром,
   а не вычисляется внутри. */
static void enc_push_period(uint32_t d, uint32_t now)
{
#if ENC_TEST_INJECT
  /* Подмена периода синтетикой: проверяем фильтры без реальных помех. */
  d = enc_test_seq[enc_test_i % (uint16_t)(sizeof(enc_test_seq) /
                                           sizeof(enc_test_seq[0]))];
  enc_test_i++;
#endif
  if (d > ENC_TIMEOUT_US)
  {
    /* Таймаут = вал стоит. Метрики принятого периода НЕ трогаем: иначе
       eage/eok «омолаживались» бы на каждом пустом такте, и таймер обрыва
       (по возрасту enc_last_us) никогда не набирался. */
    enc_glitch++; enc_gl_timeout++;
    enc_med_cnt = 0;                   /* после остановки медиана только по новым */
    return;
  }

  if (d < ENC_MIN_PULSE_US)
  {
    enc_glitch++; enc_gl_short++;      /* дребезг: период не принимаем */
    return;
  }

  /* Антиглитч. Различаем две аномалии:
       * КОРОТКИЙ период (<= половины среднего) — физически мгновенный
         скачок оборотов вдвое, всегда лишний фронт-помеха. Ловим на ВСЕХ
         оборотах: на низах пара подряд идущих полупериодов от одного
         лишнего фронта обходила медиану трёх (медиана двух половин = пол).
       * ДЛИННЫЙ период (> 1.5 среднего) — потерянный фронт. На низах это
         может быть честное торможение (жёсткий фильтр мешал бы трогаться),
         поэтому ловим только на верхах (средний период < 3 мс, >~333 об/мин).
     После 8 аномалий подряд кольцо перезаливается новым периодом — это
     выпускает реальный большой разгон/торможение, не залипая на старом. */
  if (enc_ring_cnt >= ENC_PPR && enc_ring_sum > 0u)
  {
    uint32_t avg = enc_ring_sum / ENC_PPR;
    /* Порог 1.5, а не 2: потерянный фронт даёт период РОВНО вдвое больше,
       и условие "> avg*2" его пропускало. После этого обороты на один
       отсчёт падали вдвое, а контур влуплял скважность до 50 %.
       Проверено на стенде: срабатывания защиты на 1470 об/мин прекратились. */
    uint8_t short_anom = (d * 2u <= avg);           /* d <= avg/2 */
    uint8_t long_anom  = (avg < 3000u) && (d > (avg * 3u) / 2u);

    if (short_anom || long_anom)
    {
      enc_anom_cnt++;

      if (enc_anom_cnt >= 8u)
      {
        /* Реальный большой разгон/торможение: принимаем новый период и
           перезаливаем кольцо. Это ПРИНЯТЫЙ период — обновляем метрики. */
        enc_anom_cnt = 0;
        for (uint8_t i = 0; i < ENC_PPR; i++)
          enc_ring[i] = d;
        enc_ring_sum = (uint32_t)ENC_PPR * d;
        enc_ring_idx = 0;
        enc_good++;
        enc_last_us = now;
        enc_last_d  = d;
        if (enc_med_cnt < 3u) enc_med_cnt++;
        return;
      }

      /* Отброшенный период: и короткий, и длинный считаем аномалией.
         slowing (длинный) раньше молча не попадал в счётчики — теперь виден. */
      enc_glitch++; enc_gl_anom++;
      return;
    }
    else enc_anom_cnt = 0;
  }

  /* Период ПРИНЯТ. Только здесь обновляем «возраст фронта» и метрики:
     eok/eper/eage отражают именно принятые периоды, а серия отброшенных
     не сбрасывает таймер обрыва — возраст enc_last_us продолжает расти. */
  enc_good++;
  enc_last_us = now;
  enc_last_d  = d;

  /* кольцевой буфер периодов: полный оборот = ровно ENC_PPR шт */
  uint32_t old = enc_ring[enc_ring_idx];
  enc_ring[enc_ring_idx] = d;
  enc_ring_sum += d - old;
  if (enc_ring_cnt < ENC_PPR) enc_ring_cnt++;
  if (enc_med_cnt < 3u) enc_med_cnt++;
  enc_ring_idx = (enc_ring_idx + 1u) % ENC_PPR;
}

void mc_enc_edge(void)
{
  if (enc_src) return;      /* EA1: абсолютный MT6701; фронты PB5 не учитываем */
  uint32_t now = mc_us();

#if ENC_USE_CENTER

  /* Уровень читаем сразу: EXTI на оба фронта не говорит, какой именно
     это был, а на 2500 об/мин полка длится ~200 мкс — успеваем. */
  uint8_t level = (GPIOB->IDR & GPIO_PIN_5) ? 1u : 0u;

  if (level)
  {
    /* Начало прорези. Период ещё не готов — только запоминаем момент.
       Если предыдущий спад потерян, затираем старое: пропустим одну
       прорезь, следующий период окажется двойным и его поймает фильтр
       аномалий. Само вылечится. */
    enc_t_rise    = now;
    enc_have_rise = 1u;
    return;
  }

  /* Конец прорези. */
  if (!enc_have_rise) return;          /* спад без начала — игнорируем */
  enc_have_rise = 0u;

  uint32_t w = now - enc_t_rise;       /* ширина импульса */
  if (w < ENC_MIN_WIDTH_US || w > ENC_TIMEOUT_US)
  {
    enc_glitch++; enc_gl_width++;
    return;
  }
  enc_last_w = w;

  /* СЕРЕДИНА прорези: w уже разность, прибавление к enc_t_rise корректно
     в беззнаковой арифметике даже через границу 32 бит. */
  uint32_t ctr = enc_t_rise + (w >> 1);

  if (!enc_have_ctr)
  {
    enc_prev_ctr = ctr;
    enc_have_ctr = 1u;
    enc_last_us  = now;
    enc_first    = 0u;
    return;
  }

  uint32_t d = ctr - enc_prev_ctr;
  enc_prev_ctr = ctr;   /* двигаем ВСЕГДА, даже если период отбракуют */
  enc_push_period(d, now);

#else   /* старый способ: по нарастающим фронтам */

  if (enc_first) { enc_first = 0u; enc_last_us = now; return; }
  enc_push_period(now - enc_last_us, now);

#endif
}

/* Скользящая статистика качества датчиков.
   Было: счётчики только росли и никогда не сбрасывались, поэтому один
   плохой контакт при включении держал аварийную индикацию до перезагрузки. */
static uint32_t enc_glitch_win = 0, enc_good_win = 0, enc_stat_us = 0;
static uint32_t pot_glitch_win = 0;

static int32_t enc_read_rpm(void)
{
  uint32_t cnt;
  __disable_irq();
  cnt = enc_ring_cnt;
  __enable_irq();

  uint32_t since = mc_us() - enc_last_us;

  if (since > ENC_TIMEOUT_US)
    return 0;                          /* вал стоит — без вариантов */
  if (cnt == 0u)
    return 0;                          /* ещё нет ни одного принятого периода */

  int32_t rpm = 0;
  {
    /* Окно усреднения задаётся EW (см. enc_win_us).
       На высоких оборотах в окно влезает весь оборот — биение диска
       гасится ровно как раньше. На низких берём один-два периода:
       при 100 об/мин полный оборот это 600 мс запаздывания. */
    __disable_irq();
    uint8_t  idx  = enc_ring_idx;
    uint32_t last = enc_ring[(idx + ENC_PPR - 1u) % ENC_PPR];
    uint8_t  mcnt = enc_med_cnt;
    uint32_t med3 = 0u;
    if (mcnt >= 3u)
    {
      uint32_t a = last;
      uint32_t b = enc_ring[(idx + ENC_PPR - 2u) % ENC_PPR];
      uint32_t c = enc_ring[(idx + ENC_PPR - 3u) % ENC_PPR];
      uint32_t t;
      if (a > b) { t = a; a = b; b = t; }
      if (b > c) { t = b; b = c; c = t; }
      if (a > b) { t = a; a = b; b = t; }
      med3 = b;
    }
    __enable_irq();

    /* На низах (период >= 3 мс, ниже ~333 об/мин) кольцевой антиглитч
       отключён. Берём медиану трёх последних принятых периодов: одиночный
       сдвоенный/укороченный период отбрасывается, реальное изменение
       скорости подтверждается двумя периодами. Задержка ~один период
       (4.3 мс на 232 об/мин); выше 333 об/мин путь не меняется. */
    uint8_t use_med3 = (mcnt >= 3u && med3 >= 3000u) ? 1u : 0u;
    if (use_med3) last = med3;
    enc_med_active = use_med3;

    uint32_t win = (enc_win_us > 0u) ? enc_win_us : 60000u;
    uint32_t n = (last > 0u) ? (win / last) : (uint32_t)ENC_PPR;
    if (n < 1u)                n = 1u;
    if (n > (uint32_t)ENC_PPR) n = ENC_PPR;
    if (n > (uint32_t)cnt)     n = cnt;

    /* Сумму считаем БЕЗ запрета прерываний.
       Раньше здесь стоял цикл под __disable_irq(): до 60 итераций с делением
       по модулю внутри — это десятки микросекунд, и всё это время фронт
       энкодера ждал. На 4000 об/мин фронт приходит каждые 120 мкс, так что
       ожидание регулярно попадало на фронт, и метка времени ставилась позже.
       На стенде доля выбросов периода падала с 9 % до 2,8 %.
       Каждый элемент кольца — выровненное 32-битное слово, читается атомарно:
       если прерывание обновит слот во время чтения, получим либо старое,
       либо новое значение, но в обоих случаях настоящий период. */
    uint32_t s = 0;
    if (use_med3)
    {
      n = 1u;
      s = med3;
    }
    else
    {
      uint8_t  j = idx;
      for (uint32_t i = 0; i < n; i++)
      {
        if (j == 0u) j = ENC_PPR;      /* шаг назад по кольцу без деления */
        j--;
        s += enc_ring[j];
      }
    }

    if (s > 0)
      rpm = (int32_t)((60000000ULL * n) / ((uint64_t)ENC_PPR * s));
  }

  /* Физический потолок: показание не может превышать предел, задаваемый
     временем с последнего фронта — отсекает выброс от сдвоенных импульсов */
  if (since > 0 && rpm > 0)
  {
    int32_t cap = (int32_t)(60000000ULL / ((uint64_t)ENC_PPR * since));
    if (rpm > cap) rpm = cap;
  }
  if (rpm > RPM_MAX * 2) rpm = RPM_MAX * 2;
  return rpm;
}

/* Размах периодов в кольце, в промилле от среднего (биение за оборот).
   0 = идеальный диск, 100 = разброс 10 %. Выводится в телеметрию. */
static uint32_t enc_spread_pct(void)
{
  uint32_t mn = 0xFFFFFFFFu, mx = 0u, s = 0u, nz = 0u;
  uint32_t pm = __get_PRIMASK();
  __disable_irq();
  for (uint8_t i = 0; i < ENC_PPR; i++)
  {
    uint32_t p = enc_ring[i];
    if (p == 0u) continue;
    nz++;
    if (p < mn) mn = p;
    if (p > mx) mx = p;
    s += p;
  }
  if (!pm) __enable_irq();
  if (nz < 2u || s == 0u) return 0u;
  uint32_t avg = s / nz;
  if (avg == 0u) return 0u;
  return (uint32_t)(((uint64_t)(mx - mn) * 1000u) / avg);
}

/* Геттеры для mc_disp.c: статические переменные не видны из другого файла. */
uint32_t mc_get_adc_overrun(void) { return adc_overrun; }
int32_t  mc_get_enc_spread_pct(void) { return (int32_t)enc_spread_pct(); }

/* Счётчики дребезга за последнюю секунду. Сырые enc_glitch/enc_good
   обнуляются каждую секунду, поэтому наружу отдаём именно _win-снимок:
   иначе поймаем случайную фазу. Читаются в телеметрии (eg, eok). */
uint32_t mc_get_enc_glitch(void) { return enc_glitch_win; }
uint32_t mc_get_enc_good(void)   { return enc_good_win; }

/* Скважность прорези в промилле: 500 = прорезь равна перемычке.
   Сильное отклонение от 500 — прямое доказательство, что ширина и период
   не совпадают, то есть метод центров работает не зря. */
uint32_t mc_get_enc_duty(void)
{
  uint32_t w = enc_last_w;
  uint32_t avg = (enc_ring_cnt >= ENC_PPR) ? (enc_ring_sum / ENC_PPR) : 0u;
  if (avg == 0u) return 0u;
  return (uint32_t)(((uint64_t)w * 1000u) / avg);
}

/* ==========================================================================
 *  ФИЛЬТРЫ
 *
 *  Всё в масштабе x256. Было: `x += (new - x) / 4` на целых, и при разнице
 *  меньше 4 приращение обнулялось — фильтр замирал ровно там, где нужна
 *  точность (малая ошибка). Тот же дефект был в интерполяции
 *  коэффициентов: `kp += (target - kp) / 8` никогда не доходил до цели.
 * ========================================================================== */
#define FX 8                           /* дробных бит */
#define TO_FX(x)   ((int32_t)(x) << FX)
#define FROM_FX(x) ((x) >> FX)

static inline int32_t lp_fx(int32_t state_fx, int32_t input, int32_t shift)
{
  return state_fx + ((TO_FX(input) - state_fx) >> shift);
}

static inline int32_t clamp(int32_t v, int32_t lo, int32_t hi)
{
  return (v < lo) ? lo : ((v > hi) ? hi : v);
}

/* ==========================================================================
 *  СОСТОЯНИЕ
 * ========================================================================== */
volatile int32_t  mc_rpm_meas = 0;
/* Скорость по энкодеру отдельной цепочкой: защиты берут её, а не тот
   источник, по которому идёт управление. */
volatile int32_t  mc_rpm_enc = 0;
volatile int32_t  mc_rpm_set  = 0;
volatile int32_t  mc_i_meas   = 0;

/* --- Быстрый след срыва --------------------------------------------------
   36 слотов по 8 блоков (~2.2 мс). Держим 8 отсчётов предыстории и 20 после
   триггера — в кадр уходят 28. Триггер — подтверждённый провал тока
   (нагрузку убрали) или сброс скважности при включённом мосте (P12).
   После триггера след ЗАМОРАЖИВАЕТСЯ: пока идёт выдача, кольцо не
   перезаписывается, иначе панель видит скользящее окно, а не событие. */
#define FAST_SLOTS 72u
#define FAST_PRE   12u
#define FAST_POST  60u
#define FAST_N     (FAST_PRE + FAST_POST)   /* 72 в кадре, двумя частями */
#define FAST_DIV   37u                      /* 37 блоков ≈ 10.1 мс, окно ~0.73 с */
static int16_t    fast_trace[FAST_SLOTS][5];
static uint16_t   fast_seq  = 0u;         /* номер следа для склейки частей */
static uint8_t    fast_pos  = 0u;
static uint8_t    fast_fill = 0u;         /* сколько отсчётов ещё пишем после триггера */
static uint8_t    fast_trig = 0u;         /* индекс триггерного отсчёта */
static uint8_t    fast_drop = 0u;         /* подтверждение провала тока */
static uint8_t    fast_zero = 0u;         /* подтверждение duty = 0 */
static uint8_t    fast_ready = 0u;        /* след зафиксирован, кольцо не пишем */
static uint8_t    fast_hold  = 0u;        /* сколько тиков ещё отдавать */
static uint8_t    fast_phase = 0u;        /* 0 — A, 1 — обычный, 2 — B, 3 — обычный */
static uint8_t    fast_cool  = 0u;        /* пауза между триггерами, тики телеметрии */
static uint8_t    fast_div   = 0u;
static int32_t    fast_prev_i = 0;
static int32_t    fast_prev_duty = 0;
volatile uint8_t  mc_fast_dump_req = 0u;  /* команда FT */
/* --- Тепловая модель обмотки -------------------------------------------
   Считается раз в 100 мс (в telemetry). Модель первого порядка:
   C·dT/dt = P_потерь − (T − T_среды)/R_тепл. Потери — I²R(T) плюс щётки.
   Это оценка для защиты и тренда, а не термометр: точность ±10–20 °C. */
volatile int32_t  mc_temp_x10 = TH_T_AMB_C * 10;
volatile int32_t  mc_r_mohm   = TH_R0_MOHM;
volatile int32_t  mc_p_loss   = 0;
static int32_t    th_pct     = 0;   /* доля до 150 °C, 0..1000 */
static int32_t    th_hot     = 0;   /* 1, если T > 130 °C */
static int32_t    th_eta     = 0;   /* оценка времени до 150 °C, с (0 = не греется) */
volatile uint32_t mc_thi_pm  = 0u;  /* таймер I²t-защиты, 0..1000 (1000 = порог) */
static uint32_t   th_last_us = 0;
static uint64_t   th_i2_acc  = 0;   /* накопленный mc_rms_sq по блокам */
static uint32_t   th_i2_n    = 0;   /* сколько блоков накоплено */

static void thermal_tick(void)
{
  uint32_t now = mc_us();
  float dt = (th_last_us != 0u) ? ((float)(now - th_last_us) / 1000000.0f) : 0.1f;
  th_last_us = now;
  if (dt < 0.01f) return;               /* слишком часто — не считаем */
  if (dt > 0.5f)  dt = 0.5f;            /* пауза (отладка) — не разгоняем модель */

  /* Потери I²R — по ДЕЙСТВУЮЩЕМУ току, усреднённому за интервал: квадрат
     тока копится по блокам (см. process_block), поэтому один «тихий»
     блок не занижает нагрев. Щётки — по среднему току. */
  float rms2 = (th_i2_n > 0u) ? ((float)th_i2_acc / (float)th_i2_n)
                              : 0.0f;   /* блоков не было — тока нет */
  th_i2_acc = 0u;
  th_i2_n   = 0u;
  float i_rms = sqrtf(rms2) / (float)I_CNT_PER_A;
  float i_avg = (float)mc_i_meas / (float)I_CNT_PER_A;
  float ai    = (i_avg < 0.0f) ? -i_avg : i_avg;
  float t_c   = (float)mc_temp_x10 / 10.0f;
  /* База R — из загруженной модели (CAL2), а не жёсткая TH_R0: иначе для
     250 Вт (R≈30 Ом) потери I²R занижались бы в 5 раз. TH_R0 остаётся
     запасным значением до загрузки модели. */
  float r0    = (float)TH_R0_MOHM / 1000.0f;
  float r     = r0 *
                (1.0f + ((float)TH_ALPHA_X1000 / 1000.0f) * (t_c - (float)TH_T_AMB_C));
  float p     = i_rms * i_rms * r + ai * ((float)TH_BRUSH_MV / 1000.0f);
  float cool  = (t_c - (float)TH_T_AMB_C) / ((float)TH_R_TH_X100 / 100.0f);
  t_c += (p - cool) * dt / (float)TH_C_TH;
  if (t_c < 0.0f)   t_c = 0.0f;
  if (t_c > 250.0f) t_c = 250.0f;
  mc_temp_x10 = (int32_t)(t_c * 10.0f + 0.5f);
  mc_r_mohm   = (int32_t)(r * 1000.0f);
  mc_p_loss   = (int32_t)(p + 0.5f);

  th_pct = mc_temp_x10 * 1000 / 1500;
  if (th_pct < 0) th_pct = 0;
  if (th_pct > 1000) th_pct = 1000;
  th_hot = (mc_temp_x10 > 1300) ? 1 : 0;
  {
    float pnet = p - cool;
    if (pnet > 0.5f)
    {
      th_eta = (int32_t)((float)(1500 - mc_temp_x10) * (float)TH_C_TH / (pnet * 10.0f));
      if (th_eta < 0) th_eta = 0;
      if (th_eta > 9999) th_eta = 9999;
    }
    else th_eta = 0;
  }
}

volatile int32_t  mc_i_ref    = 0;
volatile uint32_t mc_duty     = 0;
volatile uint32_t mc_rms      = 0;
static uint32_t mc_rms_sq     = 0;
volatile uint32_t mc_peak     = 0;
volatile uint32_t mc_pot_raw  = 0;
volatile uint32_t mc_inverter_on = 0;
volatile mc_trip_t mc_trip    = TRIP_NONE;

volatile int32_t pid_kp = 300, pid_ki = 110, pid_kd = 260;
/* Ручные коэффициенты живут ОТДЕЛЬНО от pid_kp/ki/kd.
   pid_kp/ki/kd теперь показывают «что действует сейчас», их пишет автомат,
   и раньше из-за этого ручной режим стартовал с авто-значений. */
volatile int32_t kp_user = 300, ki_user = 110, kd_user = 260;
/* Контур тока — рабочая точка 03.12.2026: 300/400 (так во всех логах).
   Прежний дефолт 5/250 из старого архива делал контур почти разомкнутым,
   и после CF мотор остался бы без нормального регулирования тока. */
volatile int32_t ci_kp  = 300, ci_ki  = 400;

/* NC — нелинейный (быстрый) коэффициент контура тока: при ошибке больше
   NC-порога считать с умноженным CP, чтобы ток выходил на предел за такты,
   а не за секунду. NT — порог в процентах от уставки, NM — множитель
   в десятых (20 = ×2.0). Отключается командой NC0. */
volatile uint8_t  nc_en  = 0;
volatile uint32_t nc_thr = 15;
volatile uint32_t nc_mul = 20;

volatile uint8_t  json_mode = 1;
volatile uint8_t  current_prot_mode = 0;
volatile uint8_t  pid_auto = 1;
volatile uint8_t  mc_zone_dump_req = 0;   /* запрос выдачи таблицы зон */
volatile uint8_t  mc_enc_diag_req  = 0;   /* ER — запрос дампа умного ресинка */
volatile uint32_t rpm_filt_shift = 2;     /* FR — сдвиг фильтра оборотов */
volatile uint32_t derr_filt_shift = 2;    /* FD — сдвиг фильтра D-звена   */
volatile uint32_t speed_loop_div = 2;      /* SL — делитель контура скорости (рабочая точка 03.12.2026) */
volatile uint8_t  pid_ripple = 1;
volatile uint8_t  torque_limit = 1;
volatile uint8_t  thermal_enable = 1;   /* I²t — включён по умолчанию */
volatile uint8_t  max_enable     = 1;   /* быстрый пик — включён по умолчанию */
volatile uint8_t  hw_enable = 1;   /* HW — аппаратная защита BKIN разрешена */
volatile uint8_t  enc_prot_enable = 1;   /* EP — защита энкодера (TRIP_ENC) разрешена */
volatile uint8_t  enc_src = 0u;          /* EA: 0 = импульсный PB5, 1 = абсолютный MT6701 */
static uint32_t   enc_src_switch_us = 0u; /* момент последней смены EA */
volatile uint8_t  enc_spd_flt_reset = 0u;/* сброс фильтров скорости при смене EA */
static uint32_t   abs_bad_since = 0u;    /* время начала невалидного сигнала EA1  */
static uint32_t   proc_max_cyc = 0u;     /* макс. циклов DWT на process_block     */
volatile uint32_t arm_delay_ms = 3000;   /* AD — авторазблокировка после старта */
static uint8_t   arm_auto_done = 0;
volatile uint8_t  inverter_sw = 0;
/* UL — разрешение выхода после подачи питания. При старте 0: тумблер и ON
   игнорируются, пока с панели не придёт UL1. Защита от пуска «само собой»,
   если тумблер оставили включённым. */
volatile uint8_t  mc_armed = 0;
volatile uint8_t  rpm_virt_sw = 0;
volatile uint32_t rpm_virt = RPM_MIN;

/* Рабочий диапазон оборотов — настраивается из тюнера (команды RL/RH).
   RPM_MIN/RPM_MAX остаются ПОТОЛКОМ ЖЕЛЕЗА и границами проверок: рабочий
   диапазон только сужается внутри них, расширить его командой нельзя. */
volatile uint32_t rpm_lo = RPM_MIN;
volatile uint32_t rpm_hi = RPM_MAX;

volatile uint32_t current_limit = CURRENT_LIMIT;
volatile uint32_t current_limit_set = CURRENT_LIMIT;   /* задаётся командой CL */

/* Предел скважности ШИМ, проценты (1..90). 0 = не ограничено.
   Это защита от разноса: если энкодер откажет и обороты «пропадут»,
   контур скорости пойдёт вверх, но упрётся в этот потолок и мотор
   не разгонится выше скорости, соответствующей этой скважности.
   Задаётся командой DL, живёт в Cfg_t.rsv2 — размер записи не меняется,
   миграция старых настроек остаётся прежней. */
volatile uint8_t  duty_lim_pct = 0;
volatile uint32_t cl_min_abs = 458;   /* пол току (отсчёты АЦП, ~0.6 А):
                                         нижняя граница, до которой PA3 может
                                         опустить порог. АБСОЛЮТНАЯ, а не процент:
                                         иначе при смене CL пол разъезжался и
                                         душил двигатель ниже холостого хода. */
volatile uint32_t pause_time_ms = OVERLOAD_RETRY_MS;
volatile uint32_t ss_step = 25;   /* было 6: подъём за 2 с вместо 8 */
volatile uint32_t ramp_step_up = 10;
volatile uint32_t ramp_step_down = 30;

volatile uint8_t  mc_cfg_save_req = 0;
volatile uint8_t  mc_cfg_reset_req = 0;   /* CF — стереть конфиг и перезагрузиться */
volatile uint8_t  mc_cmd_err = 0u;        /* последний отказ настройки EA/DR/DS/DT/w */
volatile uint32_t last_cmd_ms = 0;        /* признак живой связи с ПК */

/* --- Режим разомкнутого контура (отладка) ------------------------------
   Оба контура и защита энкодера отключены: ШИМ задаётся напрямую с
   терминала или потенциометром. Токовая защита ПРОДОЛЖАЕТ работать —
   без неё ошибка в задании ШИМ уходит прямо в ключ. */
volatile uint8_t  ol_mode = 0;    /* 0 — обычный, 1 — разомкнутый */
volatile uint32_t ol_duty = 0;    /* задание ШИМ в промилле, 0..PWM_MAX */
volatile uint8_t  ol_pot  = 0;    /* 1 — ШИМ задаётся потенциометром */

/* --- тяговый режим ---------------------------------------------------- */
volatile uint8_t  tq_mode    = 0;
volatile uint32_t tq_rpm_cap = TQ_CAP_DEF;
volatile uint32_t tq_band    = TQ_BAND_DEF;
volatile uint32_t tq_dz      = TQ_DZ_DEF;
volatile uint32_t tq_rate    = TQ_RATE_DEF;
volatile uint32_t tq_imax    = 0;        /* 0 = брать current_limit_set */
volatile uint32_t tq_floor   = TQ_FLOOR_DEF;
volatile uint32_t tq_hold_ms = TQ_HOLD_DEF;

/* --- РЕЖИМ КУРКА (PB5 + MT6701) ------------------------------------------ */
volatile uint8_t  drill_mode        = 0u;
volatile uint8_t  drill_state       = DRILL_OFF;
volatile uint8_t  drill_request     = 0u;
volatile uint8_t  drill_trig_valid  = 0u;
volatile uint8_t  drill_autostop_en = 1u; /* DS1 по умолчанию; DS0 отключает */
volatile uint8_t  drill_idle_valid  = 0u;
volatile uint8_t  drill_stop_reason = 0u;
volatile uint16_t drill_freq_hz     = 0u;
volatile uint16_t drill_i_limit     = 0u;
volatile uint16_t drill_i_floor     = DRILL_I_FLOOR_DEF;
volatile uint16_t drill_i_start     = DRILL_I_START_DEF;
volatile uint16_t drill_i_idle_est  = 0u;
volatile uint16_t drill_auto_stop_ms = DRILL_AUTOSTOP_MS_DEF;
volatile uint16_t drill_state_ms    = 0u;
volatile uint16_t drill_stall_ms    = 0u;

/* PB5: ISR только считает периоды в rolling-корзины; решения о курке и
   остановках принимаются в trigger_update()/drill_update(), не в ISR. */
static volatile uint32_t trig_last_us   = 0u;
static volatile uint16_t trig_period_us = 0u;
static volatile uint8_t  trig_have      = 0u;
#define TRIG_Q_N 4u   /* 4 корзины по 5 мс = окно качества 20 мс */
static volatile uint16_t trig_q_good[TRIG_Q_N];
static volatile uint16_t trig_q_bad[TRIG_Q_N];
static volatile uint32_t trig_q_sum_us[TRIG_Q_N];
static uint8_t  trig_q_idx = 0u;
static uint32_t trig_q_tick_us = 0u;
static uint8_t  trig_q_init = 0u;
/* Гистерезисное состояние курка: RELEASED/PRESSED/UNKNOWN. */
enum { TRIG_UNKNOWN = 0u, TRIG_RELEASED = 1u, TRIG_PRESSED = 2u };
static uint8_t  trig_state = TRIG_UNKNOWN;
static uint8_t  trig_signal_lost = 1u;
static uint32_t trig_last_quality_us = 0u;
static uint8_t  trig_grace_active = 0u;
static uint32_t trig_grace_start_us = 0u;
/* Локальная диагностика для отладчика/стенда; JSON/CSV/панель не меняются. */
static volatile uint32_t trig_diag_grace_count = 0u;
static volatile uint32_t trig_diag_loss_count  = 0u;
static volatile uint32_t trig_diag_grace_max_us = 0u;

static uint32_t drill_state_us       = 0u;
static uint32_t drill_stall_us       = 0u;
static uint32_t drill_debounce_us    = 0u;
static uint32_t drill_off_us         = 0u;
static uint32_t drill_confirm_us     = 0u;
static uint8_t  drill_boot_lock      = 0u;   /* после reboot DR1: ждём валидного отпускания курка */
static uint8_t  cfg_boot_enc_src     = 0u;
static uint8_t  cfg_boot_drill_mode  = 0u;
static uint8_t  drill_run_handoff   = 0u;   /* 1 — окно разгона сразу после START→RUN */
static uint32_t drill_map_lim        = 0u;   /* последний предел по частоте курка для краткого holdover */
static uint32_t drill_idle_us        = 0u;
static uint32_t drill_rpm_pause_us   = 0u;
static uint16_t drill_idle_rpm       = 0u;
static uint32_t abs_still_us         = 0u;   /* непрерывная стоянка по сырой MT6701 */

/* Атомарный сброс накопленной валидности частотного входа PB5. */
static void trig_reset_atomic(void)
{
  uint32_t pm = __get_PRIMASK();
  __disable_irq();
  trig_have = 0u;
  trig_period_us = 0u;
  trig_last_us = 0u;
  trig_q_idx = 0u;
  trig_q_tick_us = 0u;
  trig_q_init = 0u;
  for (uint8_t i = 0; i < TRIG_Q_N; i++)
  {
    trig_q_good[i] = 0u;
    trig_q_bad[i] = 0u;
    trig_q_sum_us[i] = 0u;
  }
  trig_state = TRIG_UNKNOWN;
  trig_signal_lost = 1u;
  trig_last_quality_us = 0u;
  trig_grace_active = 0u;
  trig_grace_start_us = 0u;
  if (!pm) __enable_irq();
}

/* PB5, нарастающий фронт при enc_src=1. ISR только классифицирует период
   и пополняет текущую rolling-корзину; никаких решений о пуске/остановке
   и сбросе всего качества из-за одного/нескольких неверных периодов нет.
   Короткие интервалы <140 мкс — импульсная помеха, их игнорируем, не
   сдвигая опорный фронт. Длинные периоды >3000 мкс идут в счётчик bad. */
void mc_trigger_edge(void)
{
  uint32_t now = mc_us();
  if (!trig_have)
  {
    trig_last_us = now;
    trig_have = 1u;
    return;
  }
  uint32_t d = now - trig_last_us;
  if (d < DRILL_PERIOD_MIN_US) return;   /* короткий глитч — не период */
  trig_last_us = now;
  uint8_t qi = trig_q_idx;
  if (d <= DRILL_PERIOD_MAX_US)
  {
    trig_period_us = (uint16_t)d;
    if (trig_q_good[qi] < 0xFFFFu) trig_q_good[qi]++;
    if (trig_q_sum_us[qi] <= 0xFFFFFFFFu - d) trig_q_sum_us[qi] += d;
  }
  else
  {
    if (trig_q_bad[qi] < 0xFFFFu) trig_q_bad[qi]++;
  }
}

static void drill_reset_internal(void)
{
  drill_state = DRILL_OFF;
  drill_request = 0u;
  drill_i_limit = 0u;
  drill_trig_valid = 0u;
  drill_freq_hz = 0u;
  drill_idle_valid = 0u;
  drill_i_idle_est = 0u;
  drill_stop_reason = 0u;
  drill_state_us = 0u;
  drill_stall_us = 0u;
  drill_debounce_us = 0u;
  drill_off_us = 0u;
  drill_confirm_us = 0u;
  drill_idle_us = 0u;
  drill_rpm_pause_us = 0u;
  drill_map_lim = 0u;
  drill_idle_rpm = 0u;
  drill_state_ms = 0u;
  drill_stall_ms = 0u;
  drill_boot_lock = 0u;
  trig_reset_atomic();
}

void mc_drill_reset(void)
{
  drill_reset_internal();
}

void mc_drill_set_mode(uint8_t on)
{
  /* Повторный DR1 при уже включённом drill-режиме не должен сбрасывать
     состояние: иначе он снимал бы защёлку AUTOSTOP и открывал обход. */
  if (on && drill_mode) return;
  drill_mode = on ? 1u : 0u;
  if (!on) inverter_sw = 0u;   /* выход разрешён только при PB4=ВЫКЛ; не наследуем ON */
  drill_reset_internal();
}

uint8_t mc_motor_stopped(void)
{
  int32_t rpe = (mc_rpm_enc < 0) ? -mc_rpm_enc : mc_rpm_enc;
  return (!mc_inverter_on && rpe < RPM_MIN) ? 1u : 0u;
}

/* Вход в drill-режим: переключились на MT6701, сигнал правдоподобен и недавно
   менялся (heartbeat), прошло полное окно скорости (101.6 мс), сырая скорость
   непрерывно ниже DRILL_STOP_MAX_RPM (5 об/мин) не менее 600 мс. Порог ниже
   прежних 30 об/мин, чтобы медленное вращение не считалось стоянкой. */
uint8_t mc_drill_enter_allowed(void)
{
  int32_t rpe = (mc_rpm_enc < 0) ? -mc_rpm_enc : mc_rpm_enc;
  return (!mc_inverter_on &&
          enc_src == 1u &&
          enc_abs_signal_plausible() &&
          (uint32_t)(mc_us() - enc_src_switch_us) >= DRILL_EA1_SETTLE_US &&
          abs_still_us >= DRILL_STOP_CONFIRM_US &&
          rpe < (int32_t)DRILL_STOP_MAX_RPM) ? 1u : 0u;
}

/* Выход из drill-режима (DR0/EA0/OL1/TQ1) разрешён только когда защёлка
   уже снята, курок валидно отпущен, PB4 физически ВЫКЛ (HIGH) и вал стоит.
   После этого включение PB4 — отдельное действие пользователя. */
uint8_t mc_drill_exit_allowed(void)
{
  int32_t rpe = (mc_rpm_enc < 0) ? -mc_rpm_enc : mc_rpm_enc;
  return (!mc_inverter_on &&
          rpe < (int32_t)DRILL_STOP_MAX_RPM &&
          drill_state == DRILL_OFF &&
          drill_trig_valid &&
          drill_freq_hz <= DRILL_F_OFF_HZ &&
          HAL_GPIO_ReadPin(GPIOB, GPIO_PIN_4) == GPIO_PIN_SET) ? 1u : 0u;
}

/* Электрическая безопасность смены настроек без проверки оборотов:
   инвертор выключен, нет отложенного ON, ШИМ обнулён, PB4 физически ВЫКЛ,
   при EA1 курок не нажат, а в drill-режиме открыт штатный выход. */
static uint8_t mc_settings_base_allowed(void)
{
  if (mc_inverter_on) return 0u;
  if (!drill_mode && inverter_sw == 1u) return 0u;   /* в обычном режиме нет отложенного ON */
  if (mc_duty != 0u) return 0u;
  if (HAL_GPIO_ReadPin(GPIOB, GPIO_PIN_4) != GPIO_PIN_SET) return 0u;
  /* В EA1 PB5 — вход частоты курка: нажатый курок тоже запрещает менять
     настройки, даже если DR1 сейчас выключен. Невалидный/отсутствующий
     сигнал не блокирует смену EA1→EA0 (иначе нельзя было бы уйти с датчика). */
  if (enc_src == 1u && drill_trig_valid && drill_freq_hz > DRILL_F_OFF_HZ)
    return 0u;
  if (drill_mode && !mc_drill_exit_allowed()) return 0u;
  return 1u;
}

/* EA/DR/DS/DT и запись конфигурации меняются только в безопасном состоянии:
   мотор/инвертор остановлены, физический выход PB4 ВЫКЛ (HIGH), а в drill-
   режиме дополнительно нужен штатный mc_drill_exit_allowed(). В обычном
   режиме PB5 не используется как курок, поэтому его частота не проверяется. */
uint8_t mc_drill_settings_allowed(void)
{
  if (!mc_motor_stopped()) return 0u;
  return mc_settings_base_allowed();
}

/* Смена источника энкодера. Для EA0→EA1 нельзя опираться на mc_motor_stopped():
   в EA0 скорость считается по импульсам PB5, а на этом входе может быть частота
   покоя курка/педали или помеха (в логе 2027-01-02: eok≈532, renc≈537 при on=0).
   Поэтому для перехода на MT6701 достаточно электрической безопасности:
   выход выключен, ШИМ 0, PB4 ВЫКЛ, нет drill-режима. После mc_enc_src_set()
   счётчики/фильтры сбрасываются, и для запуска нужно новое ручное действие. */
uint8_t mc_ea_switch_allowed(uint8_t src)
{
  src = src ? 1u : 0u;
  if (src == enc_src) return 1u;
  if (src == 1u && enc_src == 0u)
  {
    if (drill_mode) return 0u;
    return mc_settings_base_allowed();
  }
  return mc_drill_settings_allowed();
}

/* СЫРОЕ задание с PA3, без пола CN. В режиме оборотов пол нужен, в тяге
   он превращает ручку в неотпускаемую педаль: ток не уходит в ноль. */
static volatile uint32_t tq_pot_raw = 0;
static int32_t  tq_ref_ramp = 0;   /* текущий ток после рампы */
static uint32_t tq_ramp_us  = 0;
static uint32_t tq_hold_us  = 0;
static uint32_t peak_frames = 0;   /* счётчик блоков под пиковым током */
static uint32_t boost_us    = 0;   /* накопленное время форсажа, мкс */
static uint32_t boost_rest  = 0;   /* пауза между форсажами, мкс */
volatile uint32_t boost_time_ms = 300;   /* BT — длительность форсажа, мс */

/* внутреннее */
static int32_t  i_filt_fx = 0;
static int32_t  i_offset  = 0;        /* КАЛИБРОВКА НУЛЯ датчика — новое */
static int32_t  i_off_acc = 0;
static uint32_t i_off_n   = 0;
static uint8_t  i_off_done = 0;

static int32_t  rpm_ramp    = RPM_MIN;
static int32_t  rpm_target  = RPM_MIN;
static int32_t  rpm_filt_fx = 0;

static int32_t  sp_integral_fx = 0;
static int32_t  sp_err_prev_fx = 0;
static int32_t  sp_err_filt_fx = 0;
static int32_t  ci_integral_fx = 0;

static uint32_t cl_from_pot = 0;
static uint32_t soft_start  = 0;
static uint32_t thermal_integral = 0;
static uint32_t oc_frames = 0;
static uint32_t trip_time_ms = 0;
static uint32_t start_tick = 0;
static uint32_t on_tick = 0;
static uint32_t pot_prev = 0;
static int32_t  pot_dir = 0;
static uint32_t pot_zero_tick = 0;
static uint8_t  pot_stopped = 0u;
static uint32_t btn_raw_prev = 1;
static uint32_t btn_deb_tick = 0;
static uint8_t  start_prev  = 0u;   /* прошлое состояние запроса пуска */
static uint32_t tick_cnt = 0;
static uint32_t ramp_last_us = 0;
static uint32_t telem_last_us = 0;
static uint32_t loop_alive_us = 0;

/* Двойной буфер JSON. Кадр доходит до ~1200 Б (профиль mk/mi/md/bk/
   bki/bkd/mcf + 7-значные счётчики), поэтому 1024 не хватало: snprintf
   обрезал его, и телеметрия замолкала — панель писала «STM молчит»
   (03.12.2026). Размер общий с tx_buf в mc_wifi.c — TELEM_FRAME_MAX. */
static char sbuf[2][TELEM_FRAME_MAX];
static uint8_t jsel = 0;
static uint8_t txbuf[2][64 + 512];    /* двойной буфер O-кадров: заголовок + сэмплы */
static uint8_t txsel = 0;
static int16_t diff[ADC_HALF_SETS];

/* ==========================================================================
 *  КОНФИГУРАЦИЯ ВО FLASH
 *
 *  ИСПРАВЛЕНО: раньше Cfg_Save() вызывался прямо из прерывания USB. Стирание
 *  страницы — 20..40 мс с остановом конвейера, и всё это время контур
 *  управления стоял, а ШИМ держал последнее заполнение. Теперь команда 'w'
 *  только поднимает флаг; запись идёт в главном цикле и ТОЛЬКО когда
 *  двигатель остановлен.
 * ========================================================================== */
#define CFG_MAGIC      0x4D4F5438u     /* "MOT8" — облегчённая SP0 (энкодер); старый magic не меняем */
#define CFG_FLASH_ADDR 0x0801FC00u     /* последняя страница 1 КБ F103C8 */
#define CFG_VERSION    2u              /* v2: DT, DS, EA, DR; v1 мигрирует без стирания */

/* Старый формат v1 — только для чтения и миграции. Поля и порядок должны
   в точности совпадать с прежней Cfg_t, включая старый crc в конце. */
typedef struct
{
  uint32_t magic;
  int32_t  kp, ki, kd;
  int32_t  cikp, ciki;
  uint8_t  prot_mode, pid_auto, pid_ripple, torque_limit;
  uint8_t  thermal_en, max_en, rsv1, rsv2;
  uint32_t climit, pause_ms, ss_step, ramp_up, ramp_down;
  int32_t  z_rpm[ZONES_N], z_kp[ZONES_N], z_ki[ZONES_N], z_kd[ZONES_N];
  uint32_t cl_min_abs;
  uint8_t  tq_mode;
  uint32_t tq_cap, tq_band, tq_dz, tq_rate, tq_imax, tq_floor, tq_hold;
  uint32_t bt;
  uint32_t rlo, rhi;
  uint32_t nc_en, nc_thr, nc_mul;
  uint32_t sl, fr, fd;
  uint32_t hw_en;
  uint32_t crc;
} Cfg_v1_t;

typedef struct
{
  uint32_t magic;
  int32_t  kp, ki, kd;
  int32_t  cikp, ciki;
  uint8_t  prot_mode, pid_auto, pid_ripple, torque_limit;
  uint8_t  thermal_en, max_en, rsv1, rsv2;
  uint32_t climit, pause_ms, ss_step, ramp_up, ramp_down;
  int32_t  z_rpm[ZONES_N], z_kp[ZONES_N], z_ki[ZONES_N], z_kd[ZONES_N];
  uint32_t cl_min_abs;
  uint8_t  tq_mode;
  uint32_t tq_cap, tq_band, tq_dz, tq_rate, tq_imax, tq_floor, tq_hold;
  uint32_t bt;   /* длительность форсажа, мс */
  uint32_t rlo, rhi;   /* рабочий диапазон оборотов */
  uint32_t nc_en, nc_thr, nc_mul;
  uint32_t sl, fr, fd;
  uint32_t hw_en;
  /* v2: хвост строго 4-байтного выравнивания, новые поля только здесь */
  uint32_t cfg_ver;
  uint16_t drill_auto_stop_ms;
  uint8_t  drill_autostop_en;  /* сохраняется только 1; DS0 временно в RAM */
  uint8_t  enc_src_saved;      /* EA: 0=PB5, 1=MT6701 */
  uint8_t  drill_mode_saved;   /* DR: 0/1 */
  uint8_t  cfg_pad[3];
  uint32_t crc;
} Cfg_t;

static uint32_t cfg_crc_n(const void *c, uint32_t len)
{
  const uint8_t *p = (const uint8_t *)c;
  uint32_t crc = 0xA5A5A5A5u;
  for (uint32_t i = 0; i < len - 4u; i++)
    crc = (crc << 5) ^ (crc >> 27) ^ p[i];
  return crc;
}

static uint32_t cfg_crc(const Cfg_t *c)
{
  return cfg_crc_n(c, (uint32_t)sizeof(Cfg_t));
}

/* 1 = страница конфига реально существует. CFG_FLASH_ADDR — последняя
   страница 128-КБ области; на настоящем F103C8 (64 КБ) её нет, и любое
   обращение к ней — HardFault. Размер flash читается из системного
   регистра 0x1FFFF7E0 (в килобайтах). */
static uint8_t flash_ok = 0u;

void mc_cfg_save(void)
{
  if (mc_inverter_on || !flash_ok) return;   /* только на остановленном */

  Cfg_t cfg = {0};
  cfg.magic = CFG_MAGIC;
  cfg.kp = kp_user;  cfg.ki = ki_user;  cfg.kd = kd_user;
  cfg.cikp = ci_kp; cfg.ciki = ci_ki;
  cfg.prot_mode = current_prot_mode;
  cfg.pid_auto = pid_auto;
  cfg.pid_ripple = pid_ripple;
  cfg.torque_limit = torque_limit;
  cfg.thermal_en = thermal_enable;
  cfg.max_en = max_enable;
  cfg.climit = current_limit_set;
  cfg.pause_ms = pause_time_ms;
  cfg.ss_step = ss_step;
  cfg.ramp_up = ramp_step_up;
  cfg.ramp_down = ramp_step_down;
  for (int i = 0; i < ZONES_N; i++)
  {
    cfg.z_rpm[i] = zone_rpm[i]; cfg.z_kp[i] = zone_kp[i];
    cfg.z_ki[i]  = zone_ki[i];  cfg.z_kd[i] = zone_kd[i];
  }
  cfg.cl_min_abs = cl_min_abs;
  cfg.tq_mode = tq_mode;
  cfg.tq_cap = tq_rpm_cap;  cfg.tq_band = tq_band;
  cfg.tq_dz = tq_dz;        cfg.tq_rate = tq_rate;
  cfg.tq_imax = tq_imax;    cfg.tq_floor = tq_floor;
  cfg.tq_hold = tq_hold_ms;
  cfg.bt = boost_time_ms;   /* форсаж тоже переносится через перепрошивки */
  cfg.rlo = rpm_lo;  cfg.rhi = rpm_hi;   /* рабочий диапазон оборотов */
  cfg.nc_en = nc_en;  cfg.nc_thr = nc_thr;  cfg.nc_mul = nc_mul;
  cfg.sl = speed_loop_div; cfg.fr = rpm_filt_shift; cfg.fd = derr_filt_shift;
  cfg.hw_en = hw_enable;
  cfg.rsv1  = enc_prot_enable ? 0u : 1u;   /* защита энкодера: 0=вкл, 1=выкл (совместимо со старым конфигом) */
  cfg.rsv2  = (uint8_t)duty_lim_pct;   /* предел скважности, % */
  /* v2. DS0 — только временное состояние в RAM: после reboot всегда DS1.
     DR1 сохраняем лишь вместе с EA1 (иначе конфликт PB5), но запуск/курок
     после reboot не восстанавливаются — drill_boot_lock ждёт отпускания. */
  cfg.cfg_ver = CFG_VERSION;
  {
    uint16_t dt = drill_auto_stop_ms;
    if (dt < DRILL_AUTOSTOP_MS_MIN || dt > DRILL_AUTOSTOP_MS_MAX ||
        ((dt - DRILL_AUTOSTOP_MS_MIN) % DRILL_AUTOSTOP_MS_STEP) != 0u)
      dt = DRILL_AUTOSTOP_MS_DEF;
    cfg.drill_auto_stop_ms = dt;
  }
  cfg.drill_autostop_en = 1u;
  cfg.enc_src_saved = (enc_src == 1u) ? 1u : 0u;
  cfg.drill_mode_saved = (enc_src == 1u && drill_mode) ? 1u : 0u;
  cfg.crc = cfg_crc(&cfg);

  FLASH_EraseInitTypeDef f = {0};
  uint32_t err = 0;
  f.TypeErase   = FLASH_TYPEERASE_PAGES;
  f.PageAddress = CFG_FLASH_ADDR;
  f.NbPages     = 1;

  HAL_FLASH_Unlock();
  if (HAL_FLASHEx_Erase(&f, &err) == HAL_OK)
  {
    const uint32_t *p = (const uint32_t *)&cfg;
    for (uint32_t i = 0; i < sizeof(Cfg_t) / 4u; i++)
      HAL_FLASH_Program(FLASH_TYPEPROGRAM_WORD, CFG_FLASH_ADDR + i * 4u, p[i]);
  }
  HAL_FLASH_Lock();
}

static void cfg_load(void)
{
  const Cfg_t *flash = (const Cfg_t *)CFG_FLASH_ADDR;
  const Cfg_t *c = flash;
  Cfg_t migrated_cfg;
  uint8_t migrated = 0u;

  if (flash->magic != CFG_MAGIC) return;
  if (cfg_crc_n(flash, (uint32_t)sizeof(Cfg_t)) == flash->crc &&
      flash->cfg_ver == CFG_VERSION)
  {
    c = flash;
  }
  else
  {
    /* Старая запись v1 (CFG_MAGIC тот же): проверяем её CRC по прежнему
       размеру. Не стираем и не меняем magic — переносим поля и сохраняем v2. */
    const Cfg_v1_t *o = (const Cfg_v1_t *)CFG_FLASH_ADDR;
    if (o->crc != cfg_crc_n(o, (uint32_t)sizeof(Cfg_v1_t))) return;
    memset(&migrated_cfg, 0, sizeof(migrated_cfg));
    memcpy(&migrated_cfg, o, sizeof(Cfg_v1_t) - 4u);
    migrated_cfg.cfg_ver = CFG_VERSION;
    migrated_cfg.drill_auto_stop_ms = DRILL_AUTOSTOP_MS_DEF;
    migrated_cfg.drill_autostop_en = 1u;
    migrated_cfg.enc_src_saved = 0u;
    migrated_cfg.drill_mode_saved = 0u;
    migrated_cfg.crc = cfg_crc(&migrated_cfg);
    c = &migrated_cfg;
    migrated = 1u;
  }

  /* Каждое поле проверяется диапазоном: повреждённая ячейка не сможет
     задать невозможный порог тока или нулевой коэффициент */
  if (c->kp   >= 0 && c->kp   <= MC_PID_MAX) kp_user = c->kp;
  if (c->ki   >= 0 && c->ki   <= MC_PID_MAX) ki_user = c->ki;
  if (c->kd   >= 0 && c->kd   <= MC_PID_MAX) kd_user = c->kd;
  if (c->cikp >  0 && c->cikp <= 5000) ci_kp  = c->cikp;
  if (c->ciki >= 0 && c->ciki <= 5000) ci_ki  = c->ciki;
  if (c->prot_mode <= 3) current_prot_mode = c->prot_mode;
  pid_auto       = c->pid_auto     & 1u;
  pid_ripple     = c->pid_ripple   & 1u;
  torque_limit   = c->torque_limit & 1u;
  thermal_enable = c->thermal_en   & 1u;
  max_enable     = c->max_en       & 1u;
  if (c->climit   >= 50  && c->climit   <= 3000) current_limit_set  = c->climit;
  if (c->pause_ms >= 100 && c->pause_ms <= 30000) pause_time_ms  = c->pause_ms;
  if (c->ss_step  >= 1   && c->ss_step  <= 100)   ss_step        = c->ss_step;
  if (c->ramp_up  >= 1   && c->ramp_up  <= 100)   ramp_step_up   = c->ramp_up;
  if (c->ramp_down>= 1   && c->ramp_down<= 100)   ramp_step_down = c->ramp_down;

  /* Таблица зон: каждое значение проверяется отдельно, битая ячейка
     оставит заводское значение, а не обнулит коэффициент */
  for (int i = 0; i < ZONES_N; i++)
  {
    if (c->z_rpm[i] >= 50 && c->z_rpm[i] <= RPM_MAX * 2) zone_rpm[i] = c->z_rpm[i];
    if (c->z_kp[i]  >= 0  && c->z_kp[i]  <= MC_PID_MAX)        zone_kp[i]  = c->z_kp[i];
    if (c->z_ki[i]  >= 0  && c->z_ki[i]  <= MC_PID_MAX)        zone_ki[i]  = c->z_ki[i];
    if (c->z_kd[i]  >= 0  && c->z_kd[i]  <= MC_PID_MAX)        zone_kd[i]  = c->z_kd[i];
  }
  mc_zones_fix();

  /* Пол по току (отсчёты АЦП). Проверка диапазона: битая ячейка
     не должна задушить двигатель. */
  if (c->cl_min_abs >= 5 && c->cl_min_abs <= 3000)
    cl_min_abs = c->cl_min_abs;

  /* Тяговый режим — каждое значение с проверкой границ, иначе мусор
     из пустой Flash даст неуправляемый привод */
  /* Параметры тяги из Flash берём, а сам режим — нет: иначе после
     подачи питания привод сразу в тяге, и при ненулевой ручке PA3
     мотор тронется без команды. */
  tq_mode = 0;
  if (c->tq_cap  >= RPM_MIN && c->tq_cap <= RPM_MAX)   tq_rpm_cap = c->tq_cap;
  if (c->tq_band <= 2000u)                             tq_band    = c->tq_band;
  if (c->tq_dz   <= 500u)                              tq_dz      = c->tq_dz;
  if (c->tq_rate >= 1u && c->tq_rate <= 200u)          tq_rate    = c->tq_rate;
  if (c->tq_imax <= 3000u)                             tq_imax    = c->tq_imax;
  if (c->tq_floor<= 1000u)                             tq_floor   = c->tq_floor;
  if (c->tq_hold <= 600000u)                           tq_hold_ms = c->tq_hold;

  if (c->bt <= 5000u)   boost_time_ms = c->bt;   /* форсаж: 0=выкл, 100..5000 */

  /* Рабочий диапазон: проверяем и границы железа, и взаимный порядок —
     битая пара значений иначе обнулит размах задатчика. */
  if (c->rlo >= RPM_MIN && c->rhi <= RPM_MAX && c->rhi > c->rlo + 100)
  { rpm_lo = c->rlo; rpm_hi = c->rhi; }

  if (c->nc_en  <= 1u)                        nc_en  = (uint8_t)c->nc_en;
  if (c->nc_thr >= 1u && c->nc_thr <= 100u)   nc_thr = c->nc_thr;
  if (c->nc_mul >= 10u && c->nc_mul <= 50u)   nc_mul = c->nc_mul;

  if (c->sl >= 1u && c->sl <= 32u)   speed_loop_div  = c->sl;
  if (c->fr >= 1u && c->fr <= 4u)    rpm_filt_shift  = c->fr;
  if (c->fd >= 1u && c->fd <= 4u)    derr_filt_shift = c->fd;

  if (c->hw_en <= 1u) hw_enable = (uint8_t)c->hw_en;
  /* Защита энкодера (EP): в rsv1 хранится инвертированный признак
     (0 = включена, 1 = выключена). Старый конфиг с rsv1 == 0 остаётся
     с включённой защитой; мусор в байте (>1) игнорируем. */
  if (c->rsv1 <= 1u) enc_prot_enable = (c->rsv1 & 1u) ? 0u : 1u;
  /* Предел скважности лежит в старом байте резерва.
     0 = не ограничено, больше 90 не бывает. */
  if (c->rsv2 <= 90u) duty_lim_pct = (uint8_t)c->rsv2;

  /* v2: DS после reboot всегда 1; DT только 350..1000 с шагом 50;
     EA/DR проверяем по диапазону и запрещаем конфликт EA0+DR1. Сами
     запуск/курок не восстанавливаем — только конфигурацию режима. */
  drill_autostop_en = 1u;
  {
    uint16_t dt = c->drill_auto_stop_ms;
    if (dt >= DRILL_AUTOSTOP_MS_MIN && dt <= DRILL_AUTOSTOP_MS_MAX &&
        ((dt - DRILL_AUTOSTOP_MS_MIN) % DRILL_AUTOSTOP_MS_STEP) == 0u)
      drill_auto_stop_ms = dt;
    else
      drill_auto_stop_ms = DRILL_AUTOSTOP_MS_DEF;
  }
  {
    uint8_t es = (c->enc_src_saved <= 1u) ? c->enc_src_saved : 0u;
    uint8_t dr = (c->drill_mode_saved == 1u && es == 1u) ? 1u : 0u;
    cfg_boot_enc_src = es;
    cfg_boot_drill_mode = dr;
  }
  if (migrated) mc_cfg_save();   /* записать новую версию, старые поля сохранены */
}

/* Полный сброс настроек к заводским: стираем страницу конфигурации.
   Вызывается из главного цикла (не из прерывания USB) по флагу. */
void mc_cfg_reset(void)
{
  if (mc_inverter_on || !flash_ok) return;

  FLASH_EraseInitTypeDef f = {0};
  uint32_t err = 0;
  f.TypeErase   = FLASH_TYPEERASE_PAGES;
  f.PageAddress = CFG_FLASH_ADDR;
  f.NbPages     = 1;

  HAL_FLASH_Unlock();
  HAL_FLASHEx_Erase(&f, &err);
  HAL_FLASH_Lock();

  /* После стирания применить все текущие дефолты прямо в RAM —
     иначе до перезагрузки будут жить старые значения. */
  mc_zones_default();
  cl_min_abs = 458;
  current_limit_set = CURRENT_LIMIT;
  duty_lim_pct = 0;                /* предел скважности снимается */
  enc_prot_enable = 1u;            /* защита энкодера включена */
  drill_auto_stop_ms = DRILL_AUTOSTOP_MS_DEF;
  drill_autostop_en = 1u;
}

/* ==========================================================================
 *  АДАПТИВНЫЕ КОЭФФИЦИЕНТЫ
 *
 *  ИСПРАВЛЕН КОНФЛИКТ. Раньше Pid_AutoTune и Pid_RippleControl каждый кадр
 *  писали в одни и те же pid_kp/pid_kd: ripple добавлял +20 к Kd, autotune
 *  тут же тянул его назад к зональному значению. Оба были включены по
 *  умолчанию, поэтому коэффициенты жили своей жизнью и поведение
 *  не воспроизводилось.
 *
 *  Стало: единственный источник базы — зоны (или ручные значения), а
 *  ripple крутит МНОЖИТЕЛИ поверх базы. Они не спорят, а складываются.
 * ========================================================================== */
/* Зоны БОЛЬШЕ НЕ const: правятся с ПК командами Z<n><P|I|D|R><число>
   и сохраняются во Flash вместе с остальной конфигурацией. */
int32_t zone_rpm[ZONES_N] = {  150,  500, 1000, 2000, 4000, 6000, 8000, 10000 };
/* Рабочая точка 03.12.2026 (лог 11-05-58): узел 2000 = 2014/400/48.
   С запечёнными MK1600/MI1000/MD400 это даёт kp=3222, ki=400, kd=19 —
   уровень рабочей прошивки с энкодером. Узел 1000 оставлен заводским:
   данных для него нет, а SP1 ниже ~1000 об/мин всё равно не гоняем. */
int32_t zone_kp[ZONES_N]  = {  200,  180,  240, 2014,  350,  380,  380,  380 };
int32_t zone_ki[ZONES_N]  = {  100,   90,  110,  400,  140,  150,  150,  150 };
int32_t zone_kd[ZONES_N]  = {  120,  280,  260,   48,  180,  160,  160,  160 };

/* Значения «с завода» — для команды ZR */
/* Заводские значения — для ZR, у неё смысл «вернуть завод». */
static const int32_t zone_rpm_def[ZONES_N] = {  150,  500, 1000, 2000, 4000, 6000, 8000, 10000 };
static const int32_t zone_kp_def[ZONES_N]  = {  200,  180,  240,  300,  350,  380,  380,  380 };
static const int32_t zone_ki_def[ZONES_N]  = {  100,   90,  110,  130,  140,  150,  150,  150 };
static const int32_t zone_kd_def[ZONES_N]  = {  120,  280,  260,  200,  180,  160,  160,  160 };

/* Рабочая точка 03.12.2026 — отдельный набор для команды ZP.
   Отдельно от заводского, чтобы ZR оставалась именно сбросом к заводу,
   а рабочая точка поднималась осознанно одной командой. */
static const int32_t zone_kp_work[ZONES_N] = {  200,  180,  240, 2014,  350,  380,  380,  380 };
static const int32_t zone_ki_work[ZONES_N] = {  100,   90,  110,  400,  140,  150,  150,  150 };
static const int32_t zone_kd_work[ZONES_N] = {  120,  280,  260,   48,  180,  160,  160,  160 };

void mc_zones_work(void)
{
  for (int i = 0; i < ZONES_N; i++)
  {
    zone_rpm[i] = zone_rpm_def[i];
    zone_kp[i]  = zone_kp_work[i];
    zone_ki[i]  = zone_ki_work[i];
    zone_kd[i]  = zone_kd_work[i];
  }
}

void mc_zones_default(void)
{
  for (int i = 0; i < ZONES_N; i++)
  {
    zone_rpm[i] = zone_rpm_def[i]; zone_kp[i] = zone_kp_def[i];
    zone_ki[i] = zone_ki_def[i];   zone_kd[i] = zone_kd_def[i];
  }
}

/* Обороты зон обязаны строго возрастать: интерполяция делит на (r1-r0),
   и равные или убывающие узлы дали бы деление на ноль. */
void mc_zones_fix(void)
{
  for (int i = 0; i < ZONES_N; i++)
    zone_rpm[i] = clamp(zone_rpm[i], 50, RPM_MAX * 2);
  for (int i = 1; i < ZONES_N; i++)
    if (zone_rpm[i] <= zone_rpm[i - 1]) zone_rpm[i] = zone_rpm[i - 1] + 10;
}

static int32_t kp_base_fx = TO_FX(300), ki_base_fx = TO_FX(110), kd_base_fx = TO_FX(260);
int32_t kp_mul = 1000, kd_mul = 1000;              /* промилле, ripple */
static int32_t kp_act = 300, ki_act = 110, kd_act = 260;  /* действующие */

#define RIPPLE_WIN        12
#define RIPPLE_SPREAD_HI  120
#define RIPPLE_SPREAD_LO  30
#define RIPPLE_HOLD       25
static int32_t  ripple_win[RIPPLE_WIN] = {0};
static uint32_t ripple_idx = 0, ripple_hold = 0;
static uint8_t  ripple_ready = 0u;   /* окно заполнено текущими оборотами */

static void gains_update(int32_t rpm_set, int32_t rpm_meas)
{
  if (pid_auto)
  {
    /* Интерполяция ВНУТРИ зоны, а не ступенькой: между узлами коэффициент
       меняется линейно, при переходе зоны нет скачка */
    int32_t a = (rpm_set < 0) ? -rpm_set : rpm_set;
    int i = 0;
    while (i < ZONES_N - 1 && a > zone_rpm[i]) i++;

    int32_t kp_t, ki_t, kd_t;
    if (i == 0 || a >= zone_rpm[ZONES_N - 1])
    {
      kp_t = zone_kp[i]; ki_t = zone_ki[i]; kd_t = zone_kd[i];
    }
    else
    {
      int32_t r0 = zone_rpm[i - 1], r1 = zone_rpm[i];
      int32_t w  = ((a - r0) << FX) / (r1 - r0);      /* 0..256 */
      kp_t = zone_kp[i-1] + (((zone_kp[i] - zone_kp[i-1]) * w) >> FX);
      ki_t = zone_ki[i-1] + (((zone_ki[i] - zone_ki[i-1]) * w) >> FX);
      kd_t = zone_kd[i-1] + (((zone_kd[i] - zone_kd[i-1]) * w) >> FX);
    }
    kp_base_fx = lp_fx(kp_base_fx, kp_t, 3);
    ki_base_fx = lp_fx(ki_base_fx, ki_t, 3);
    kd_base_fx = lp_fx(kd_base_fx, kd_t, 3);
  }
  else
  {
    /* Тот же фильтр, что в автомате: при переключении режима коэффициент
       не прыгает ступенькой, а переползает за ~10 тиков. Мотор не дёргается,
       но работает уже с ПОЛЬЗОВАТЕЛЬСКИМИ числами, а не с авто-снимком. */
    kp_base_fx = lp_fx(kp_base_fx, kp_user, 3);
    ki_base_fx = lp_fx(ki_base_fx, ki_user, 3);
    kd_base_fx = lp_fx(kd_base_fx, kd_user, 3);
  }

  /* На стоящем двигателе spread всегда 0, и ветка "мало пульсаций" гонит
     kp_mul к потолку 1600: коэффициенты уползают сами, ещё до пуска.
     Крутим множители только когда двигатель реально вращается. */
  if (pid_ripple && mc_inverter_on && rpm_meas > 50)
  {
    if (!ripple_ready)
    {
      /* Окно ещё не заполнено (старт/после сброса): заполняем текущими
         оборотами, иначе нули в окне дают ложный spread и множители
         дёргаются как на раскачке (ревью Copilot docs/13). */
      const int32_t r0 = (rpm_meas < 0) ? -rpm_meas : rpm_meas;
      for (int i = 0; i < RIPPLE_WIN; i++) ripple_win[i] = r0;
      ripple_idx = 0u;
      ripple_hold = RIPPLE_HOLD;
      ripple_ready = 1u;
    }
    else if (ripple_hold > 0) ripple_hold--;
    else
    {
      ripple_win[ripple_idx] = (rpm_meas < 0) ? -rpm_meas : rpm_meas;
      ripple_idx = (ripple_idx + 1u) % RIPPLE_WIN;

      int32_t mn = INT32_MAX, mx = 0;
      for (int i = 0; i < RIPPLE_WIN; i++)
      {
        if (ripple_win[i] < mn) mn = ripple_win[i];
        if (ripple_win[i] > mx) mx = ripple_win[i];
      }
      int32_t spread = mx - mn;

      /* Раскачка -> больше демпфирования, меньше усиления. И наоборот.
         Правим МНОЖИТЕЛИ, база остаётся за зонами/ручным режимом. */
      if (spread > RIPPLE_SPREAD_HI)
      {
        kd_mul += 60; kp_mul -= 60; ripple_hold = RIPPLE_HOLD;
      }
      else if (spread < RIPPLE_SPREAD_LO)
      {
        kd_mul -= 40; kp_mul += 40; ripple_hold = RIPPLE_HOLD;
      }
      kp_mul = clamp(kp_mul, 400, 1600);
      kd_mul = clamp(kd_mul, 400, 2500);
    }
  }
  else
  {
    /* Плавный возврат к 1.00: если бы просто обнулили, коэффициенты
       скакнули ступенькой и мотор дёрнулся бы на пуске. */
    ripple_ready = 0u;
    kp_mul += (1000 - kp_mul) / 8;
    kd_mul += (1000 - kd_mul) / 8;
  }

  kp_act = (FROM_FX(kp_base_fx) * kp_mul) / 1000;
  ki_act =  FROM_FX(ki_base_fx);
  kd_act = (FROM_FX(kd_base_fx) * kd_mul) / 1000;

  /* Наружу отдаём действующие значения — тюнер на ПК видит правду.
     В ручном режиме НЕ перетираем то, что прислал пользователь.
     Было (pid_auto || pid_ripple): подавление пульсаций (по умолчанию
     включено) крутит множители kp_mul/kd_mul и записывало результат
     обратно в pid_kp/ki/kd даже при pid_auto=0 — в ручном режиме
     коэффициенты «уползали» сами собой, выглядело как «нажал Ручной,
     а работает автомат». Пульсации продолжают работать через множители,
     база остаётся пользовательской. */
  /* Наружу всегда отдаём ДЕЙСТВУЮЩИЕ коэффициенты — и в авто, и в ручном.
     Ручные при этом остаются в kp_user/ki_user/kd_user и не перетираются. */
  pid_kp = kp_act; pid_ki = ki_act; pid_kd = kd_act;

  /* --- Бездатчиковый контур: мягче не делаем ----------------------------
     Здесь стояло уменьшение pid_kp/ki/kd на 40 % для модельного режима,
     но контур читает kp_act/ki_act/kd_act — уменьшение в работу не
     попадало, только в телеметрию (нашла проверка 30.11). Убрано, чтобы
     панель показывала то, что действует. Если понадобится уменьшать
     коэффициенты в модели — менять kp_act/ki_act/kd_act, отдельной
     правкой и с перенастройкой, а не одновременно с зоной и интегратором. */
}

/* ==========================================================================
 *  ВНЕШНИЙ КОНТУР: СКОРОСТЬ -> УСТАВКА ТОКА
 *
 *  Выход — ТОК, а не ШИМ. В этом вся суть переделки: контур скорости
 *  просит момент, а выдать его или упереться в предел — дело внутреннего
 *  контура. Поэтому «ограничение пускового тока», «тяговый режим» и
 *  «ограничение момента с PA3» — одно и то же действие: клип i_max.
 *
 *  Масштабы: умножение ДО деления, 64 бита — целочисленных обнулений нет.
 *  Анти-виндап — back-calculation: интеграл копится только если выход не
 *  в упоре либо ошибка толкает обратно в диапазон.
 * ========================================================================== */
/* 1 — сохранять прежнюю реакцию интегратора при новой частоте вызова
   (см. комментарий в месте накопления); 0 — физически честный интеграл.
   Переключено на 0: старая схема копила err*4.44 мс на каждом блоке АЦП,
   то есть интеграл шёл в 16 раз быстрее реального времени. Пока мёртвая
   зона была 2.5 % задания, это маскировалось (ошибка внутри зоны
   обнулялась). С абсолютной зоной 25 на 6000 об/мин интегратор упирался
   бы в предел за десятые доли секунды. Ki после переключения стал в
   16 раз «слабее» — подбирать заново. */
#define SP_INT_EQ_DIV   0

/* Предел ошибки для П- и Д-составляющих, об/мин. Общий: им пользуется и
   speed_loop(), и сброс памяти контура при смене источника (SP). */
#define SPEED_ERR_CLAMP 200

/* Ошибка контура скорости ПОСЛЕ мёртвой зоны. Вынесено отдельно, чтобы сброс
   памяти контура (смена источника SP) инициализировал историю D этой же
   величиной: при обнулении в ноль фильтр D на первом такте выдаёт скачок
   на долю ошибки, которой на самом деле не было. */
static int32_t speed_err_dz(int32_t sp, int32_t meas)
{
  /* Энкодерный режим (SP0): мёртвой зоны нет — ошибка проходит как есть. */
  return sp - meas;
}

/* Насыщение исполнительного тракта (usens47): ШИМ упёрся в потолок
   (DL/SP1/UH), а ток не догоняет уставку контура. Контур скорости по этому
   признаку не копит интеграл в сторону ещё большего момента (условное
   интегрирование с учётом насыщения моста). Ставится на быстром такте,
   сбрасывается вместе с i_ref_slew. */
#define DUTY_SAT_MARGIN_CNT  2    /* до потолка ШИМ, тики (mc_duty: 0..PWM_MAX=900) */
#define DUTY_SAT_I_LAG_CNT   40   /* ток отстаёт от iref, отсчёты АЦП (I_CNT_PER_A=834 → ~0.05 А) */
static volatile uint8_t duty_tract_sat = 0u;

static int32_t speed_loop(int32_t sp, int32_t meas, int32_t i_max, uint32_t dt_us)
{
  int32_t err = speed_err_dz(sp, meas);

  /* Ошибка для П- и Д-составляющих ограничена SPEED_ERR_CLAMP.
     Сбой энкодера даёт на один отсчёт ошибку в тысячи об/мин, и ПИД честно
     её отрабатывает: на 4900 об/мин видели скачок уставки тока 0.56 -> 1.18 А
     (скважность 11 -> 27 %) из-за одной просадки "оборотов" до 3081.
     Реальная ошибка при разгоне и набросе нагрузки — 80…150 об/мин (медиана
     за прогон 12, 90-й процентиль 79), поэтому порог 200 её не задевает,
     а сбой режется в девять раз.
     Интегратор по-прежнему получает НАСТОЯЩУЮ ошибку: медленное накопление
     не страдает, гасится только мгновенный заброс. */
  /* В бездатчиковом режиме кламп шире: коэффициенты там снижены, и при
     большой просадке пропорциональной части не хватало — ток упирался
     в 1.2 А при пределе 2.4. Мёртвая зона при этом продолжает гасить
     мелкий шум, так что рябь на холостом не вернётся. */
  int32_t clamp_e = SPEED_ERR_CLAMP;
  int32_t err_c = err;
  if (err_c >  clamp_e) err_c =  clamp_e;
  if (err_c < -clamp_e) err_c = -clamp_e;

  /* P считаем по клампованной ошибке (защита от сбоя энкодера), а D — по
     НЕзажатой: при перелёте >200 об/мин ошибка упиралась в кламп, её
     производная обнулялась, и демпфер выключался ровно на пике выброса. */
  int32_t err_fx = TO_FX(err);
  sp_err_filt_fx += (err_fx - sp_err_filt_fx) >> (derr_filt_shift >= 1 ? derr_filt_shift : 1);
  int32_t d_fx = sp_err_filt_fx - sp_err_prev_fx;
  sp_err_prev_fx = sp_err_filt_fx;

  int32_t p_term = (int32_t)(((int64_t)err_c * kp_act * I_CNT_PER_A) / 1000000LL);
  int32_t i_term = (int32_t)(((int64_t)sp_integral_fx * ki_act * I_CNT_PER_A)
                             / 100000000LL);
  /* D — производная ошибки, поэтому делим на реальный шаг контура, а не
     на 1e6. При SL=16 (4432 мкс) старый вариант занижал D в 226 раз. */
  int32_t d_us = (int32_t)(dt_us ? dt_us : 4432u);
  int32_t d_term = (int32_t)(((int64_t)FROM_FX(d_fx) * kd_act * I_CNT_PER_A)
                             / d_us);
  /* Ограничение D: в SP0 сбой энкодера даёт производную в тысячи об/мин за
     вызов. Предел — три P-терма на полной ошибке: перелёт гасится, а
     одиночный выброс не выкручивает уставку. */
  {
    int32_t dlim = (int32_t)(((int64_t)SPEED_ERR_CLAMP * kp_act * I_CNT_PER_A)
                             / 1000000LL) * 3;
    if (dlim < 200) dlim = 200;
    if (d_term >  dlim) d_term =  dlim;
    if (d_term < -dlim) d_term = -dlim;
  }

  int32_t pd_term = p_term + d_term;

  int32_t out     = i_term + pd_term;
  int32_t out_sat = clamp(out, 0, i_max);

  /* Условное интегрирование с учётом насыщения тракта: пока ШИМ в потолке
     и ток не догоняет iref, а ошибка скорости требует ещё момента (err>0),
     интеграл не накапливаем. Вниз (err<0) разряд идёт как раньше. */
  if (!(duty_tract_sat && err > 0) &&
      ((out == out_sat) ||
      (out > out_sat && err < 0) ||
      (out < out_sat && err > 0) ||
      /* Разрядка при отрицательном клипе выхода: без этих условий интегратор
         замирал на уровне |p_term|, и остаточный момент тянул перелёт. */
      (err < 0 && sp_integral_fx > 0) ||
      (err > 0 && sp_integral_fx < 0)))
  {
    /* интеграл в [об/мин * мс]. Внешний контур вызывается РАЗ в
       speed_loop_div блоков АЦП, и в speed_loop() передаётся реальный
       интервал между вызовами (BLOCK_DT_US * speed_loop_div). Прежняя
       схема копила 4.44 мс на каждом блоке АЦП и шла в 16 раз быстрее
       реального времени; SP_INT_EQ_DIV=1 это повторял. Теперь isc=1:
       интеграл физически честный, Ki стал в 16 раз «слабее» и
       подбирается заново. */
    int32_t isc = 1;
    {
      int32_t d = (int32_t)(((int64_t)err * (int64_t)dt_us * isc) / 1000LL);
      /* Разрядка симметрична накоплению. Множитель ×2 при медленном Ki
         давал релаксационные колебания: медленно заряжаем, вдвое быстрее
         сбрасываем — цикл ~2 с с ростом амплитуды под нагрузкой. */
      sp_integral_fx += d;
    }
    /* Предел интегратора — чтобы i_term мог дотянуться до i_max при любом
       Ki. Фиксированные ±2e6 при малом Ki давали потолок 0.96 А: под
       нагрузкой ток упирался, вал падал, интегратор оставался заряженным
       и потом бросал мотор в перерегулирование. */
    {
      int32_t ilim = 2000000;
      if (ki_act > 0)
      {
        int64_t l = ((int64_t)i_max * 100000000LL) /
                    ((int64_t)ki_act * (int64_t)I_CNT_PER_A);
        if (l < 2000000LL) l = 2000000LL;
        if (l > 20000000LL) l = 20000000LL;
        ilim = (int32_t)l;
      }
      /* Нижний предел 0: отрицательный интеграл бесполезен (выход всё равно
         клипуется в 0) и только задерживает набор тока после просадки. */
      sp_integral_fx = clamp(sp_integral_fx, 0, ilim);
    }
  }
  return out_sat;
}

/* ==========================================================================
 *  ВНУТРЕННИЙ КОНТУР: ТОК -> ШИМ
 *
 *  ПИ-регулятор на каждом блоке АЦП (~3.6 кГц, шаг 273 мкс). Именно он делает пусковой ток
 *  безопасным по построению: сколько бы ни просил контур скорости, ШИМ
 *  поднимается ровно до того уровня, при котором ток равен уставке.
 * ========================================================================== */
/* Порог быстрого среза: насколько ток должен превысить уставку, чтобы
   ключ закрылся немедленно (≈0.15 А при 834 отсчёта на ампер). */
#define I_CUT_CNT   125

/* Ограничение нарастания уставки тока: 170 отсчётов за БЛОК АЦП (273 мкс),
   то есть 0.204 А за блок — около 0.74 А/мс при 834 отсчётах на ампер.
   Скачок с 0.6 до 2.25 А растягивается примерно на 2.3 мс, одиночный сбой
   энкодера защиту выбить не успевает. Применяется на КАЖДОМ блоке, а не
   раз в такт контура скорости: внешний ПИД выдаёт свою уставку раз в
   4.44 мс, а догоняет её i_ref_slew здесь, на быстром такте.
   Сбрасывается в control_reset(). */
#define I_REF_SLEW_MAX   170
static int32_t i_ref_slew = 0;

/* Уставка тока от внешнего контура: считается раз в такт контура (~225 Гц)
   и удерживается между обновлениями. На быстром такте блоков АЦП меняется
   только i_ref_slew, который догоняет её с ограничением I_REF_SLEW_MAX.
   Обнуляется в control_reset(). */
static int32_t sp_want = 0;
static int32_t sp_want_pid = 0;   /* выход ПИД до прямой связи — для телеметрии */
static volatile uint8_t sp_kick_reset = 0u;  /* останов по ручке: сбросить подхват */

static int32_t sp_ff       = 0;   /* последняя добавка прямой связи (телеметрия) */

/* Медленное среднее тока для прямой связи. Живёт в файловой области, а не
   внутри ветки: при возврате из аварии, тяги или разомкнутого контура старое
   среднее (например 1.5 А при фактическом нуле) дало бы добавку −0.5 А на
   первом же такте и придержало пуск. Сбрасывается в control_reset(). */
static int32_t i_ff_slow = 0;

/* --- Прямая связь по току: настройки --------------------------------------
   Добавка считается от отклонения тока от медленного среднего, а не от самого
   тока: в установившемся режиме отклонение равно нулю.
   Отклонение СГЛАЖИВАЕТСЯ отдельно (I_FF_DEV_SHIFT): сырое отклонение на ШИМ
   шумит и дёргает уставку, а сглаженное отстаёт всего на 3-4 вызова контура
   (~15 мс), что для наброса нагрузки незаметно.
   Мёртвая зона I_FF_THR_CNT = 0.05 А отсекает мелочь: шум датчика и пульсации
   тока не должны двигать уставку.
   I_FF_POS_ONLY = 1 — добавка работает только на наброс нагрузки. На сбросе
   нагрузки отрицательная добавка вместе с ПИД даёт провал тока, а ПИД и сам
   справляется: ошибка скорости там отрицательная, и он снижает уставку. */
#define I_FF_DEV_SHIFT   2                        /* EMA отклонения: 2^2 = 4 вызова */
#define I_FF_THR_CNT     (I_CNT_PER_A / 20)       /* 0.05 А в отсчётах АЦП         */
#define I_FF_POS_ONLY    1                        /* 1 — только наброс нагрузки    */
static int32_t ff_dev = 0;   /* сглаженное отклонение тока, отсчёты АЦП */

/* Мягкое выключение: при i_ref<=0 скважность убирается за ~8 циклов,
   а не обрывается одним шагом — ключ не запирается на пике тока.
   Флаг nc_hot — гистерезис нелинейного CP, чтобы он не мигал на пороге. */
static uint32_t cut_duty = 0;
static uint8_t  nc_hot   = 0;

static uint32_t current_loop(int32_t i_ref, int32_t i_meas,
                             int32_t duty_max, uint32_t dt_us)
{
  int32_t err = i_ref - i_meas;

  /* Уставка ноль — плавно убираем скважность. Без этого ключ
     запирался на пике тока (1.7 А), давая всплеск ЭМП. */
  if (i_ref <= 0)
  {
    ci_integral_fx = 0;
    if (cut_duty > 0)
      cut_duty -= (cut_duty + 7) / 8;
    return cut_duty;
  }

  /* Быстрый срез: ток выше уставки — закрываем ключ и разряжаем
     интегратор ускоренно, иначе он висит и продолжает подпирать ШИМ. */
  if (err < -I_CUT_CNT)
  {
    int32_t drop = (int32_t)(((int64_t)(-err) * (int64_t)dt_us) / 1000LL) * 4;
    ci_integral_fx -= drop;
    if (ci_integral_fx < 0) ci_integral_fx = 0;
    cut_duty = 0;
    return 0;
  }

  /* Нелинейный CP с гистерезисом: включается при ошибке больше порога,
     выключается при ошибке ниже 3/4 порога. На малых ошибках работает
     обычный CP, поэтому в зоне регулирования ничего не меняется. */
  int32_t kp_use = ci_kp;
  if (nc_en && i_ref > 0)
  {
    int32_t thr = i_ref * (int32_t)nc_thr;
    if (!nc_hot && (int32_t)err * 100 > thr)      nc_hot = 1;
    else if (nc_hot && (int32_t)err * 100 < thr * 3 / 4) nc_hot = 0;
    if (nc_hot) kp_use = (ci_kp * (int32_t)nc_mul) / 10;
  }
  else
  {
    nc_hot = 0;
  }

  int32_t p_term = (int32_t)(((int64_t)err * kp_use * PWM_MAX)
                             / (1000LL * I_CNT_PER_A));
  int32_t i_term = (int32_t)(((int64_t)ci_integral_fx * ci_ki * PWM_MAX)
                             / (1000000LL * I_CNT_PER_A));

  int32_t out     = p_term + i_term;
  int32_t out_sat = clamp(out, 0, duty_max);

  if ((out == out_sat) ||
      (out > out_sat && err < 0) ||
      (out < out_sat && err > 0))
  {
    ci_integral_fx += (int32_t)(((int64_t)err * (int64_t)dt_us) / 1000LL);
    ci_integral_fx = clamp(ci_integral_fx, 0, 3000000);
  }
  cut_duty = (uint32_t)out_sat;
  return (uint32_t)out_sat;
}

/* ==========================================================================
 *  ШИМ
 * ========================================================================== */
static uint16_t duty_slew_up_peak = 0u;
static uint16_t duty_slew_dn_peak = 0u;
static int32_t  duty_prev_applied = 0;

static void pwm_apply(uint32_t promille)
{
  if (promille > PWM_MAX) promille = PWM_MAX;
  duty_prev_applied = (int32_t)promille;
  __HAL_TIM_SET_COMPARE(&htim1, TIM_CHANNEL_1, (promille * PWM_ARR) / 1000u);
}

/* Замер только штатного выхода контура тока (current_loop -> pwm_apply).
   Служебные pwm_apply(0) при сбросе/останове/аварии идут мимо замера,
   но pwm_apply всё равно синхронизирует duty_prev_applied. */
static void pwm_apply_control(uint32_t promille)
{
  if (promille > PWM_MAX) promille = PWM_MAX;
  if (mc_inverter_on && mc_trip == TRIP_NONE && !ol_mode)
  {
    const int32_t dd = (int32_t)promille - duty_prev_applied;
    if (dd > 0)
    {
      if ((uint32_t)dd > duty_slew_up_peak) duty_slew_up_peak = (uint16_t)dd;
    }
    else if (dd < 0)
    {
      const uint32_t ad = (uint32_t)(-dd);
      if (ad > duty_slew_dn_peak) duty_slew_dn_peak = (uint16_t)ad;
    }
  }
  pwm_apply(promille);
}

static uint8_t rst_src = 0;     /* 1=пуск 2=стоп 3=off в цикле 4=init */
static uint16_t rst_cnt = 0;

/* Автомат бездатчикового пуска удалён (облегчённая SP0-прошивка).
   Макрос оставлен выключенным, чтобы не трогать оставшиеся ветки #if. */
#define MC_SL_START_ENABLE       0u
#define MC_SL_FORCE_MODEL        0u

/* Полный сброс состояния измерения энкодера: метки, кольцо, медиана, антиглитч.
   Вызывается при пуске (control_reset) и при снятии TRIP_ENC командой RS.
   PRIMASK сохраняем/восстанавливаем — EXTI энкодера может прервать запись.
   Диагностические счётчики (глитчи/принятые) НЕ трогаем: это статистика. */
static void enc_reset_state(void)
{
  uint32_t enc_reset_us = mc_us();
  uint32_t primask = __get_PRIMASK();
  __disable_irq();
  enc_last_us    = enc_reset_us;
  enc_last_d     = 0u;
  enc_have_ctr   = 0u;
  enc_prev_ctr   = 0u;
  enc_have_rise  = 0u;
  enc_first      = 1u;
  enc_ring_sum   = 0u;
  enc_ring_cnt   = 0u;
  enc_ring_idx   = 0u;
  enc_med_cnt    = 0u;
  enc_anom_cnt   = 0u;
  enc_med_active = 0u;
  for (uint8_t i = 0; i < ENC_PPR; i++) enc_ring[i] = 0u;
  if (!primask) __enable_irq();
}

/* EA0/EA1: смена источника обратной связи. Вызывать только при выключенном
   инверторе (проверяет mc_cmd.c). Сбрасывает состояние обоих энкодеров,
   фильтры скорости (через enc_spd_flt_reset) и признак «ход был». */
void mc_enc_src_set(uint8_t src)
{
  src = src ? 1u : 0u;
  if (enc_src == src) return;
  enc_src = src;
  enc_src_switch_us = mc_us();
  trig_reset_atomic();
  enc_reset_state();        /* импульсный энкодер PB5 */
  enc_abs_reset();          /* абсолютный MT6701 */
  enc_moved = 0u;
  abs_bad_since = 0u;
  enc_spd_flt_reset = 1u;   /* фильтры rpm_filt_fx/rpm_enc_fx обнулим в speed_and_limits */
  mc_rpm_meas = 0;
  mc_rpm_enc = 0;
}

static void control_reset(uint8_t src)
{
  rst_src = src;  rst_cnt++;
  sp_integral_fx = 0;
  sp_err_prev_fx = 0;
  sp_err_filt_fx = 0;
  ci_integral_fx = 0;
  enc_moved = 0u;
  /* «Останов в цикле» (src=3) после срабатывания защиты не стирает причину
     TRIP_ENC: она должна оставаться в телеметрии (ereason) до явного сброса
     защёлки (RS или новый пуск через control_reset(1)). */
  if (src != 3u) enc_reason = 0u;
  /* Новый пуск: полностью сбрасываем измерение энкодера (метки, кольцо,
     медиану, антиглитч). Иначе после повторного пуска медиана смешала бы
     старые периоды с новыми, а антиглитч сравнивал бы первый разгон со
     средним от прежнего режима. Возраст фронта обнуляется — иначе TRIP_ENC
     (reason=1/3) сработал бы сразу после старта. */
  enc_reset_state();
  soft_start = 0;
  oc_frames = 0;
  rpm_ramp = 100;      /* стартуем всегда со 100, ползём вниз по уставке */
  mc_duty = 0;
  mc_i_ref = 0;
  i_ref_slew = 0;      /* уставка тока тоже с нуля, иначе первый тик
                          после сброса даст скачок на старом значении */
  duty_tract_sat = 0u;
  sp_want = 0;         /* и удерживаемая уставка внешнего контура — тоже */
  sp_want_pid = 0;
  sp_ff = 0;
  i_ff_slow = 0;       /* среднее тока: иначе первый такт даст добавку
                          от прежнего тока при фактическом нуле */
  kp_mul = 1000; kd_mul = 1000;
  ripple_hold = 0;
  ripple_ready = 0u;
  for (int i = 0; i < RIPPLE_WIN; i++) ripple_win[i] = 0;
  tq_ref_ramp = 0;
  tq_hold_us  = 0;
  tq_ramp_us  = mc_us();
  pwm_apply(0);
}

/* ==========================================================================
 *  АВАРИЯ
 *
 *  Раньше и пик, и I^2t, и режим 0 проверялись раз в кадр (~40 мс). Для
 *  силового ключа это вечность. Теперь пик ловится внутри обработки
 *  половины буфера — задержка ~2.9 мс, причём по каждому отсчёту.
 *
 *  Замечание по железу (схему не меняем): полностью аппаратный срыв ШИМ
 *  даёт только TIM1_BKIN, у TIM3 входа BREAK нет. Если однажды захотите
 *  абсолютную защиту — перенос ШИМ на TIM1_CH1 и компаратор шунта на BKIN.
 *  Код к этому готов: pwm_apply() — единственная точка выхода на ключ.
 * ========================================================================== */
/* --- Журнал аварий ---------------------------------------------------
   Последние 16 срабатываний: код, время с запуска и состояние привода
   в этот момент. Раньше был виден только текущий код защёлки, и после
   её сброса понять, что именно сработало, было невозможно. */
#define TRIP_LOG_N   16
typedef struct
{
  uint32_t ms;      /* HAL_GetTick() в момент срабатывания */
  int16_t  rpm;     /* обороты */
  uint16_t cur;     /* ток, отсчёты АЦП */
  uint16_t duty;    /* скважность, промилле */
  uint8_t  code;    /* mc_trip_t */
  uint8_t  reason;  /* enc_reason для TRIP_ENC: 0/1/2/3 */
} TripLog_t;

static TripLog_t trip_log[TRIP_LOG_N];
static uint8_t   trip_log_pos = 0, trip_log_cnt = 0, trip_log_try = 0;
volatile uint8_t mc_trip_log_req = 0;   /* запрос выдачи журнала на ПК */

static void trip_log_add(mc_trip_t t)
{
  static uint32_t last_ms = 0;
  static uint8_t  last_code = 0xFF;
  uint32_t now = HAL_GetTick();

  if (t == TRIP_NONE) return;
  /* Один и тот же код не чаще раза в 200 мс: залипшая авария иначе
     вытеснит из журнала всё остальное. */
  if ((uint8_t)t == last_code && (now - last_ms) < 200u) return;

  TripLog_t *e = &trip_log[trip_log_pos];
  e->ms   = now;
  e->rpm  = (int16_t)mc_rpm_meas;
  e->cur  = (uint16_t)(mc_i_meas > 0 ? mc_i_meas : 0);
  e->duty = (uint16_t)mc_duty;
  e->code = (uint8_t)t;
  /* Причина TRIP_ENC (обрыв/залипание/пуск) сохраняется в журнал: после
     сброса защёлки кнопкой иначе её уже не восстановить. */
  e->reason = (t == TRIP_ENC) ? enc_reason : 0u;

  trip_log_pos = (uint8_t)((trip_log_pos + 1u) % TRIP_LOG_N);
  if (trip_log_cnt < TRIP_LOG_N) trip_log_cnt++;
  last_ms = now; last_code = (uint8_t)t;
}

/* Выдача журнала одной строкой JSON. Как и таблица зон, отправляется
   по запросу: и по USB, и по Wi-Fi, кто первый ответил — тот и снял флаг. */
static void trip_log_dump(void)
{
  static char lbuf[1024];  /* 16 записей журнала аварий (~60 Б на запись) */
  int n = snprintf(lbuf, sizeof(lbuf), "{\"tlog\":[");
  uint8_t start = (uint8_t)((trip_log_pos + TRIP_LOG_N - trip_log_cnt) % TRIP_LOG_N);

  for (uint8_t k = 0; k < trip_log_cnt; k++)
  {
    const TripLog_t *e = &trip_log[(start + k) % TRIP_LOG_N];
    int m = snprintf(lbuf + n, sizeof(lbuf) - n,
                     "%s{\"c\":%u,\"ms\":%lu,\"r\":%d,\"i\":%u,\"d\":%u,\"er\":%u}",
                     k ? "," : "", (unsigned)e->code,
                     (unsigned long)e->ms, (int)e->rpm,
                     (unsigned)e->cur, (unsigned)e->duty,
                     (unsigned)e->reason);
    if (m <= 0 || n + m >= (int)sizeof(lbuf)) break;
    n += m;
  }
  n += snprintf(lbuf + n, sizeof(lbuf) - n, "]}\r\n");
  if (n <= 0 || n >= (int)sizeof(lbuf)) { mc_trip_log_req = 0; return; }

  uint8_t usb_ok  = (CDC_Transmit_FS((uint8_t *)lbuf, (uint16_t)n) == USBD_OK) ? 1u : 0u;
  uint8_t wifi_ok = mc_wifi_send(lbuf, (uint16_t)n);

  if (usb_ok || wifi_ok)     { mc_trip_log_req = 0; trip_log_try = 0; }
  else if (++trip_log_try >= 5u) { mc_trip_log_req = 0; trip_log_try = 0; }
}

static void trip_set(mc_trip_t t)
{
  trip_log_add(t);
  if (mc_trip == TRIP_NONE || t == TRIP_PEAK)
  {
    mc_trip = t;
    trip_time_ms = HAL_GetTick();
  }
  mc_duty = 0;
  pwm_apply(0);
  ci_integral_fx = 0;
  sp_integral_fx = 0;
  soft_start = 0;
}

/* Внешняя установка защёлки — для трипов, обнаруженных вне mc.c
   (например, сброс по watchdog, который виден только при старте) */
void mc_trip_set_external(mc_trip_t t) { trip_set(t); }

/* Аппаратная авария по входу TIM1_BKIN (компаратор шунта). Вызывается из
   TIM1_BRK_IRQHandler. Ключ уже погашен железом (MOE сброшен аппаратурой),
   здесь фиксируем защёлку и приводим ПО в состояние «снято». */
static uint32_t hw_cnt = 0;
static uint32_t hw_false_cnt = 0;
static uint8_t  hw_stop_pending = 0u;
static uint32_t hw_stop_confirm_tick = 0u;

void mc_hw_trip(void)
{

  /* Аппаратная защита выключена командой HW0: срыв игнорируем — ключ уже
     погашен железом, возвращаем MOE. */
  if (!hw_enable)
  {
    __HAL_TIM_MOE_ENABLE(&htim1);
    return;
  }

  /* Ложный срыв: компаратор шунта сработал, когда тока в контуре почти
     нет (помеха на линии BKIN). Ключ уже погашен железом — возвращаем MOE
     и НЕ трогаем регулятор: иначе каждый такой «срыв» гасит выход, кнопка
     включает его снова, control_reset обнуляет рампу — и задание проваливается
     (записи 16.11, ht растёт). */
  if (mc_i_meas < 400)
  {
    hw_false_cnt++;
    __HAL_TIM_MOE_ENABLE(&htim1);
    return;
  }

  /* Не затираем уже активную программную аварию: если сначала сработал
     TRIP_PEAK/TRIP_THERMAL, а следом компаратор, в логе должен остаться
     первый (более информативный для подбора порогов) код. Аппаратный
     срыв пишется только когда аварий не было. */
  if (mc_trip == TRIP_NONE)
  {
    mc_trip = TRIP_HW;
    trip_time_ms = HAL_GetTick();
    hw_cnt++;
  }
  mc_inverter_on = 0;
  mc_duty    = 0;
  ci_integral_fx = 0;
  sp_integral_fx = 0;
  mc_i_ref   = 0;
  i_ref_slew = 0;
  sp_want    = 0;
  sp_want_pid = 0;
  sp_ff      = 0;
  i_ff_slow  = 0;
  tq_ref_ramp = 0;
  soft_start  = 0;
  __HAL_TIM_SET_COMPARE(&htim1, TIM_CHANNEL_1, 0u);
}

/* ===== Сброс защёлки защиты (команда RS) =====
   Сбрасывает trip, тепловой интеграл и счётчики перегрузки.
   Без этого RS только снимал флаг, но thermal_integral оставался
   выше порога и защита срабатывала снова на следующем тике. */
void mc_trip_reset(void)
{
  /* Была ли защёлка на самом деле. RS на исправно работающем приводе не
     должен трогать контур: иначе одна команда даёт провал уставки до нуля.
     А вот после настоящей аварии выход был закрыт, ток физически нулевой,
     поэтому нулевой старт совпадает с реальностью и любая попытка «сохранить
     ток» сохраняла бы ноль. Различать тип аварии (OC / PEAK / THERMAL / HW)
     не нужно по той же причине: во всех случаях ток уже снят. */
  uint8_t had_trip = (mc_trip != TRIP_NONE) ? 1u : 0u;
  uint8_t was      = (uint8_t)mc_trip;   /* тип защёлки ДО обнуления */

  start_prev = 0u;   /* RS — явный пусковой запрос: следующий опрос даст фронт */
  mc_trip = TRIP_NONE;
  thermal_integral = 0;
  oc_frames    = 0;
  peak_frames  = 0;   /* иначе недобитый счётчик сработает сразу */
  tq_hold_us   = 0;   /* сброс таймера стоянки под током */
  tq_ref_ramp  = 0;   /* момент вернётся плавно, а не рывком */
  if (had_trip)
  {
    /* Уставка внешнего контура, её slew-выход и среднее тока прямой связи —
       в ноль: после снятия защёлки контур обязан начать с нулевого тока, а не
       с того, что успел накопить до аварии. Ветка аварии в mc_task делает то
       же на каждом блоке, но полагаться на порядок обработки команды RS и
       блока АЦП нельзя — при неудачной последовательности уставка переживёт
       сброс. */
    sp_want     = 0;
    i_ref_slew  = 0;
    sp_want_pid = 0;
    sp_ff       = 0;
    i_ff_slow   = 0;
    duty_tract_sat = 0u;
  }
  /* RS после TRIP_ENC: без свежего окна пуска защита снова сработала бы на
     первом же такте (now-on_tick > 5 с и age_ms > 300/3000 уже истинны).
     Даём новый отсчёт — сброс меток/кольца энкодера, enc_moved=0 и on_tick. */
  if (was == (uint8_t)TRIP_ENC)
  {
    enc_moved  = 0u;
    enc_reason = 0u;
    enc_reset_state();
    on_tick = HAL_GetTick();
  }
  /* После TRIP_HW нельзя оставлять выход закрытым от аварии, но нельзя
     возвращать MOE сразу, пока вал ещё движется по инерции. Сбросом
     подтверждаем намерение перезапустить только после реальной остановки;
     энкодер получает новое окно запуска. */
  if (was == (uint8_t)TRIP_HW)
  {
    enc_moved  = 0u;
    enc_reason = 0u;
    enc_reset_state();
    on_tick = HAL_GetTick();
    hw_stop_pending = 1u;
    hw_stop_confirm_tick = 0u;
    __HAL_TIM_MOE_DISABLE(&htim1);
  }
  else
  {
    __HAL_TIM_MOE_ENABLE(&htim1);
  }
  trip_time_ms = HAL_GetTick();
}

/* Явный пусковой запрос из команды (ON): сбросить start_prev, чтобы
   button_task() увидел фронт и выполнил полный пуск (control_reset(1)). */
void mc_request_start(void)
{
  start_prev = 0u;
}

/* ==========================================================================
 *  ОБРАБОТКА ПОЛОВИНЫ БУФЕРА АЦП
 * ========================================================================== */
void mc_adc_half(void) { adc_seq++; half_ready = 1; }
void mc_adc_full(void) { adc_seq++; full_ready = 1; }

static int16_t fast_clamp(int32_t v)
{
  if (v > 32767)  return 32767;
  if (v < -32768) return -32768;
  return (int16_t)v;
}

/* Один отсчёт быстрого следа раз в FAST_DIV блоков. Вызывается из
   process_block, то есть в контексте АЦП: только запись в массив. */
static void fast_sample(void)
{
  /* След зафиксирован: не перезаписываем кольцо, пока панель не заберёт
     кадр. Предыдущие значения обновляем, чтобы после разморозки не
     сработал ложный триггер на «дырке» во времени. */
  if (fast_ready)
  {
    fast_prev_i = mc_i_meas;
    fast_prev_duty = mc_duty;
    return;
  }
  if (++fast_div < FAST_DIV) return;
  fast_div = 0u;

  int32_t i = mc_i_meas;
  int32_t duty = mc_duty;
  int16_t *s = fast_trace[fast_pos];

  /* Пять полей: скорость модели, энкодер, скважность, ток, уставка тока.
     Шаг 10 мс — окно 0.73 с: важнее длительность, чем минувшие 2.2 мс. */
  s[0] = fast_clamp(mc_rpm_meas);
  s[1] = fast_clamp(mc_rpm_enc);
  s[2] = fast_clamp(duty);
  s[3] = fast_clamp(i);
  s[4] = fast_clamp(mc_i_ref);
  fast_pos = (uint8_t)((fast_pos + 1u) % FAST_SLOTS);

  if (fast_fill)
  {
    if (--fast_fill == 0u) { fast_ready = 1u; fast_hold = 24u; fast_phase = 0u; fast_seq++; }
  }
  else if (mc_inverter_on && fast_cool == 0u)
  {
    int32_t ai = (i < 0) ? -i : i;
    int32_t ap = (fast_prev_i < 0) ? -fast_prev_i : fast_prev_i;

    /* Провал тока подтверждаем двумя отсчётами подряд (~4.4 мс): одиночная
       пульсация ШИМ не должна запускать след. Сброс скважности — тоже по
       двум отсчётам: в режиме P12 duty уходит в 0 на каждом периоде, и
       одиночный ноль иначе запускал бы след бесконечно. */
    if (ap > 500 && ai + 250 < ap)
    {
      if (fast_drop < 3u) fast_drop++;
    }
    else fast_drop = 0u;

    if (duty == 0)
    {
      if (fast_zero < 3u) fast_zero++;
    }
    else fast_zero = 0u;

    if (fast_drop >= 2u || (fast_prev_duty >= 50 && fast_zero >= 2u))
    {
      fast_trig = (uint8_t)((fast_pos + FAST_SLOTS - 1u) % FAST_SLOTS);
      fast_fill = FAST_POST;
      fast_drop = 0u;
      fast_zero = 0u;
    }
  }
  fast_prev_i = i;
  fast_prev_duty = duty;
}

static void process_block(const volatile uint32_t *buf)
{
  const uint32_t n = ADC_HALF_SETS;
  int64_t sum_sq = 0;
  int32_t dc = 0;
  uint32_t pot_sum = 0, cl_sum = 0;
  int32_t peak_raw = 0;
  int32_t abs_sum = 0;                 /* AMC1311: N − P (абсолютный энкодер) */

  for (uint32_t k = 0; k < n; k++)
  {
    const uint32_t s = ADC_CH_N;
    const uint32_t pair0 = buf[k * s + 0];
    const uint32_t pair1 = buf[k * s + 1];
    const uint32_t pair2 = buf[k * s + 2];
    const uint32_t pair3 = buf[k * s + 3];
    const uint32_t abs_pair = buf[k * s + 4];
    int32_t d = (int32_t)(pair0 & 0xFFFFu) -
                (int32_t)((pair0 >> 16) & 0xFFFFu);
    d -= i_offset;                       /* вычитаем калиброванный ноль */
    diff[k] = (int16_t)d;
    dc += d;
    sum_sq += (int64_t)d * d;
    pot_sum += pair2 & 0xFFFFu;
    cl_sum  += pair3 & 0xFFFFu;
    /* Rank 5 CDR: ADC1 IN8 в младших 16 битах, ADC2 IN9 в старших.
       Сэмплирование VOUTP/VOUTN начинается одновременно. */
    abs_sum += (int32_t)((abs_pair >> 16) & 0xFFFFu) -
               (int32_t)(abs_pair & 0xFFFFu);

    int32_t ad = (d < 0) ? -d : d;
    if (ad > peak_raw) peak_raw = ad;
  }

  dc /= (int32_t)n;
  mc_pot_raw = pot_sum / n;
  uint32_t cl_raw = cl_sum / n;

  /* Абсолютный энкодер MT6701: обновляем угол/обороты/скорость каждый
     полублок (273 мкс). В контур идёт только при enc_src=1 (EA1). */
  enc_abs_update(abs_sum / (int32_t)n);

  /* Фильтр тока в фикспойнте: без мёртвой зоны на малых значениях */
  i_filt_fx = lp_fx(i_filt_fx, dc, 1);
  mc_i_meas = FROM_FX(i_filt_fx);

  mc_rms_sq = (uint32_t)(sum_sq / (int64_t)n);
  th_i2_acc += mc_rms_sq;
  th_i2_n++;
  mc_peak = (uint32_t)peak_raw;

  /* --- Калибровка нуля датчика тока при duty=0 и выключенном инверторе. --- */
  if (!mc_inverter_on && mc_duty == 0)
  {
    i_off_acc += dc + i_offset;          /* накапливаем СЫРОЕ значение */
    if (++i_off_n >= 64u)
    {
      int32_t off = i_off_acc / 64;
      if (off > -300 && off < 300) { i_offset = off; i_off_done = 1; }
      else                         { i_off_done = 0; }
      i_off_acc = 0; i_off_n = 0;
    }
  }
  else { i_off_acc = 0; i_off_n = 0; }

  /* --- Устав PA3 (момент), с нижним ограничением cl_min_abs. --- */
  int32_t clv = (int32_t)((cl_raw * current_limit_set) / (ADC_FULL - 100));
  int32_t tq_raw = clv;
  if (tq_mode && tq_imax)
    tq_raw = (int32_t)((cl_raw * (int32_t)tq_imax) / (ADC_FULL - 100));
  tq_pot_raw = (uint32_t)(tq_raw < 0 ? 0 : tq_raw);
  int32_t cl_min = (int32_t)cl_min_abs;
  if (cl_min > (int32_t)current_limit_set) cl_min = current_limit_set;
  cl_from_pot = (uint32_t)clamp(clv, cl_min, current_limit_set);

  /* --- БЫСТРЫЙ ПИК: по мгновенному максимуму блока, 3 блока подряд. --- */
  uint32_t peak_lim = current_limit_set * 2u;
  if (max_enable && mc_inverter_on && peak_raw >= (int32_t)peak_lim)
  {
    if (++peak_frames >= 10u) { trip_set(TRIP_PEAK); peak_frames = 0; }
  }
  else peak_frames = 0;

  fast_sample();   /* быстрый след срыва: раз в 8 блоков (~2.2 мс) */
}

/* ==========================================================================
 *  КОНТУР СКОРОСТИ + ЗАЩИТЫ (каждый SPEED_LOOP_DIV-й тик)
 * ========================================================================== */
/* --- Кольцо трассировки контура (см. LoopTrace_t в mc.h) ---------------
   Пишется в конце speed_and_limits, то есть на 225 Гц. Пока идёт выгрузка,
   запись останавливается: иначе кольцо (0.57 с) успевает перезаписаться и
   в файл попали бы два разных отрезка времени вперемешку. */
static LoopTrace_t loop_trace[LOOP_TRACE_N];
static uint16_t     loop_trace_idx = 0u;   /* слот следующей записи */
static uint16_t     loop_trace_cnt = 0u;   /* сколько записано, 0..LOOP_TRACE_N */
volatile uint8_t    mc_trace_dump_req = 0u;

/* --- Режим триггера (команда TD1) ----------------------------------------
   Запись идёт постоянно, пока не сработал триггер по расхождению задания и
   энкодера. После срабатывания пишется ещё TRACE_POST_N отсчётов, и только
   потом кольцо замирает и уходит на выгрузку. Так в файл попадает и то, что
   было ДО события: пост-запись плюс остаток кольца — примерно 0.42 с истории
   до триггера и 0.15 с после (пост-запись меньше кольца, иначе предыстория
   вытесняется целиком).
   Снимок по TD0 (просто TD) работает как раньше: выгружается то, что уже
   лежит в кольце, без ожидания события. */
#define TRACE_TRIG_RPM  200      /* порог |задание − энкодер|, об/мин */
#define TRACE_POST_N    32u      /* пост-запись; остальные 96 записей — предыстория */
static uint8_t  trace_arm  = 0u;  /* 1 — ждём триггер */
static uint8_t  trace_trig = 0u;  /* 1 — сработал, идёт пост-запись */
static uint16_t trace_post = 0u;

/* Взвести трассу на событие (команда TD1). */
void mc_trace_arm(void)
{
  mc_trace_dump_req = 0u;
  trace_trig = 0u;
  trace_post = 0u;
  trace_arm  = 1u;
}

/* Требование к размеру структуры: 256 x 16 = 4 КБ RAM. Если поле
   добавят или тип поменяют — сборка упадёт здесь, а не на нехватке памяти. */
typedef char loop_trace_size_check[(sizeof(LoopTrace_t) == 16u) ? 1 : -1];

/* ==========================================================================
 *  РЕЖИМ КУРКА: частота PB5, состояния, предел тока, адаптивный idle
 * ========================================================================== */
static void trigger_update(void)
{
  /* Вся работа с корзинами — под короткой критической секцией: EXTI PB5
     только добавляет счётчики в текущую корзину, а здесь мы её вращаем. */
  uint32_t pm = __get_PRIMASK();
  __disable_irq();
  uint32_t now = mc_us();
  if (!trig_q_init)
  {
    for (uint8_t i = 0; i < TRIG_Q_N; i++)
    {
      trig_q_good[i] = 0u;
      trig_q_bad[i] = 0u;
      trig_q_sum_us[i] = 0u;
    }
    trig_q_idx = 0u;
    trig_q_tick_us = now;
    trig_q_init = 1u;
  }
  else
  {
    uint32_t elapsed = now - trig_q_tick_us;
    if (elapsed >= DRILL_TRIG_QUAL_BUCKET_US)
    {
      uint32_t steps = elapsed / DRILL_TRIG_QUAL_BUCKET_US;
      if (steps >= TRIG_Q_N)
      {
        for (uint8_t i = 0; i < TRIG_Q_N; i++)
        {
          trig_q_good[i] = 0u;
          trig_q_bad[i] = 0u;
          trig_q_sum_us[i] = 0u;
        }
        trig_q_idx = 0u;
        trig_q_tick_us = now;
      }
      else
      {
        for (uint32_t s = 0; s < steps; s++)
        {
          trig_q_idx = (uint8_t)((trig_q_idx + 1u) & (TRIG_Q_N - 1u));
          trig_q_good[trig_q_idx] = 0u;
          trig_q_bad[trig_q_idx] = 0u;
          trig_q_sum_us[trig_q_idx] = 0u;
        }
        trig_q_tick_us += steps * DRILL_TRIG_QUAL_BUCKET_US;
      }
    }
  }
  uint32_t good = 0u, bad = 0u, period_sum = 0u;
  for (uint8_t i = 0; i < TRIG_Q_N; i++)
  {
    good += trig_q_good[i];
    bad += trig_q_bad[i];
    period_sum += trig_q_sum_us[i];
  }
  if (!pm) __enable_irq();

  uint8_t q_ok = 0u;
  uint16_t freq = 0u;
  if (enc_src && good >= DRILL_TRIG_QUAL_MIN_GOOD && period_sum > 0u)
  {
    uint32_t avg = period_sum / good;
    if (avg >= DRILL_PERIOD_MIN_US && avg <= DRILL_PERIOD_MAX_US)
    {
      uint32_t total = good + bad;
      /* 4 корзины × uint16: total <= 524280, поэтому счётчики в 32 битах
         не переполняются (total*25 < 13.2 млн). */
      if (bad == 0u ||
          (bad * 100u <= total * DRILL_TRIG_QUAL_BAD_PCT))
      {
        uint32_t f = 1000000UL / avg;
        if (f > 65535UL) f = 65535UL;
        freq = (uint16_t)f;
        q_ok = 1u;
      }
    }
  }

  if (!enc_src)
  {
    trig_state = TRIG_UNKNOWN;
    trig_signal_lost = 1u;
    trig_grace_active = 0u;
    drill_trig_valid = 0u;
    drill_freq_hz = 0u;
    return;
  }

  if (q_ok)
  {
    if (trig_grace_active)
    {
      uint32_t d = now - trig_grace_start_us;
      if (d > trig_diag_grace_max_us) trig_diag_grace_max_us = d;
      trig_grace_active = 0u;
    }
    trig_last_quality_us = now;
    trig_signal_lost = 0u;
    if (freq >= DRILL_F_ON_HZ)
      trig_state = TRIG_PRESSED;
    else if (freq <= DRILL_F_OFF_HZ)
      trig_state = TRIG_RELEASED;
    /* Между F_OFF и F_ON сохраняем предыдущее состояние (гистерезис). */
    drill_trig_valid = 1u;
    drill_freq_hz = freq;
    return;
  }

  /* Качество потока сейчас не подтверждено. Состояние курка сохраняем
     только до таймаута потери; отпускание/пуск по нему не разрешаем. */
  uint32_t loss_age = (trig_last_quality_us != 0u)
                    ? (now - trig_last_quality_us) : 0xFFFFFFFFu;
  if (trig_last_quality_us == 0u || loss_age > DRILL_TRIG_LOSS_TIMEOUT_US)
  {
    if (!trig_signal_lost) trig_diag_loss_count++;
    trig_signal_lost = 1u;
    trig_state = TRIG_UNKNOWN;
    trig_grace_active = 0u;
  }
  else
  {
    if (!trig_grace_active)
    {
      trig_grace_active = 1u;
      trig_grace_start_us = now;
      trig_diag_grace_count++;
    }
    uint32_t d = now - trig_grace_start_us;
    if (d > trig_diag_grace_max_us) trig_diag_grace_max_us = d;
  }
  drill_trig_valid = 0u;
  drill_freq_hz = 0u;
}

static uint32_t drill_base_limit(void)
{
  uint32_t b = drill_i_floor;
  if (drill_idle_valid)
  {
    uint32_t margin = (uint32_t)drill_i_idle_est / 5u;
    if (margin < DRILL_IDLE_MARGIN_MIN) margin = DRILL_IDLE_MARGIN_MIN;
    b = (uint32_t)drill_i_idle_est + margin;
    if (b < drill_i_floor) b = drill_i_floor;
  }
  if (b > current_limit_set) b = current_limit_set;
  return b;
}

static void drill_update(uint32_t dt_us)
{
  trigger_update();

  if (!drill_mode)
  {
    drill_request = 0u;
    drill_i_limit = 0u;
    return;
  }
  if (drill_boot_lock)
  {
    /* После reboot с сохранённым DR1 старый/удерживаемый сигнал PB5 не
       должен запускать мотор: ждём первый валидный отпущенный курок. */
    if (drill_trig_valid && drill_freq_hz <= DRILL_F_OFF_HZ)
      drill_boot_lock = 0u;
    else
    {
      drill_state = DRILL_OFF;
      drill_request = 0u;
      drill_i_limit = 0u;
      drill_debounce_us = 0u;
      return;
    }
  }
  if (!enc_src)
  {
    drill_state = DRILL_OFF;
    drill_request = 0u;
    drill_i_limit = 0u;
    return;
  }

  uint32_t set_u = (mc_rpm_set < 0) ? (uint32_t)(-mc_rpm_set) : (uint32_t)mc_rpm_set;
  uint32_t rpm_u = (mc_rpm_meas < 0) ? (uint32_t)(-mc_rpm_meas) : (uint32_t)mc_rpm_meas;
  uint8_t pressed = (drill_trig_valid && trig_state == TRIG_PRESSED) ? 1u : 0u;
  uint8_t released = (drill_trig_valid && trig_state == TRIG_RELEASED) ? 1u : 0u;
  /* Ограниченное пережидание кратковременной потери качества — только в уже
     установленном RUN. Оно не даёт разрешения на старт, не подтверждает
     отпускание, не сообщает валидную частоту и не маскирует STALL. */
  uint8_t hold_ok = ((drill_state == DRILL_RUN) && !drill_trig_valid &&
                     !trig_signal_lost && trig_state == TRIG_PRESSED) ? 1u : 0u;
  uint8_t hw_on = (HAL_GPIO_ReadPin(GPIOB, GPIO_PIN_4) == GPIO_PIN_RESET) ? 1u : 0u;
  uint8_t inhibited = (!mc_armed || inverter_sw == 2u || ol_mode || !hw_on) ? 1u : 0u;

  if (drill_rpm_pause_us > dt_us) drill_rpm_pause_us -= dt_us;
  else drill_rpm_pause_us = 0u;

  if (drill_state == DRILL_OFF || drill_state == DRILL_AUTOSTOP)
  {
    drill_request = 0u;
    drill_i_limit = 0u;
    drill_stall_us = 0u;
    drill_confirm_us = 0u;

    if (drill_state == DRILL_AUTOSTOP)
    {
      /* Пока действует UL0/OF/OL/PB4, защёлку не снимаем даже после
         отпускания курка: иначе удержание после снятия запрета запустит. */
      if (inhibited)
      {
        drill_off_us = 0u;
        return;
      }

      if (released)
      {
        drill_off_us += dt_us;
        if (drill_off_us >= DRILL_RELEASE_US)
        {
          drill_state = DRILL_OFF;
          drill_off_us = 0u;
          drill_debounce_us = 0u;
          drill_stop_reason = 0u;
        }
      }
      else drill_off_us = 0u;
      return;
    }

    if (inhibited)
    {
      drill_debounce_us = 0u;
      return;
    }

    if (pressed)
    {
      drill_debounce_us += dt_us;
      if (drill_debounce_us >= DRILL_ON_DEB_US)
      {
        drill_state = DRILL_START;
        drill_state_us = 0u;
        drill_confirm_us = 0u;
        drill_stall_us = 0u;
        drill_debounce_us = 0u;
        drill_off_us = 0u;
        drill_stop_reason = 0u;
        drill_idle_valid = 0u;
        drill_idle_us = 0u;
        drill_idle_rpm = 0u;
        drill_run_handoff = 0u;
      }
    }
    else drill_debounce_us = 0u;
    return;
  }

  if (mc_trip != TRIP_NONE)
  {
    drill_state = DRILL_AUTOSTOP;
    drill_stop_reason = 3u;
    drill_request = 0u;
    drill_i_limit = 0u;
    drill_state_us = 0u;
    drill_off_us = 0u;
    drill_stall_us = 0u;
    return;
  }

  /* Административный запрет (UL0/OF/OL/PB4) — защёлкнутый стоп до
     подтверждённого отпускания курка: после UL1/HB удержание не пустит. */
  if (inhibited)
  {
    drill_state = DRILL_AUTOSTOP;
    drill_stop_reason = 6u;
    drill_request = 0u;
    drill_i_limit = 0u;
    drill_state_us = 0u;
    drill_off_us = 0u;
    drill_stall_us = 0u;
    return;
  }

  /* Пропажа/невалидность PB5: в RUN допускается ограниченное пережидание до
     DRILL_TRIG_LOSS_TIMEOUT_US от последнего качественного окна; в START,
     SETTLE, STALL и остальных состояниях потеря сразу защёлкивает srs=5.
     Снятие защёлки — только после реально измеренной частоты <= F_OFF в
     течение DRILL_RELEASE_US, но не по тишине/потере сигнала. */
  if (!drill_trig_valid && !hold_ok)
  {
    drill_state = DRILL_AUTOSTOP;
    drill_stop_reason = 5u;
    drill_request = 0u;
    drill_i_limit = 0u;
    drill_state_us = 0u;
    drill_off_us = 0u;
    drill_stall_us = 0u;
    return;
  }

  if (released) drill_off_us += dt_us;
  else drill_off_us = 0u;
  if (drill_off_us >= DRILL_OFF_DEB_US)
  {
    drill_state = DRILL_OFF;
    drill_request = 0u;
    drill_i_limit = 0u;
    drill_state_us = 0u;
    drill_stall_us = 0u;
    drill_confirm_us = 0u;
    drill_off_us = 0u;
    return;
  }
  if (released)
  {
    /* Курок отпущен: токовое задание сразу в ноль, не дожидаясь OFF-дебаунса. */
    drill_request = 0u;
    drill_i_limit = 0u;
    drill_stall_us = 0u;
    drill_run_handoff = 0u;
    return;
  }

  drill_request = 1u;
  drill_state_us += dt_us;
  drill_state_ms = (drill_state_us / 1000u > 65535u) ? 65535u : (uint16_t)(drill_state_us / 1000u);

  /* Смена rpm_set — старая оценка idle недействительна; 300 мс не ловим stall. */
  if (drill_idle_rpm == 0u)
  {
    drill_idle_rpm = (set_u > 65535u) ? 65535u : (uint16_t)set_u;
  }
  else
  {
    int32_t df = (int32_t)set_u - (int32_t)drill_idle_rpm;
    if (df < 0) df = -df;
    int32_t th = (int32_t)set_u / 20;
    if (th < 200) th = 200;
    if (df > th)
    {
      drill_idle_rpm = (set_u > 65535u) ? 65535u : (uint16_t)set_u;
      drill_idle_valid = 0u;
      drill_idle_us = 0u;
      drill_rpm_pause_us = 300000u;
    }
  }

  /* PA3 — отдельный верхний предел тока DR1; не переопределяет cl_from_pot/TL/TQ.
     В DR1 tq_mode=0, поэтому tq_pot_raw — это отмасштабированное PA3 (0..CL). */
  uint32_t cap = tq_pot_raw;
  if (cap > current_limit_set) cap = current_limit_set;
  if (cap < DRILL_I_CAP_MIN_DEF) cap = DRILL_I_CAP_MIN_DEF;
  if (cap > current_limit_set) cap = current_limit_set;

  uint32_t base = drill_base_limit();
  if (base > cap) base = cap;      /* ручка PA3 главнее оценки I_idle */
  uint32_t imax = cap;
  uint32_t lim = base;
  if (lim > imax) lim = imax;

  /* Грубое управление пределом тока курком в рамках PA3:
     F_ON..F_MAP линейно от base до cap. Используется только свежая качественная
     средняя частота; при кратком пережидании в RUN частота не подставляется,
     удерживается последний рассчитанный предел. */
  uint32_t run_lim = imax;
  if (drill_trig_valid)
  {
    uint32_t x = 0u;
    const uint32_t fspan = (uint32_t)(DRILL_F_MAP_HZ - DRILL_F_ON_HZ);
    if (drill_freq_hz > DRILL_F_ON_HZ)
    {
      x = (uint32_t)(drill_freq_hz - DRILL_F_ON_HZ);
      if (x > fspan) x = fspan;
    }
    run_lim = base + (x * (imax - base)) / fspan;
    if (run_lim < base) run_lim = base;
    if (run_lim > imax) run_lim = imax;
    drill_map_lim = run_lim;
  }
  else if (hold_ok)
  {
    run_lim = drill_map_lim;
    if (run_lim < base) run_lim = base;
    if (run_lim > imax) run_lim = imax;
  }

  if (drill_state == DRILL_START)
  {
    uint32_t start_lim = ((uint32_t)drill_i_start > lim) ? (uint32_t)drill_i_start : lim;
    if (start_lim > imax) start_lim = imax;
    uint32_t target = (run_lim > start_lim) ? run_lim : start_lim;
    if (target > imax) target = imax;

    /* Ограниченный подъём от DP к пределу, который даст курок в RUN:
       не более CL и не дольше START_TIMEOUT; проверка вращения ниже. */
    uint32_t boost = (drill_state_us / 1000u) * DRILL_START_BOOST_CNT_PER_MS;
    if (boost > target - start_lim) boost = target - start_lim;
    lim = start_lim + boost;
    drill_i_limit = (uint16_t)lim;

    /* Вращение подтверждается на нижнем пороге (set/20, но не ниже
       150 об/мин): высокое задание больше не требует 20 % от него, пока
       мотор ещё под нагрузкой. */
    uint32_t thr = set_u / DRILL_START_CONFIRM_DIV;
    if (thr < 150u) thr = 150u;
    if (rpm_u >= thr) drill_confirm_us += dt_us;
    else drill_confirm_us = 0u;

    /* Отсчёт невращения начинается только после достижения target: пока
       предел тока ещё растёт, защита не должна срабатывать раньше, чем
       исчерпаны доступные по курку/CL токовые возможности. В START это
       время считаем в drill_stall_us (телеметрия stm). */
    if (rpm_u >= DRILL_START_PROGRESS_RPM)
    {
      drill_stall_us = 0u;
    }
    else if (lim >= target)
    {
      if (drill_stall_us < DRILL_START_NO_PROGRESS_US)
      {
        drill_stall_us += dt_us;
        if (drill_stall_us > DRILL_START_NO_PROGRESS_US)
          drill_stall_us = DRILL_START_NO_PROGRESS_US;
      }
    }
    else
    {
      drill_stall_us = 0u;
    }

    if (drill_confirm_us >= 100000u)
    {
      /* START подтвердил вращение — сразу переходим в RUN: предел по курку
         применяется уже в RUN, без таймаута стабилизации SETTLE. В RUN
         подъём потолка продолжается от текущего lim, а не скачком к run_lim. */
      drill_state = DRILL_RUN;
      drill_state_us = 0u;
      drill_confirm_us = 0u;    /* аккумулятор плавного роста лимита в RUN */
      drill_stall_us = 0u;
      drill_run_handoff = 1u;   /* короткое окно разгона без накопления STALL */
    }
    else if (drill_stall_us >= DRILL_START_NO_PROGRESS_US ||
             drill_state_us >= DRILL_START_TIMEOUT_US)
    {
      drill_state = DRILL_AUTOSTOP;
      drill_stop_reason = 2u;
      drill_request = 0u;
      drill_i_limit = 0u;
      drill_state_us = 0u;
      drill_off_us = 0u;
      drill_stall_us = 0u;
      return;
    }
  }
  else
  {
    /* RUN/STALL: предел от base до PA3 cap по частоте курка (см. run_lim). */
    lim = run_lim;
    if (drill_state == DRILL_RUN)
    {
      /* Вверх — плавно, не быстрее 1 отсчёта/мс от текущего drill_i_limit;
         вниз (в т.ч. при уменьшении PA3) — немедленно. */
      if (lim > (uint32_t)drill_i_limit)
      {
        uint32_t acc = drill_confirm_us + dt_us;
        uint32_t step = (acc / 1000u) * DRILL_RUN_BOOST_CNT_PER_MS;
        drill_confirm_us = acc % 1000u;
        acc = (uint32_t)drill_i_limit + step;
        if (lim > acc) lim = acc;
      }
      else
      {
        drill_confirm_us = 0u;
      }
      if (drill_run_handoff && drill_state_us >= DRILL_RUN_HANDOFF_US)
        drill_run_handoff = 0u;
    }
    if (lim > imax) lim = imax;
    drill_i_limit = (uint16_t)lim;

    /* Адаптивная оценка I_idle: медленно, только в установившемся RUN. */
    if (drill_idle_us < 0x80000000u) drill_idle_us += dt_us;
    if (drill_idle_us >= 20000u)
    {
      drill_idle_us = 0u;
      uint32_t duty_cap = (duty_lim_pct > 0u)
                        ? ((uint32_t)PWM_MAX * (uint32_t)duty_lim_pct) / 100u
                        : (uint32_t)PWM_MAX;
      int32_t err = (int32_t)mc_rpm_set - (int32_t)mc_rpm_meas;
      if (err < 0) err = -err;
      int32_t band = (int32_t)set_u / 10;
      if (band < 50) band = 50;
      int32_t id = (mc_i_meas < 0) ? -mc_i_meas : mc_i_meas;
      if (drill_state == DRILL_RUN && mc_inverter_on &&
          drill_trig_valid && err <= band &&
          mc_duty < (duty_cap * 80u) / 100u &&
          (uint32_t)id < (lim * 90u) / 100u)
      {
        if (!drill_idle_valid)
        {
          uint32_t e = (uint32_t)id;
          if (e < drill_i_floor) e = drill_i_floor;
          if (e > imax) e = imax;
          drill_i_idle_est = (uint16_t)e;
          drill_idle_valid = 1u;
        }
        else
        {
          int32_t est = (int32_t)drill_i_idle_est;
          est += ((int32_t)id - est) / 256;
          if (est < 0) est = 0;
          if ((uint32_t)est > imax) est = (int32_t)imax;
          drill_i_idle_est = (uint16_t)est;
        }
      }
    }

    /* STALL: низкие обороты + ток у предела + нагрузка/ШИМ, выдержка.
       Сразу после START→RUN короткое окно не накапливает stall. */
    uint8_t pending = 0u;
    if (drill_autostop_en && drill_rpm_pause_us == 0u && !drill_run_handoff)
    {
      uint32_t stall_rpm = (set_u * 30u) / 100u;
      if (stall_rpm < 200u) stall_rpm = 200u;
      uint32_t duty_cap = (duty_lim_pct > 0u)
                        ? ((uint32_t)PWM_MAX * (uint32_t)duty_lim_pct) / 100u
                        : (uint32_t)PWM_MAX;
      int32_t id = (mc_i_meas < 0) ? -mc_i_meas : mc_i_meas;
      int32_t ir = (mc_i_ref < 0) ? -mc_i_ref : mc_i_ref;
      uint8_t low_rpm = (rpm_u < stall_rpm) ? 1u : 0u;
      uint8_t load = ((uint32_t)id >= (lim * 70u) / 100u) &&
                     (((uint32_t)ir >= (lim * 80u) / 100u) ||
                      (mc_duty >= (duty_cap * 70u) / 100u));
      if (low_rpm && load) pending = 1u;
    }

    if (pending)
    {
      if (drill_state == DRILL_RUN)
      {
        drill_state = DRILL_STALL;
        drill_state_us = 0u;
        drill_run_handoff = 0u;
      }
      drill_stall_us += dt_us;
    }
    else
    {
      if (drill_state == DRILL_STALL)
      {
        drill_state = DRILL_RUN;
        drill_state_us = 0u;
        drill_confirm_us = 0u;    /* аккумулятор плавного роста лимита в RUN */
        drill_run_handoff = 0u;
      }
      drill_stall_us = 0u;
    }

    if (drill_stall_us >= (uint32_t)drill_auto_stop_ms * 1000u)
    {
      drill_state = DRILL_AUTOSTOP;
      drill_stop_reason = 1u;
      drill_request = 0u;
      drill_i_limit = 0u;
      drill_state_us = 0u;
      drill_off_us = 0u;
      drill_stall_us = 0u;
      return;
    }
  }

  drill_stall_ms = (drill_stall_us / 1000u > 65535u) ? 65535u : (uint16_t)(drill_stall_us / 1000u);
}

static void speed_and_limits(uint32_t dt_us)
{
  /* --- Источник скорости (SP0): импульсный PB5 или абсолютный MT6701 -----
     Оценщик/модель удалены — контур работает только по энкодеру.
     enc_src=0 — импульсный энкодер (enc_read_rpm), 1 — абсолютный (EA1). */
  static int32_t rpm_enc_fx = 0;
  if (enc_spd_flt_reset)
  {
    enc_spd_flt_reset = 0u;
    rpm_filt_fx = 0;
    rpm_enc_fx = 0;
  }
  int32_t rpm_enc = enc_src ? enc_abs_rpm_abs() : enc_read_rpm();
  int32_t rpm = rpm_enc;
  uint32_t fsh = rpm_filt_shift >= 1u ? rpm_filt_shift : 1u;
  if (rpm < 500 && fsh > 1u) fsh = 1u;
  rpm_filt_fx = lp_fx(rpm_filt_fx, rpm, (int32_t)fsh);
  mc_rpm_meas = FROM_FX(rpm_filt_fx);
  /* Независимая цепочка от энкодера: защиты пользуются ею. */
  rpm_enc_fx = lp_fx(rpm_enc_fx, rpm_enc, (int32_t)fsh);
  mc_rpm_enc = FROM_FX(rpm_enc_fx);
  if (mc_rpm_enc < 0) mc_rpm_enc = 0;

  /* Подтверждение стоянки для входа в drill: непрерывно, пока сырая скорость
     MT6701 ниже DRILL_STOP_MAX_RPM (5 об/мин), инвертор выключен и сигнал жив.
     Кратковременное падение на выбеге сбрасывает счётчик; застывший raw через
     500 мс делает enc_abs_signal_plausible() ложным и тоже сбрасывает его. */
  if (enc_src == 1u && !mc_inverter_on && enc_abs_signal_plausible() &&
      (uint32_t)rpm_enc < DRILL_STOP_MAX_RPM)
  {
    if (abs_still_us < 1000000000u) abs_still_us += dt_us;
  }
  else abs_still_us = 0u;

  /* По УСТАВКЕ, а не по измеренным оборотам: при набросе нагрузки вал
     просаживается, и выбор зоны по факту снижал Kp именно тогда, когда
     нужно вытаскивать обороты обратно (положительная обратная связь). */
  gains_update(mc_rpm_set, mc_rpm_meas);

  /* --- Действующий порог тока ------------------------------------------ */
  uint32_t now = HAL_GetTick();
  uint32_t lim;
  if (drill_mode)
  {
    lim = drill_i_limit;
    if (lim > current_limit_set) lim = current_limit_set;
  }
  else if (tq_mode)
  {
    lim = tq_imax ? tq_imax : current_limit_set;
  }
  else if (torque_limit)
  {
    if (mc_inverter_on && (now - on_tick) < START_LIMIT_TIME_MS)
      lim = current_limit_set;                /* окно пуска — полный момент */
    else
      lim = cl_from_pot;
  }
  else lim = current_limit_set;               /* TL0 — настройка из CL */

  /* Наброс нагрузки: пускаем ток до 1.6 длительного предела не дольше
     boost_time_ms (BT). Тепловая модель I^2t это учтёт — она уже есть.
     Только в режиме оборотов: в тяге предел задаёт TM, его не трогаем.
     Гистерезис: между форсажами пауза 1 с, иначе ток дёргается
     и I^2t копится до срыва.
     Форсаж включается ТОЛЬКО если мотор реально потребляет ток близко
     к пределу: на пустых качелях оборотов ошибка большая, а ток мал —
     подливать нечего, форсаж добавил бы раскачку. */
  int32_t err_abs = mc_rpm_set - mc_rpm_meas;
  if (boost_rest > 0)                      /* отдых после форсажа */
  {
    boost_rest = (boost_rest > dt_us) ? boost_rest - dt_us : 0;
  }
  else if (boost_time_ms > 0 && !tq_mode && !drill_mode && err_abs > mc_rpm_set / 4 &&
           mc_i_meas > (int32_t)(lim * 7 / 10))
  {
    boost_us += dt_us;
    if (boost_us < boost_time_ms * 1000u) lim = (lim * 16u) / 10u;
    else { boost_us = 0; boost_rest = 1000000u; }   /* 1 с остыть */
  }
  else if (err_abs < mc_rpm_set / 10) boost_us = 0;

#if MC_SL_START_ENABLE
  /* На пуске ток ограничен пусковым значением: момент не нужен, нужно
     стронуть вал и дождаться противо-ЭДС. Форсаж здесь тоже не помогает. */
  if (mc_sl_start_active())
  {
    uint32_t sl_lim = (uint32_t)MC_SL_I_MAX;
    if (sl_lim > current_limit_set) sl_lim = current_limit_set;
    if (lim > sl_lim) lim = sl_lim;
  }
#endif

  current_limit = lim;

  /* --- Защита от обрыва/отказа энкодера (SP0) ---------------------------
     Независимый признак — ВОЗРАСТ последнего принятого фронта (enc_last_us).
       * reason=1 — пропажа сигнала ПОСЛЕ подтверждённого движения
         (enc_moved: обороты достигали ENC_MOVE_RPM). Датчик/линия оборвались
         на ходу. Условие: rpe < ENC_STALL_RPM и возраст больше динамического
         порога (2.5 × последний принятый период, не меньше ENC_FAULT_MS =
         500 мс; на 1 об/мин ~2.5 с, на 0.5 об/мин 5 с). Быстрый путь: если
         контур насыщен (mc_i_ref у current_limit или mc_duty у ограничителя
         DL/PWM_MAX) — достаточно ENC_FAST_FAULT_MS (300 мс), чтобы мотор не
         успел разогнаться без ОС.
       * reason=3 — пуск/движение НЕ подтверждены: за ENC_START_CONFIRM_MS
         (1000 мс) ход так и не появился и нет свежих периодов
         (age_ms > ENC_START_CONFIRM_MS), НЕЗАВИСИМО от тока. Живой энкодер на
         10..29 об/мин ложного трипа не даёт — age_ms остаётся малым.
         Заклинивание при пуске по этому сигналу не отличить от обрыва
         датчика, поэтому безопаснее остановиться; OC/I²t продолжают вести
         перегруз. */
  {
    int32_t  rpe    = (mc_rpm_enc < 0) ? -mc_rpm_enc : mc_rpm_enc;
    uint8_t pot_stop_inhibit = pot_stopped ||
        (!tq_mode && !rpm_virt_sw && mc_pot_raw < 50u);
    uint8_t  driving = (mc_duty > (uint32_t)(PWM_MAX / 10)) ||
                       (mc_i_ref > (int32_t)(current_limit / 4));

    /* Для абсолютного MT6701 (EA1) — возраст последнего ДВИЖЕНИЯ угла и
       период оборота из |rpm|; свежесть сигнала проверяется отдельно
       (reason=2). Для импульсного — возраст фронта и последний период. */
    uint32_t age_ms;
    uint32_t last_period_ms;
    if (enc_src)
    {
      age_ms = enc_abs_move_age_ms();
      int32_t rp = enc_abs_rpm();
      if (rp < 0) rp = -rp;
      last_period_ms = (rp > 1) ? (uint32_t)(60000 / rp) : ENC_PERIOD_MAX_MS;
      if (last_period_ms < 1u) last_period_ms = 1u;
      if (last_period_ms > ENC_PERIOD_MAX_MS) last_period_ms = ENC_PERIOD_MAX_MS;

      /* Сигнал вне калиброванного диапазона / fail-safe AMC1311: 100 мс
         выдержки, только при работающем инверторе и если защита энкодера
         разрешена (EP1; EP0 отключает и эту ветку, как и TRIP_ENC reason 1/3). */
      if (enc_prot_enable && mc_inverter_on && !ol_mode && !enc_abs_ok())
      {
        if (abs_bad_since == 0u) abs_bad_since = now;
        else if ((now - abs_bad_since) > 100u)
        {
          enc_reason = 2u;      /* нет корректного сигнала абсолютного энкодера */
          trip_set(TRIP_ENC);
        }
      }
      else abs_bad_since = 0u;
    }
    else
    {
      age_ms = (mc_us() - enc_last_us) / 1000u;
      /* Динамический порог по последнему принятому периоду (enc_last_d):
         после обрыва он хранит последний нормальный период. */
      last_period_ms = enc_last_d / 1000u;
      if (last_period_ms < 1u) last_period_ms = 1u;
      if (last_period_ms > ENC_PERIOD_MAX_MS) last_period_ms = ENC_PERIOD_MAX_MS;
    }
    uint32_t dynamic_fault_ms = (last_period_ms * ENC_PERIOD_FACTOR_X10) / 10u;
    if (dynamic_fault_ms < ENC_FAULT_MS) dynamic_fault_ms = ENC_FAULT_MS;

    /* Насыщение контура скорости: уставка тока у предела или ШИМ у
       ограничителя (DL, иначе PWM_MAX). */
    uint32_t duty_cap = (duty_lim_pct > 0u)
                      ? ((uint32_t)PWM_MAX * (uint32_t)duty_lim_pct) / 100u
                      : (uint32_t)PWM_MAX;
    uint8_t loop_saturated =
        (mc_i_ref >= (int32_t)(current_limit * 85u / 100u)) ||
        (mc_duty >= duty_cap * 90u / 100u);

    if (rpe >= ENC_MOVE_RPM) enc_moved = 1u;   /* ход был — обрыв отличим */

    uint8_t enc_lost =
        !ol_mode && !tq_mode && mc_inverter_on && driving && !pot_stop_inhibit &&
        enc_prot_enable && enc_moved && rpe < ENC_STALL_RPM;

    if (enc_lost &&
        (age_ms > dynamic_fault_ms ||
         (loop_saturated && age_ms > ENC_FAST_FAULT_MS)))
    {
      enc_reason = 1u;        /* пропажа сигнала после подтверждённого движения */
      trip_set(TRIP_ENC);
    }

    if (!ol_mode && !tq_mode && mc_inverter_on && driving &&
        !pot_stop_inhibit && enc_prot_enable && !enc_moved && rpe < ENC_MOVE_RPM &&
        age_ms > ENC_START_CONFIRM_MS &&
        (now - on_tick) >= ENC_START_CONFIRM_MS)
    {
      enc_reason = 3u;        /* пуск/движение не подтверждены */
      trip_set(TRIP_ENC);
    }

    /* --- Потеря скорости при полном ШИМ (ревью Copilot docs/15) ------------
       Срыв 425.4 с в логе 12-42-36 (EF0, уставка 6044, DL40): оценка скорости
       рухнула 5140 → 1083 → 59 об/мин, ШИМ в упоре (duty = DL40), а trip=0 —
       старые ветки ловят только rpe < ENC_STALL_RPM (10) или вне диапазона.
       Здесь: уставка ≥ ENC_SPEED_LOSS_MIN_RPM, обороты ниже ENC_SPEED_LOSS_PCT %
       уставки и ШИМ у ограничителя дольше ENC_SPEED_LOSS_MS → TRIP_ENC, reason 4.
       Насыщение по ТОКУ не берём: при повороте ручки тока (TL, cl_from_pot)
       iref упирается в уменьшенный предел и обороты падают штатно — лог
       14-37 (t=383 с) дал ложный reason 4, когда ручка тока была скручена
       (current_limit 2.40 → 0.61 А, duty 4–11 %). Пуск не ловит: уставка
       идёт рампом, выдержка 100 мс. */
    {
      static uint32_t speed_loss_us = 0u;
      const int32_t set_abs = (mc_rpm_set < 0) ? -mc_rpm_set : mc_rpm_set;
      uint8_t spd_loss =
          !ol_mode && !tq_mode && mc_inverter_on && !pot_stop_inhibit &&
          enc_prot_enable && set_abs >= (int32_t)ENC_SPEED_LOSS_MIN_RPM &&
          (rpe * 100) < (set_abs * (int32_t)ENC_SPEED_LOSS_PCT) &&
          (mc_duty >= duty_cap * 90u / 100u);
      if (mc_trip != TRIP_NONE || !spd_loss)
      {
        speed_loss_us = 0u;
      }
      else
      {
        if (speed_loss_us < 1000000u) speed_loss_us += dt_us;
        if (speed_loss_us >= (uint32_t)ENC_SPEED_LOSS_MS * 1000u)
        {
          enc_reason = 4u;    /* обороты упали при насыщенном контуре */
          trip_set(TRIP_ENC);
        }
      }
    }
  }

  /* --- Защита от разноса: разгон выше RPM_MAX + 20 % ---------------------
     В SP0 скорость меряется энкодером, поэтому берём независимую цепочку
     mc_rpm_enc (тот же фильтр FR, что и у контура) — одиночный выброс
     периода её не поднимет. Ложные срабатывания от помех гасятся фильтром;
     при ОТКАЗЕ энкодера обороты, наоборот, падают, и разнос ловит предел
     скважности DL, а не эта защита. */
  {
    /* Подтверждение 50 мс подряд (ревью Copilot 24.12): одиночные выбросы
       отфильтрованной скорости давали ложную защёлку TRIP_OVERSPEED —
       в логе 11:05 renc max 6959 < 7200, а trip=5 сработал дважды.
       Время копим по dt_us, поэтому не зависит от SL (speed_loop_div).
       При активной защёлке счётчик обнуляется (ревью docs/13): после
       быстрого RS на всё ещё высокой скорости нужно новое окно 50 мс. */
    static uint32_t overspeed_us = 0u;
    int32_t rpm_prot = (mc_rpm_enc != 0) ? mc_rpm_enc : mc_rpm_meas;
    if (mc_trip != TRIP_NONE)
    {
      overspeed_us = 0u;   /* пока защёлка активна, подтверждение не копим */
    }
    else if (rpm_prot > (RPM_MAX + RPM_MAX / 5))
    {
      if (overspeed_us < 1000000u) overspeed_us += dt_us;
      if (overspeed_us >= 50000u)
        trip_set(TRIP_OVERSPEED);
    }
    else
    {
      overspeed_us = 0u;
    }
  }

  /* Блок «залипание показания» УДАЛЁН: он считал аварией неизменность
     ФИЛЬТРОВАННОГО mc_rpm_enc на установившемся режиме — а это норма, не
     отказ; плюс порог был в миллисекундах (now = HAL_GetTick), где 1500000u
     = 25 минут. Обрыв/отказ датчика уже ловят возраст enc_last_us (reason=1)
     и признак «пуск не подтверждён» (reason=3) — без ложных TRIP_ENC. */
  /* --- Достоверность датчика тока ------------------------------------------
     Есть заметный ШИМ — ток ОБЯЗАН быть. Нулевой ток при работающем
     двигателе означает обрыв шунта или усилителя, а не лёгкую нагрузку.
     Без этой проверки обрыв датчика молча снимает ВСЕ токовые защиты
     (OC, I2t, PEAK), а контур тока видит «тока нет» и открывает ключ
     до упора.
     Порог и выдержка взяты с запасом: 0.05 А заведомо ниже тока холостого
     хода любого якоря под ШИМ, 0.5 с длиннее переходного процесса. */
  {
    static uint32_t i_dead_us = 0;
    const int32_t I_MIN_OK = I_CNT_PER_A / 20;   /* 0.05 А в отсчётах */

    if (mc_inverter_on && !ol_mode &&
        mc_duty > (uint32_t)(PWM_MAX / 5) &&
        mc_i_meas < I_MIN_OK && mc_rms < (uint32_t)I_MIN_OK)
    {
      if (i_dead_us == 0) i_dead_us = now;
      else if ((now - i_dead_us) > 500000u)
      {
        /* Ток ноль и вал стоит — это обрыв ЯКОРЯ, а не датчика.
           Различаем, чтобы диагностика не врала. */
        if (mc_rpm_meas < 10) trip_set(TRIP_ARM);
        else                  trip_set(TRIP_ISENS);
      }
    }
    else i_dead_us = 0;

    /* Калибровка нуля не прошла: смещение неизвестно, значит неизвестен
       и ток. Работать с неизвестным током нельзя.
       Даём калибровке успеть набрать 64 блока после подачи питания:
       иначе пуск сразу после включения даёт ложный ISEN. */
    if (mc_inverter_on && !ol_mode && !i_off_done && HAL_GetTick() > 2000u)
      trip_set(TRIP_ISENS);
  }

  /* --- Потеря связи с ПК: управление идёт с ПК — обязаны видеть ПК ---
     Таймаут 5 с при пинге раз в секунду: пять пропущенных подряд
     считаются обрывом. Запас от случайной задержки USB. */
  if (rpm_virt_sw && mc_inverter_on && last_cmd_ms &&
      (HAL_GetTick() - last_cmd_ms) > 8000u)
  {
    trip_set(TRIP_COMM);
  }

  /* --- I^2t: тепловая модель. ТЕПЕРЬ С ЗАЩЁЛКОЙ.
         Порог масштабируется под действующий current_limit, иначе при
         поднятии лимита защита срабатывала бы намного позже (квадрат
         тока). current_limit учитывает и ручку PA3, и окно пуска.
         При current_limit == 0 (drill-режим взведён, но ещё/уже не запущен)
         порог th_max тоже был бы нулевым, и любой положительный шум тока
         давал бы ложный TRIP_THERMAL. Пока предел нулевой, защиту не
         интегрируем и не взводим, а старый интеграл медленно охлаждаем. --- */
  if (thermal_enable)
  {
    uint32_t th_max = (uint32_t)(((uint64_t)THERMAL_MAX_LIMIT
                       * current_limit * current_limit)
                       / ((uint64_t)CURRENT_LIMIT * CURRENT_LIMIT));
    if (current_limit > 0u && th_max > 0u)
    {
      int32_t ie = mc_i_meas - (int32_t)current_limit;
      if (ie > 0) thermal_integral += (uint32_t)(ie * ie) / 640u;
      else if (thermal_integral > 0) thermal_integral -= thermal_integral / 2560u;

      uint32_t p = (uint32_t)(((uint64_t)thermal_integral * 1000u) / th_max);
      mc_thi_pm = (p > 1000u) ? 1000u : p;
      if (thermal_integral > th_max)
        trip_set(TRIP_THERMAL);
    }
    else
    {
      if (thermal_integral > 0) thermal_integral -= thermal_integral / 2560u;
      mc_thi_pm = 0u;
    }
  }
  else { thermal_integral = 0; mc_thi_pm = 0u; }

  /* --- Режим 0/1: длительная перегрузка с авторестартом ----------------- */
  if (mc_inverter_on && !tq_mode && mc_trip == TRIP_NONE &&
      (current_prot_mode == 0 || current_prot_mode == 1))
  {
    /* Считаем по тикам контура скорости (~4.5 мс при блоке 0.28 мс и
       SL=16): 250 тиков это ~1.1 с, 1500 — ~6.7 с непрерывного
       превышения. Окно в 60 тиков (0.27 с) рубило бы на каждой работе
       «на пороге», которую TL как раз и задаёт. */
    uint32_t need = (current_prot_mode == 0) ? 250u : 1500u;
    /* «Ограничение момента» (TL) держит ток НА пороге — это штатный
       режим, а не авария. Трип только при выходе за 1.5 действующего
       порога (порог уже учитывает форсаж и CL от ручки). */
    uint32_t lim_oc = current_limit;
    if (torque_limit) lim_oc = (lim_oc * 3u) / 2u;
    if (mc_i_meas >= (int32_t)lim_oc)
    {
      if (++oc_frames > need) trip_set(TRIP_OC);
    }
    else oc_frames = 0;
  }

  /* --- Рампа уставки: строго раз в 40 мс, чтобы RU/RD/SS сохранили смысл */
  /* Границы сузили на ходу — подтягиваем уставку под новый потолок.
     Через рампу, а не рывком: мгновенное изменение уставки даёт удар
     тока и просадку, а RD для этого и существует. */
  if (rpm_virt_sw) {
    if (rpm_virt > rpm_hi) rpm_virt = rpm_hi;
    if (rpm_virt < rpm_lo) rpm_virt = rpm_lo;
  }
  if ((mc_us() - ramp_last_us) >= RAMP_PERIOD_US)
  {
    ramp_last_us = mc_us();

    rpm_target = rpm_virt_sw ? (int32_t)rpm_virt
                 : (int32_t)(rpm_lo + ((mc_pot_raw * (rpm_hi - rpm_lo)) / (ADC_FULL - 80)));  /* ручка оборотов доходит до 4015 отсчётов, а не до 4095: иначе верх задания недодаёт ~2 % */
    /* Край ручки даёт до 4095 отсчётов при делении на 4015 — задание может
       выйти за rpm_hi примерно на 2 %. Ограничиваем сразу: рампа в следующем
       такте клампится, а согласование в передаче автомата — нет, и уставка
       могла бы оказаться выше потолка. */
    rpm_target = clamp(rpm_target, (int32_t)rpm_lo, (int32_t)rpm_hi);

    if (rpm_ramp + (int32_t)ramp_step_up < rpm_target)
      rpm_ramp += (int32_t)ramp_step_up;
    else if (rpm_ramp > rpm_target + (int32_t)ramp_step_down)
      rpm_ramp -= (int32_t)ramp_step_down;
    else
      rpm_ramp = rpm_target;
    rpm_ramp = clamp(rpm_ramp, 0, (int32_t)rpm_hi);

    if (mc_inverter_on && soft_start < (uint32_t)PWM_MAX)
      soft_start += ss_step;
  }
  mc_rpm_set = mc_inverter_on ? rpm_ramp : rpm_target;


  /* --- Трассировка: пишем КАЖДЫЙ вызов контура (225 Гц) ------------------
     Телеметрия 10 Гц не видит колебаний с периодом 100..300 мс — а именно
     они и разбираются («волны» под нагрузкой). Кольцо на 128 отсчётов —
     0.57 с. Запись замирает, пока идёт выгрузка по TD: иначе провернуть
     кольцо успеет раньше, чем USB отдаст первую сотню строк. */
  if (!mc_trace_dump_req)
  {
    LoopTrace_t *tr = &loop_trace[loop_trace_idx];
    int32_t iv = (mc_i_meas < 0) ? -mc_i_meas : mc_i_meas;
    int32_t ir = (mc_i_ref  < 0) ? -mc_i_ref  : mc_i_ref;

    tr->u     = 0;
    tr->i     = (int16_t)(iv / (I_CNT_PER_A / 100));    /* 0.01 А */
    tr->w_est = 0;   /* резерв: оценщик удалён */
    tr->w_enc = (int16_t)mc_rpm_enc;
    tr->w_meas = (int16_t)mc_rpm_meas;                  /* то, что видит ПИД */
    tr->w_set = (int16_t)mc_rpm_set;
    tr->iref  = (int16_t)(ir / (I_CNT_PER_A / 100));    /* 0.01 А */
    tr->duty  = (uint16_t)mc_duty;

    loop_trace_idx = (uint16_t)((loop_trace_idx + 1u) % LOOP_TRACE_N);
    if (loop_trace_cnt < LOOP_TRACE_N) loop_trace_cnt++;

    /* --- Триггер события (TD1) -------------------------------------------
       Пока событие не случилось, кольцо просто крутится. Сработал порог —
       пишем ещё TRACE_POST_N отсчётов, затем замораживаем и запускаем
       выгрузку: в файле окажется и предыстория, и реакция на событие. */
    if (trace_arm && !trace_trig)
    {
      int32_t de = mc_rpm_set - mc_rpm_enc;
      if (de < 0) de = -de;
      if (de > TRACE_TRIG_RPM)
      {
        trace_trig = 1u;
        trace_post = TRACE_POST_N;
      }
    }
    else if (trace_trig)
    {
      if (trace_post > 0u && --trace_post == 0u)
      {
        trace_trig = 0u;
        trace_arm  = 0u;
        mc_trace_dump_req = 1u;   /* запись встанет, начнётся выгрузка */
      }
    }
  }
}

/* ==========================================================================
 *  КНОПКА
 * ========================================================================== */
static void button_task(void)
{
  uint32_t now = HAL_GetTick();
  uint32_t hw = HAL_GPIO_ReadPin(GPIOB, GPIO_PIN_4) ? 0u : 1u;  /* LOW = ВКЛ */
  uint32_t next;

  if (inverter_sw == 0)
  {
    if (hw != btn_raw_prev) { btn_deb_tick = now; btn_raw_prev = hw; }
    next = ((now - btn_deb_tick) > BTN_DEB_MS) ? hw : mc_inverter_on;
  }
  else
  {
    next = (inverter_sw == 1) ? 1u : 0u;
    btn_raw_prev = hw; btn_deb_tick = now;
  }

  /* Выход заперт до UL1: тумблер и ON не действуют. */
  if (!mc_armed) next = 0;

  /* Drill-режим: курок является запросом пуска/останова. UL/защиты остаются. */
  if (drill_mode)
  {
    /* PB4 остаётся аппаратным разрешением/стопом: курок не обходит его. */
    next = (drill_request && mc_armed && !ol_mode && inverter_sw != 2u && hw) ? 1u : 0u;
  }

  /* Новый пуск — только по фронту запроса, а не по его уровню. После
     аппаратного срыва mc_inverter_on уже 0, а тумблер может остаться
     включённым: без проверки фронта цикл снова поднимал бы MOE и пускал
     двигатель в ту же аварию каждый блок АЦП. Снять TRIP_HW можно
     выключением/включением тумблера, командой ON после HB или RS. */
  uint8_t req = next;   /* запрос до запирания под защёлкой */
  uint8_t start_edge = (req && !start_prev) ? 1u : 0u;

  if (req && !mc_inverter_on && start_edge && !hw_stop_pending)
  {
    /* Сброс контура при каждом пуске, но НЕ тепловой памяти: thermal_integral
       сохраняется между пусками, чтобы повторные циклы учитывали накопленный
       нагрев обмотки. Сбрасывается только осознанной командой RS
       (mc_trip_reset). Раньше trac_duty/mode0_oc_cnt/thermal_integral были
       static; сброс trac_duty/mode0_oc_cnt нужен, чтобы после токового потолка
       следующий пуск не начинался с нулевого разрешённого ШИМ. */
    control_reset(1);
    on_tick = now;
    start_tick = now;
    /* защёлки: перегрузку по току и обрыв энкодера кнопка снимает
       (обрыв датчика — не износ, его осмысленно пробовать повторно).
       Стоянка под током — тоже не износ, а лимит времени — снимаем. */
    if (mc_trip == TRIP_OC || mc_trip == TRIP_ENC ||
        mc_trip == TRIP_TQ_HOLD) mc_trip = TRIP_NONE;
    /* Аппаратная авария по TIM1_BKIN тоже снимается кнопкой: ключ уже
       погашен железом, здесь возвращаем MOE (RS делал бы то же самое).
       MOE поднимается ТОЛЬКО при снятии TRIP_HW: если активна защёлка,
       которую кнопка не снимает (PEAK/THERMAL/OVERSPEED), выход остаётся
       закрытым — иначе состояние противоречиво: «авария есть, выход жив». */
    if (mc_trip == TRIP_HW)
    {
      int32_t rpe = (mc_rpm_enc < 0) ? -mc_rpm_enc : mc_rpm_enc;
      if (!hw_stop_pending && rpe < RPM_MIN)
      {
        mc_trip = TRIP_NONE;
        __HAL_TIM_MOE_ENABLE(&htim1);
      }
      else
      {
        next = 0;
      }
    }
  }
  if (!next && mc_inverter_on)
  {
    control_reset(2);
  }
  /* Активная защёлка и окно останова после TRIP_HW запирают выход.
     Это не даёт тумблеру оставаться в состоянии ON под latch и не позволяет
     soft_start расти без реального разрешённого запуска. Авторестарт TRIP_OC
     в режиме 0 сохраняется (next не запирается). start_prev — по запросу req,
     а не по принудительному next, иначе включённый тумблер под защёлкой даёт
     ложный start_edge и мгновенно снимает защёлку. */
  if ((mc_trip != TRIP_NONE &&
       !(mc_trip == TRIP_OC && current_prot_mode == 0)) ||
      hw_stop_pending)
  {
    next = 0;
  }
  mc_inverter_on = next;
  start_prev     = req;

  /* Авторазблокировка после старта: один раз, через заданное время.
     Позволяет работать без панели (тумблер + задатчики). */
  if (!arm_auto_done && arm_delay_ms &&
      HAL_GetTick() >= arm_delay_ms)
  {
    arm_auto_done = 1;
    if (!mc_armed) mc_armed = 1;
  }
}

/* ==========================================================================
 *  ТЕЛЕМЕТРИЯ — формат кадров сохранён, ПК-софт менять не нужно
 * ========================================================================== */
static char zbuf[384];   /* отчёт AR/MD и дамп зон */

static uint8_t zone_try = 0;   /* сколько тиков уже пытались отдать таблицу зон */

static void zones_dump(void)
{
  int n = snprintf(zbuf, sizeof(zbuf), "{\"zones\":[");
  for (int i = 0; i < ZONES_N && n > 0 && n < (int)sizeof(zbuf) - 24; i++)
    n += snprintf(zbuf + n, sizeof(zbuf) - n, "%s[%ld,%ld,%ld,%ld]",
                  i ? "," : "",
                  (long)zone_rpm[i], (long)zone_kp[i],
                  (long)zone_ki[i], (long)zone_kd[i]);
  n += snprintf(zbuf + n, sizeof(zbuf) - n, "]}\r\n");

  if (n > 0 && n < (int)sizeof(zbuf))
  {
    uint8_t usb_ok  = (CDC_Transmit_FS((uint8_t *)zbuf, (uint16_t)n) == USBD_OK) ? 1u : 0u;
    uint8_t wifi_ok = mc_wifi_send(zbuf, (uint16_t)n);

    /* Таблица ушла хотя бы одному потребителю — запрос закрыт: и тюнер по USB,
       и панель по Wi-Fi получают её одинаково. Если не вышло ни там, ни там,
       повторяем, но не дольше пяти тиков. Иначе без USB-хоста
       CDC_Transmit_FS вечно возвращает BUSY, флаг не снимался, и telemetry()
       замолкала до перезагрузки — нажатие «Выгрузить зоны» по Wi-Fi глушило
       телеметрию целиком. */
    if (usb_ok || wifi_ok)     { mc_zone_dump_req = 0; zone_try = 0; }
    else if (++zone_try >= 5u) { mc_zone_dump_req = 0; zone_try = 0; }
  }
  else
  {
    mc_zone_dump_req = 0;
    zone_try = 0;
  }
}

static uint8_t enc_diag_try = 0;   /* сколько тиков уже пытались отдать дамп ER */

/* ER — дамп счётчиков умного ресинка 0/360 и режима EF (ревью Copilot docs/15):
   {"er":[принято,не_граница,направление,>2thr,>3exp],"ef":N,"agl":..,"ars":..,"arc":..} */
static void enc_diag_dump(void)
{
  int n = snprintf(zbuf, sizeof(zbuf),
      "{\"er\":[%lu,%lu,%lu,%lu,%lu],\"ef\":%u,\"agl\":%lu,\"ars\":%lu,\"arc\":%lu}\r\n",
      (unsigned long)enc_abs_smart_cnt(),
      (unsigned long)enc_abs_rej_bnd_cnt(),
      (unsigned long)enc_abs_rej_dir_cnt(),
      (unsigned long)enc_abs_rej_2thr_cnt(),
      (unsigned long)enc_abs_rej_3exp_cnt(),
      (unsigned)enc_abs_filter(),
      (unsigned long)enc_abs_glitch_cnt(),
      (unsigned long)enc_abs_resync_cnt(),
      (unsigned long)enc_abs_cross_cnt());
  if (n > 0 && n < (int)sizeof(zbuf))
  {
    uint8_t usb_ok  = (CDC_Transmit_FS((uint8_t *)zbuf, (uint16_t)n) == USBD_OK) ? 1u : 0u;
    uint8_t wifi_ok = mc_wifi_send(zbuf, (uint16_t)n);
    if (usb_ok || wifi_ok)     { mc_enc_diag_req = 0; enc_diag_try = 0; }
    else if (++enc_diag_try >= 5u) { mc_enc_diag_req = 0; enc_diag_try = 0; }
  }
  else
  {
    mc_enc_diag_req = 0;
    enc_diag_try = 0;
  }
}

/* Счётчики канала телеметрии: сформировано кадров, ушло по USB, потеряно
   из-за занятого USB (CDC BUSY). В журнале это поля tfr/uok/ubs. */
static uint32_t telem_frames = 0u;
static uint32_t usb_tx_ok     = 0u;
static uint32_t usb_busy      = 0u;
static uint32_t telem_fmt_over = 0u;   /* кадр не поместился в sbuf[1024] */

/* Кадр быстрого следа: 72 отсчёта по 5 полей, двумя частями по 36.
   Порядок хронологический, начало — за FAST_PRE до триггерного отсчёта.
   fs — номер следа, панель по нему склеивает части и отбрасывает повторы. */
static int fast_build(char *b, int cap, uint8_t part)
{
  const int half = (int)(FAST_N / 2u);
  int start = (int)fast_trig - (int)FAST_PRE;
  while (start < 0) start += (int)FAST_SLOTS;

  int n = snprintf(b, (size_t)cap,
                   "{\"ftn\":%u,\"ftp\":%u,\"fs\":%u,\"%s\":[",
                   (unsigned)FAST_N, (unsigned)FAST_PRE, (unsigned)fast_seq,
                   (part ? "ftb" : "fta"));
  if (n < 0 || n >= cap) return -1;

  for (int k = 0; k < half; k++)
  {
    int idx = (start + (int)part * half + k) % (int)FAST_SLOTS;
    int m = snprintf(b + n, (size_t)(cap - n),
                     "%s[%d,%d,%d,%d,%d]",
                     (k ? "," : ""),
                     (int)fast_trace[idx][0], (int)fast_trace[idx][1],
                     (int)fast_trace[idx][2], (int)fast_trace[idx][3],
                     (int)fast_trace[idx][4]);
    if (m < 0 || n + m >= cap) return -1;
    n += m;
  }

  {
    int m = snprintf(b + n, (size_t)(cap - n), "]}\r\n");
    if (m < 0 || n + m >= cap) return -1;
    n += m;
  }
  return n;
}
static void telemetry(void)
{
  mc_rms = (uint32_t)sqrtf((float)mc_rms_sq);
  thermal_tick();   /* раз в 100 мс — тепловая оценка обмотки */

  if (json_mode)
  {
    /* Быстрый след срыва: 20 тиков телеметрии, но кадр ft идёт через один —
       обычная телеметрия продолжает идти, и панель не теряет связь. Пауза
       fast_cool (30 тиков ≈ 3 с) не даёт повторным срабатываниям в цикле
       duty→0 запускать след непрерывно. Кольцо заморожено с готовности. */
    if (fast_cool) fast_cool--;
    if (mc_fast_dump_req && fast_fill == 0u)
    {
      mc_fast_dump_req = 0u;
      if (!fast_ready)
      {
        /* Ручной запрос без триггера: фиксируем последние 28 отсчётов. */
        fast_trig = (uint8_t)((fast_pos + FAST_SLOTS - FAST_N + FAST_PRE) % FAST_SLOTS);
        fast_ready = 1u;
        fast_seq++;
        fast_phase = 0u;
      }
      fast_hold = 24u;
      fast_cool = 30u;
    }
    if (fast_ready && fast_hold == 0u) { fast_hold = 24u; fast_cool = 30u; fast_phase = 0u; }
    if (fast_hold)
    {
      /* Цикл из 4 тиков: A, обычный, B, обычный. Одна посылка на тик —
         иначе ft + обычный кадр подряд перегружают UART 230400, и ftb
         успевает перезаписаться обычным кадром до опроса панели. */
      uint8_t phase   = (uint8_t)(fast_phase++ & 3u);
      uint8_t send_ft = (phase == 0u || phase == 2u) ? 1u : 0u;

      if (send_ft)
      {
        uint8_t fcur = jsel;
        int flen = fast_build(sbuf[fcur], (int)sizeof(sbuf[0]), (phase == 2u) ? 1u : 0u);
        if (flen > 0 && flen < (int)sizeof(sbuf[0]))
        {
          if (CDC_Transmit_FS((uint8_t *)sbuf[fcur], (uint16_t)flen) == USBD_OK)
            jsel ^= 1u;
          mc_wifi_send(sbuf[fcur], (uint16_t)flen);
        }
      }
      if (--fast_hold == 0u) { fast_ready = 0u; fast_drop = 0u; fast_zero = 0u; }
      if (send_ft) return;
      /* тики 1 и 3 — ниже уходит обычный кадр, связь не рвётся */
    }

    if (mc_zone_dump_req) { zones_dump(); return; }
    if (mc_enc_diag_req)  { enc_diag_dump(); return; }
    if (mc_trip_log_req)  { trip_log_dump(); return; }

    const unsigned dsu = (unsigned)duty_slew_up_peak;
    const unsigned dsd = (unsigned)duty_slew_dn_peak;
    uint32_t pm_trig = __get_PRIMASK();
    __disable_irq();
    uint32_t trig_age_us = mc_us() - trig_last_us;
    if (!pm_trig) __enable_irq();
    if (trig_age_us > 65535000u) trig_age_us = 65535000u;
    const unsigned long trig_age_ms = (unsigned long)(trig_age_us / 1000u);
    const unsigned drill_flags = (unsigned)((drill_mode ? 1u : 0u) |
                                            (drill_request ? 2u : 0u) |
                                            (drill_idle_valid ? 4u : 0u));
    /* Телеметрия собрана из нескольких коротких snprintf: в Debug O0 один
       вызов с ~100 аргументами давал кадр 680 Б и насыщал watermark стека.
       Формат JSON и порядок полей не меняются. */
    int len = snprintf(sbuf[jsel], sizeof(sbuf[jsel]),
      "{\"cur\":%ld,\"rms\":%lu,\"pot\":%lu,\"tqp\":%lu,\"rpm\":%ld,\"rpm_set\":%ld,\"renc\":%ld,"
      "\"limit\":%lu,\"auto\":%u,\"rip\":%u,\"on\":%u,\"on_sw\":%u,\"ul\":%u,\"cl\":%lu,\"cls\":%lu,\"dl\":%u,"
      "\"cn\":%lu,"
      "\"fr\":%lu,\"fd\":%lu,\"sl\":%lu,"
      "\"tl\":%u,",
      (long)mc_i_meas, (unsigned long)mc_rms, (unsigned long)mc_pot_raw, (unsigned long)tq_pot_raw,
      (long)mc_rpm_meas, (long)mc_rpm_set, (long)mc_rpm_enc,
      (unsigned long)current_limit, (unsigned)pid_auto, (unsigned)pid_ripple,
      (unsigned)mc_inverter_on, (unsigned)inverter_sw, (unsigned)mc_armed,
      (unsigned long)current_limit, (unsigned long)current_limit_set,
      (unsigned)duty_lim_pct, (unsigned long)cl_min_abs,
      (unsigned long)rpm_filt_shift, (unsigned long)derr_filt_shift, (unsigned long)speed_loop_div, (unsigned)torque_limit);
    if (len < 0 || len >= (int)sizeof(sbuf[0]))
    {
      telem_fmt_over++;
      len = -1;
    }
    if (len >= 0)
    {
      int n = snprintf(sbuf[jsel] + len, sizeof(sbuf[0]) - (size_t)len,
        "\"ss\":%lu,\"ru\":%lu,\"rd\":%lu,\"te\":%u,\"me\":%u,\"hw\":%u,\"ep\":%u,\"ad\":%lu,\"vs\":%u,"
        "\"vr\":%lu,\"rlo\":%lu,\"rhi\":%lu,\"prot\":%u,\"json\":%u,"
        "\"th\":%d,\"rr\":%d,\"pl\":%d,\"thp\":%d,\"thf\":%d,\"tht\":%d,\"thi\":%lu,",
        (unsigned long)ss_step, (unsigned long)ramp_step_up, (unsigned long)ramp_step_down,
        (unsigned)thermal_enable, (unsigned)max_enable, (unsigned)hw_enable, (unsigned)enc_prot_enable,
        (unsigned long)arm_delay_ms,
        (unsigned)rpm_virt_sw, (unsigned long)rpm_virt,
        (unsigned long)rpm_lo, (unsigned long)rpm_hi,
        (unsigned)current_prot_mode, (unsigned)json_mode,
        (int)mc_temp_x10, (int)mc_r_mohm, (int)mc_p_loss,
        (int)th_pct, (int)th_hot, (int)th_eta, (unsigned long)mc_thi_pm);
      if (n < 0 || len + n >= (int)sizeof(sbuf[0]))
      {
        telem_fmt_over++;
        len = -1;
      }
      else len += n;
    }
    if (len >= 0)
    {
      int n = snprintf(sbuf[jsel] + len, sizeof(sbuf[0]) - (size_t)len,
        "\"ol\":%u,\"olduty\":%lu,"
        "\"tq\":%u,\"tcap\":%lu,\"tband\":%lu,\"tdz\":%lu,"
        "\"trate\":%lu,\"timax\":%lu,\"tfloor\":%lu,\"thold\":%lu,"
        "\"iref\":%ld,\"duty\":%lu,\"trip\":%u,\"kp\":%ld,\"ki\":%ld,\"kd\":%ld,",
        (unsigned)ol_mode, (unsigned long)ol_duty,
        (unsigned)tq_mode, (unsigned long)tq_rpm_cap, (unsigned long)tq_band,
        (unsigned long)tq_dz, (unsigned long)tq_rate, (unsigned long)tq_imax,
        (unsigned long)tq_floor, (unsigned long)tq_hold_ms,
        (long)mc_i_ref, (unsigned long)mc_duty, (unsigned)mc_trip,
        (long)pid_kp, (long)pid_ki, (long)pid_kd);
      if (n < 0 || len + n >= (int)sizeof(sbuf[0]))
      {
        telem_fmt_over++;
        len = -1;
      }
      else len += n;
    }
    if (len >= 0)
    {
      int n = snprintf(sbuf[jsel] + len, sizeof(sbuf[0]) - (size_t)len,
        "\"kpu\":%ld,\"kiu\":%ld,\"kdu\":%ld,\"kpm\":%ld,\"kdm\":%ld,"
        "\"bk\":%ld,\"bki\":%ld,\"bkd\":%ld,"
        "\"cikp\":%ld,\"ciki\":%ld,\"ovr\":%lu,\"tfr\":%lu,\"uok\":%lu,\"ubs\":%lu,\"tfo\":%lu,\"esp\":%lu,\"eduty\":%lu,",
        (long)kp_user, (long)ki_user, (long)kd_user,
        (long)kp_mul, (long)kd_mul,
        (long)FROM_FX(kp_base_fx), (long)FROM_FX(ki_base_fx), (long)FROM_FX(kd_base_fx),
        (long)ci_kp, (long)ci_ki, (unsigned long)adc_overrun,
        (unsigned long)telem_frames, (unsigned long)usb_tx_ok, (unsigned long)usb_busy,
        (unsigned long)telem_fmt_over,
        (unsigned long)enc_spread_pct(), (unsigned long)mc_get_enc_duty());
      if (n < 0 || len + n >= (int)sizeof(sbuf[0]))
      {
        telem_fmt_over++;
        len = -1;
      }
      else len += n;
    }
    if (len >= 0)
    {
      int n = snprintf(sbuf[jsel] + len, sizeof(sbuf[0]) - (size_t)len,
        "\"eg\":%lu,\"eok\":%lu,\"ew\":%lu,\"eper\":%lu,\"eage\":%lu,\"emed\":%u,\"eglt\":%lu,\"egls\":%lu,\"eglw\":%lu,\"egla\":%lu,\"ereason\":%u,"
        "\"bst\":%u,\"bt\":%lu,"
        "\"wtx\":%lu,\"wdr\":%lu,\"wrx\":%lu,\"won\":%u,"
        "\"nc\":%u,\"nt\":%lu,\"nm\":%lu,"
        "\"tg\":%ld,\"rmp\":%ld,\"rs\":%u,\"rn\":%u,\"ht\":%u,\"hff\":%u,"
        "\"soft\":%lu,\"ecnt\":%u,\"mfw\":\"%s\",\"kl\":\"%s\",",
        (unsigned long)mc_get_enc_glitch(), (unsigned long)mc_get_enc_good(),
        (unsigned long)enc_win_us, (unsigned long)mc_get_enc_period_us(),
        (unsigned long)mc_get_enc_age_us(), (unsigned)mc_get_enc_med_active(),
        (unsigned long)mc_get_enc_gl(0), (unsigned long)mc_get_enc_gl(1),
        (unsigned long)mc_get_enc_gl(2), (unsigned long)mc_get_enc_gl(3),
        (unsigned)mc_get_enc_reason(),
        (unsigned)(boost_us > 0 && boost_us < boost_time_ms * 1000u),
        (unsigned long)boost_time_ms,
        (unsigned long)wifi_tx_frames, (unsigned long)wifi_tx_drops,
        (unsigned long)wifi_rx_cmds, (unsigned)mc_wifi_online(),
        (unsigned)nc_en, (unsigned long)nc_thr, (unsigned long)nc_mul,
        (long)rpm_target, (long)rpm_ramp, (unsigned)rst_src, (unsigned)rst_cnt,
        (unsigned)hw_cnt, (unsigned)hw_false_cnt,
        (unsigned long)soft_start, (unsigned)enc_ring_cnt, MCU_FW, mc_cmd_last());
      if (n < 0 || len + n >= (int)sizeof(sbuf[0]))
      {
        telem_fmt_over++;
        len = -1;
      }
      else len += n;
    }
    if (len >= 0)
    {
      int n = snprintf(sbuf[jsel] + len, sizeof(sbuf[0]) - (size_t)len,
        "\"swant\":%ld,\"sint\":%ld,\"wp\":%ld,\"ff\":%ld,"
        "\"aang\":%ld,\"arpm\":%ld,\"arev\":%ld,\"aok\":%u,\"araw\":%ld,\"aage\":%lu,"
        "\"amov\":%lu,\"amin\":%d,\"amax\":%d,\"esrc\":%u,\"stk\":%lu,\"pblk\":%lu,"
        "\"agl\":%lu,\"ars\":%lu,\"arc\":%lu,\"amd\":%lu,\"anr\":%lu,\"ef\":%u,\"dsu\":%u,\"dsd\":%u",
        (long)sp_want, (long)sp_integral_fx,
        (long)sp_want_pid, (long)sp_ff,
        (long)enc_abs_angle_d10(), (long)enc_abs_rpm(), (long)enc_abs_rev(),
        (unsigned)enc_abs_ok(), (long)enc_abs_raw(), (unsigned long)enc_abs_age_ms(),
        (unsigned long)enc_abs_move_age_ms(), (int)enc_abs_min(), (int)enc_abs_max(),
        (unsigned)enc_src, (unsigned long)mc_stack_used(),
        (unsigned long)(proc_max_cyc / 72u),
        (unsigned long)enc_abs_glitch_cnt(), (unsigned long)enc_abs_resync_cnt(),
        (unsigned long)enc_abs_cross_cnt(), (unsigned long)enc_abs_maxstep_d10(),
        (unsigned long)enc_abs_norange_cnt(), (unsigned)enc_abs_filter(),
        dsu, dsd);
      if (n < 0 || len + n >= (int)sizeof(sbuf[0]))
      {
        telem_fmt_over++;
        len = -1;
      }
      else len += n;
    }
    if (len >= 0)
    {
      int n = snprintf(sbuf[jsel] + len, sizeof(sbuf[0]) - (size_t)len,
        ",\"dr\":%u,\"dst\":%u,\"ftg\":%u,\"ftv\":%u,\"fper\":%u,\"ftage\":%lu,"
        "\"ipl\":%u,\"iid\":%u,\"stm\":%u,\"ase\":%u,\"asm\":%u,\"srs\":%u,\"dfl\":%u,\"cerr\":%u}\r\n",
        (unsigned)drill_mode, (unsigned)drill_state, (unsigned)drill_freq_hz,
        (unsigned)drill_trig_valid, (unsigned)trig_period_us, trig_age_ms,
        (unsigned)drill_i_limit, (unsigned)drill_i_idle_est,
        (unsigned)drill_stall_ms, (unsigned)drill_autostop_en,
        (unsigned)drill_auto_stop_ms, (unsigned)drill_stop_reason,
        drill_flags, (unsigned)mc_cmd_err);
      if (n < 0 || len + n >= (int)sizeof(sbuf[0]))
      {
        telem_fmt_over++;
        len = -1;
      }
      else len += n;
    }

    /* Не поместился в буфер — считаем и не отправляем обрезанный кадр. */

    if (len > 0 && len < (int)sizeof(sbuf[0]))
    {
      /* Запоминаем, в КАКОЙ буфер сейчас положен свежий кадр.
         Дальше jsel может переключиться (или не переключиться —
         если USB занят), но cur уже зафиксирован. */
      uint8_t cur = jsel;

      /* Двойной буфер: CDC не перезапишет кадр, пока USB передаёт прошлый.
         BUSY = кадр потерян; счётчики показывают, сколько именно. */
      uint8_t any_sent = 0u;
      telem_frames++;
      if (CDC_Transmit_FS((uint8_t *)sbuf[cur], (uint16_t)len) == USBD_OK)
      {
        usb_tx_ok++;
        any_sent = 1u;
        jsel ^= 1u;
      }
      else
      {
        usb_busy++;
      }

      /* Тот же кадр — в Wi-Fi модуль, но реже: WIFI_PERIOD_US вместо 100 мс.
         Берём ИМЕННО cur, а не sbuf[jsel^1]: jsel переключается только
         при успешной отправке по USB, и при отключённом кабеле выражение
         jsel^1 навсегда указывало бы на старый буфер — в Wi-Fi уходил бы
         замороженный кадр с длиной от нового. Кадр КОПИРУЕТСЯ внутри
         mc_wifi_send() в отдельный tx_buf, потому что DMA читает его
         асинхронно, а sbuf через 100 мс перезапишется.
         O-кадры (осциллограф) в Wi-Fi не шлём вообще — 2.3 МБ/с туда
         не влезет ни при каких настройках. */
      static uint32_t wifi_last_us = 0;
      if ((mc_us() - wifi_last_us) >= WIFI_PERIOD_US)
      {
        wifi_last_us = mc_us();
        mc_wifi_send(sbuf[cur], (uint16_t)len);
        any_sent = 1u;
      }
      /* Пики сбрасываем только после успешно принятого кадра: если кадр
         не влез или не ушёл ни по USB, ни в Wi-Fi, сохраняем их до
         следующей попытки, чтобы не потерять быстрые изменения duty. */
      if (any_sent)
      {
        duty_slew_up_peak = 0u;
        duty_slew_dn_peak = 0u;
      }
    }
  }
  else
  {
    uint8_t *b = txbuf[txsel];             /* двойной буфер */
    txsel ^= 1u;

    /* dt на канал: 6 каналов × (13.5+12.5) циклов при ADCCLK 12 МГц ≈ 13 мкс.
       В исходнике стояло 23 — ось времени в осциллографе на ПК врала. */
    int len = snprintf((char *)b, 128,
      "O,0,%u,%u,%ld,%lu,%lu,%lu,%ld,%ld,%u;",
      (unsigned)ADC_HALF_SETS, 13u,
      (long)mc_i_meas, (unsigned long)mc_rms, (unsigned long)mc_peak,
      (unsigned long)mc_pot_raw, (long)mc_rpm_meas, (long)mc_rpm_set,
      (unsigned)(mc_trip != TRIP_NONE));

    if (len > 0)
    {
      memcpy(b + len, diff, ADC_HALF_SETS * 2u);
      CDC_Transmit_FS(b, (uint16_t)(len + (int)(ADC_HALF_SETS * 2u)));
    }
  }
}

/* ==========================================================================
 *  ВЫГРУЗКА ТРАССИРОВКИ КОНТУРА — ТОЛЬКО В USB CDC
 *
 *  Строки "T,..." идут ИСКЛЮЧИТЕЛЬНО в USB. В Wi-Fi мост они не уходят
 *  никогда: панель ESP разбирает непрерывный поток JSON-кадров, и посторонние
 *  строки в нём ломают разбор — панель получала битые кадры и сбрасывала
 *  соединение. Трасса нужна на стенде с кабелем, поэтому её место в CDC.
 *
 *  Вызывается из главного цикла (mc_task), по одной строке за вызов: пока
 *  USB передаёт предыдущую, CDC_Transmit_FS возвращает BUSY, и темп задаёт
 *  сам USB, а не таймер. Буферы чередуются, чтобы не перезаписать кадр,
 *  который USB ещё читает.
 *
 *  Формат строки (порядок кольца, от старых к новым):
 *    T,<индекс>,<u В>,<i 0.01А>,<w_est>,<w_enc>,<w_set>,<iref 0.01А>,<duty>;
 * ========================================================================== */
#define TRACE_LINE_MAX  64u

static void trace_dump_step(void)
{
  static char    tbuf[2][TRACE_LINE_MAX];
  static uint8_t talt = 0u;
  static uint16_t tpos = 0u;      /* сколько строк уже отдано */
  static uint16_t tstart = 0u;    /* первый по времени отсчёт */
  static uint16_t tcount = 0u;    /* сколько отсчётов было в кольце на момент TD */
  static uint8_t  trun = 0u;

  if (!mc_trace_dump_req) { trun = 0u; return; }

  if (!trun)
  {
    /* Старт выгрузки: фиксируем объём и начало. Счётчик заполненности нужен,
       потому что до первого заполнения кольца там ещё нули — без него в файл
       ушли бы 256 строк, половина из которых мусор от старта платы. */
    tcount = loop_trace_cnt;
    if (tcount == 0u) { mc_trace_dump_req = 0; trun = 0; return; }
    tstart = (uint16_t)((loop_trace_idx + LOOP_TRACE_N - tcount) % LOOP_TRACE_N);
    tpos = 0u;
    trun = 1u;
  }

  const LoopTrace_t *tr = &loop_trace[(tstart + tpos) % LOOP_TRACE_N];

  int len = snprintf(tbuf[talt], TRACE_LINE_MAX, "T,%u,%d,%d,%d,%d,%d,%d,%d,%u;\r\n",
                     (unsigned)tpos, (int)tr->u, (int)tr->i,
                     (int)tr->w_est, (int)tr->w_enc, (int)tr->w_meas,
                     (int)tr->w_set, (int)tr->iref, (unsigned)tr->duty);
  if (len <= 0 || len >= (int)TRACE_LINE_MAX) { mc_trace_dump_req = 0; trun = 0; return; }

  if (CDC_Transmit_FS((uint8_t *)tbuf[talt], (uint16_t)len) != USBD_OK)
    return;                      /* USB занят — повторим эту же строку позже */

  talt ^= 1u;

  if (++tpos >= tcount)          /* отдано всё, что было записано */
  {
    mc_trace_dump_req = 0;
    trun = 0;
  }
}

/* ==========================================================================
 *  ИНДИКАЦИЯ
 *
 *  Код неисправности читается по частоте вспышек, а счётчики качества
 *  датчиков — скользящие (обнуляются раз в секунду), поэтому одна помеха
 *  при включении больше не держит аварийную индикацию до перезагрузки.
 * ========================================================================== */
uint32_t mc_led_pattern(void)
{
  /* Светодиод показывает ТОЛЬКО аварию: частое мигание 5 Гц.
     Режимы «жив» и коды неисправностей убраны — по просьбе владельца. */
  return (mc_trip != TRIP_NONE) ? 100u : 0u;
}

/* ==========================================================================
 *  ГЛАВНАЯ ЗАДАЧА
 * ========================================================================== */
/* ==========================================================================
 *  SP1: автомат восстановления после раскачки
 *
 *  Задача: после резкого сброса нагрузки контур в SP1 может уйти в
 *  устойчивое гуляние (модель теряет связь с валом, срез и возврат тяги
 *  идут циклами). Автомат ловит это по фронтам защёлки перелёта, плавно
 *  сводит задание к нулю, дожидается останова и запускает мотор заново
 *  штатным пуском. Включается только командой HV1 и только в SP1.
 * ========================================================================== */
void mc_task(void)
{
  uint8_t processed = 0;
  uint8_t slow_tick = 0;   /* 1 — этот блок совпал с тактом контура скорости */
  static uint8_t off_reset_done = 0u;

  /* БЫЛО: один блок за вызов — всё, что пришло за время отрисовки
     экрана, терялось (ovr рос). СТАЛО: разбираем все готовые блоки
     подряд в цикле, пока буфер снова не освободится. */
  while (half_ready || full_ready)
  {
    uint16_t seq = adc_seq;
    /* Если с прошлой обработки DMA выдал больше одного полубуфера, буфер
       уже перезаписан: pending-половина невалидна. Отбрасываем и
       ресинхронизируемся, чтобы не читать половину, в которую пишет DMA. */
    if ((uint16_t)(seq - adc_seq_seen) > 1u)
    {
      adc_seq_seen = seq;
      half_ready = 0;
      full_ready = 0;
      adc_overrun++;
      duty_tract_sat = 0u;
      break;
    }
    adc_seq_seen = seq;

    const volatile uint32_t *blk;
    if (half_ready)      { half_ready = 0; blk = &mc_adc_buf[0]; }
    else                 { full_ready = 0; blk = &mc_adc_buf[ADC_BUF_LEN / 2]; }

    loop_alive_us = mc_us();
    processed = 1;

    uint32_t now_us = mc_us();
    uint32_t dt_us = BLOCK_DT_US;

    /* Время process_block по счётчику циклов DWT (72 МГц) — телеметрия pblk, мкс. */
    const uint32_t cyc0 = DWT->CYCCNT;
    process_block(blk);
    {
      const uint32_t dtc = DWT->CYCCNT - cyc0;
      if (dtc > proc_max_cyc) proc_max_cyc = dtc;
    }
    drill_update(dt_us);
    button_task();

  /* --- стоп ручкой в ноль: до speed_and_limits(), чтобы сброс/подавление
     защиты энкодера срабатывали раньше проверок TRIP_ENC ----------------
     Ручка оборотов в нуле — штатный останов: после выдержки 150 мс делаем
     control_reset(2) и взводим pot_stopped; возврат ручки (порог выхода
     60 — гистерезис) — новый пуск: control_reset(1) и свежие on_tick/
     start_tick (окно ENC_START_CONFIRM_MS, как при пуске кнопкой).
     thermal_integral не трогаем: тепловая память не стирается ручкой.
     В тяге (TQ) ручка — tq_pot_raw; при виртуальном задатчике (RV)
     физический PA2 в нуле — НЕ команда стоп. */
  if (!mc_inverter_on || mc_trip != TRIP_NONE || ol_mode || drill_mode)
  {
    /* В drill-режиме PA2 задаёт скорость, а не разрешение работы: его ноль
       не должен защёлкивать останов. */
    pot_zero_tick = 0;
    pot_stopped = 0u;
  }
  else
  {
    uint32_t pot_now = HAL_GetTick();
    uint32_t pot_stop = tq_mode ? tq_pot_raw : mc_pot_raw;
    uint8_t pot_is_stop = (tq_mode || !rpm_virt_sw) ? 1u : 0u;
    uint32_t pot_exit = pot_stopped ? 60u : 50u;
    if (pot_is_stop && pot_stop < pot_exit)
    {
      if (pot_zero_tick == 0) pot_zero_tick = pot_now;
      if ((pot_now - pot_zero_tick) > 150u)
      {
        if (!pot_stopped)
        {
          control_reset(2);
          pot_stopped = 1u;
        }
      }
    }
    else
    {
      pot_zero_tick = 0;
      if (pot_stopped)
      {
        pot_stopped = 0u;
        control_reset(1);
        on_tick = pot_now;
        start_tick = pot_now;
      }
    }
  }

  /* --- статистика датчиков: скользящее окно 1 с --- */
  {
    int32_t delta = (int32_t)mc_pot_raw - (int32_t)pot_prev;
    int32_t dir = (delta > 30) ? 1 : ((delta < -30) ? -1 : 0);
    if (dir != 0 && pot_dir != 0 && dir != pot_dir) pot_glitch_win++;
    if (dir != 0) pot_dir = dir;
    pot_prev = mc_pot_raw;

    if ((now_us - enc_stat_us) > 1000000u)
    {
      enc_stat_us = now_us;
      enc_glitch_win = enc_glitch; enc_good_win = enc_good;
      enc_glitch = 0; enc_good = 0;
      enc_gl_timeout = 0; enc_gl_short = 0; enc_gl_width = 0; enc_gl_anom = 0;
      pot_glitch_win = 0;
    }
  }

  /* --- контур скорости: каждый speed_loop_div-й тик (~225 Гц) ---
     slow_tick помечает именно этот тик: внешний ПИД, прямая связь по току
     и обновление измерений живут только здесь. Между обновлениями их выход
     удерживается, а на быстром такте остаётся только ограничитель скорости
     нарастания уставки тока. */
  if ((++tick_cnt % (speed_loop_div ? speed_loop_div : 4u)) == 0u)
  {
    speed_and_limits(dt_us * (speed_loop_div ? speed_loop_div : 4u));
    slow_tick = 1u;
  }

  /* ======================= ВЫРАБОТКА ШИМ ============================== */
  if (mc_inverter_on) off_reset_done = 0u;
  if (!mc_inverter_on)
  {
    if (!off_reset_done)
    {
      control_reset(3);
      off_reset_done = 1u;
    }
    pot_zero_tick = 0;
  }
  else if (mc_trip != TRIP_NONE)
  {
    mc_duty = 0;
    pwm_apply(0);
    ci_integral_fx = 0;
    sp_integral_fx = 0;
    /* Уставку внешнего контура тоже в ноль: иначе RS или авторестарт по OC
       вернулись бы со старой уставкой, и slew потащил бы ток к ней сразу
       после снятия защиты. */
    sp_want = 0;
    i_ref_slew = 0;
    mc_i_ref = 0;
    sp_want_pid = 0;
    sp_ff = 0;
    i_ff_slow = 0;      /* среднее тока — тоже, иначе после снятия защиты
                           добавка утащит уставку вниз от прежнего тока */
    duty_tract_sat = 0u;
    /* Тяговая рампа — в ноль. Иначе авторестарт TRIP_OC в тяге возвращался бы
       со старым моментом (mc_i_ref = tq_ref_ramp на первом же блоке), тогда как
       RS через mc_trip_reset() обнуляет его. Поведение двух путей должно
       совпадать: после любой защёлки момент набирается заново с нуля. */
    tq_ref_ramp = 0;

    /* Авторестарт ТОЛЬКО для перегрузки по току в режиме 0. Пик, I^2t,
       обрыв энкодера и разгон — защёлки, снимаются командой RS или
       перезапуском кнопкой. */
    if (mc_trip == TRIP_OC && current_prot_mode == 0 &&
        (HAL_GetTick() - trip_time_ms) >= pause_time_ms)
    {
      mc_trip = TRIP_NONE;
      oc_frames = 0;
      soft_start = 0;
    }
  }
  else
  {
    /* ===== РАЗОМКНУТЫЙ КОНТУР =====================================
       Оба ПИД-контура пропускаем целиком: ШИМ идёт на ключ как есть.
       Интегралы держим в нуле, иначе при возврате в обычный режим они
       выстрелят накопленной за время отладки суммой. */
    if (ol_mode)
    {
      uint32_t d = ol_duty;

      if (ol_pot)   /* потенциометр -> ШИМ напрямую, 0..PWM_MAX */
        d = (mc_pot_raw * (uint32_t)PWM_MAX) / 4095u;

      if (d > (uint32_t)PWM_MAX) d = (uint32_t)PWM_MAX;

      /* Плавное нарастание оставляем: скачок ШИМ с нуля на полную —
         это бросок тока через ключ. */
      if (soft_start < (uint32_t)PWM_MAX && d > soft_start) d = soft_start;

      /* DL действует И в OL: предел скважности — защита от разноса, он не
         должен обходиться разомкнутым режимом (мотор и тут может разогнаться
         выше, чем нужно). В TQ предел уже применён в общем пути ниже. */
      if (duty_lim_pct > 0u)
      {
        uint32_t dl = ((uint32_t)PWM_MAX * (uint32_t)duty_lim_pct) / 100u;
        if (d > dl) d = dl;
      }

      mc_duty = d;
      pwm_apply(mc_duty);

      ci_integral_fx = 0;
      sp_integral_fx = 0;
      mc_i_ref = 0;
      /* Пока режим разомкнут, уставка контура не должна хранить прежнее
         значение: при выходе из OL первый же такт потянул бы ток к ней. */
      sp_want = 0;
      i_ref_slew = 0;
      sp_want_pid = 0;
      sp_ff = 0;
      i_ff_slow = 0;
      duty_tract_sat = 0u;
      continue;          /* не return: мы внутри цикла по блокам АЦП */
    }

    /* Останов ручкой в ноль уже обработан выше (pot_stopped взведён до
       speed_and_limits, там же control_reset(2) и сброс/подавление защиты
       энкодера). Здесь — только удержание нулевой скважности, пока ручка
       стоит в нуле или ниже порога выхода. */
    if (pot_stopped)
    {
      mc_duty = 0; pwm_apply(0);
      sp_integral_fx = 0; ci_integral_fx = 0;
      sp_kick_reset = 1u;
      duty_tract_sat = 0u;
      continue;      /* не return: мы внутри цикла по блокам АЦП */
    }

    /* --- 1. внешний контур: сколько тока просим --- */
    int32_t i_max = (int32_t)current_limit;

    /* Режим 2 (тест): защиты отключены, но ток всё равно физически
       ограничен внутренним контуром — по построению, а не таймером.
       В drill-режиме удвоение запрещено: педальный предел остаётся жёстким. */
    if (current_prot_mode == 2 && !drill_mode)
      i_max = (int32_t)(current_limit_set * 2u);

    /* --- Быстрый клип уставки по пределу тока ---------------------------
       speed_loop() и прямая связь считаются раз в 4.44 мс, а i_max может
       уменьшиться между их вызовами (ручка PA3, команда CL, смена режима).
       Без клипа здесь уставка жила бы выше предела до следующего такта
       контура. Ограничиваем и удерживаемую sp_want, и текущий выход slew:
       вверх это ничего не поднимает, только не даёт превысить предел. */
    int32_t i_clip = i_max;
    if (sp_want > i_clip) sp_want = i_clip;
    if (sp_want_pid > i_clip) sp_want_pid = i_clip;
    if (i_ref_slew > i_clip) i_ref_slew = i_clip;

    /* --- Переход ТЯГА -> КОНТУР СКОРОСТИ ---------------------------------
       В тяге i_ff_slow не обновляется, а i_ref_slew не следует за
       tq_ref_ramp. Если выйти из тяги молча, среднее тока окажется
       устаревшим (первая добавка даст ложный импульс до ±20 % предела),
       а slew потащит уставку к давно прошедшему значению. Один раз на
       переходе берём фактический ток и текущую тяговую уставку. */
    {
      static uint8_t tq_prev = 0u;
      if (tq_prev && !tq_mode)
      {
        i_ff_slow   = mc_i_meas;
        sp_ff       = 0;
        i_ref_slew  = tq_ref_ramp;
        sp_want     = tq_ref_ramp;
        sp_want_pid = tq_ref_ramp;
      }
      tq_prev = tq_mode;
    }

    if (tq_mode)
    {
      /* ---- ТЯГА: ток = ручка PA3, обороты свободны ----------------- */
      int32_t want = (int32_t)tq_pot_raw;

      /* свой предел момента: в тяге его обычно хотят выше */
      int32_t tq_lim = (int32_t)(tq_imax ? tq_imax : current_limit_set);
      if (want > tq_lim) want = tq_lim;

      /* мёртвая зона: шум потенциометра в нуле иначе дёргает вал */
      if (want < (int32_t)tq_dz) want = 0;
      else if (tq_floor && want < (int32_t)tq_floor)
        want = (int32_t)tq_floor;   /* ток трогания: сразу от порога */

      /* плавный сброс у потолка оборотов. Обрыв на потолке даёт рывок
         и раскачку, поэтому душим током за tq_band до него. */
      int32_t soft = (int32_t)tq_rpm_cap - (int32_t)tq_band;
      if (soft < 0) soft = 0;
      if (mc_rpm_meas > soft && tq_band > 0)
      {
        int32_t over = mc_rpm_meas - soft;
        int32_t k = 256 - (over * 256) / (int32_t)tq_band;
        if (k < 0) k = 0;
        want = (want * k) >> 8;
      }

      /* рампа тока — ограничение рывка. Строго раз в 40 мс, как RU/RD. */
      if ((mc_us() - tq_ramp_us) >= RAMP_PERIOD_US)
      {
        tq_ramp_us = mc_us();
        int32_t step = (int32_t)(tq_rate ? tq_rate : 15u);
        if (tq_ref_ramp < want)
          tq_ref_ramp = (want - tq_ref_ramp > step) ? tq_ref_ramp + step : want;
        else if (tq_ref_ramp > want)
          tq_ref_ramp = (tq_ref_ramp - want > step) ? tq_ref_ramp - step : want;
      }
      mc_i_ref = tq_ref_ramp;
      sp_want = tq_ref_ramp;   /* возврат в контур скорости — без ступеньки */

      /* стоянка под током: мотор без обдува с полным током греется
         быстрее, чем это увидит I^2t. Отдельный честный счётчик. */
      if (tq_hold_ms && mc_rpm_meas < 30 && mc_i_meas > (int32_t)(tq_lim / 3))
      {
        if (tq_hold_us == 0) tq_hold_us = HAL_GetTick();
        else if ((HAL_GetTick() - tq_hold_us) > tq_hold_ms)
          trip_set(TRIP_TQ_HOLD);
      }
      else tq_hold_us = 0;

      sp_integral_fx = 0;   /* контур скорости спит — интеграл не копим */
    }
    else
    {
      /* --- Внешний контур считается РАЗ В ТАКТ КОНТУРА (~225 Гц) --------
         Раньше speed_loop() вызывался на каждом блоке АЦП (~3.6 кГц), то
         есть 16 раз по одному и тому же измерению, и каждый раз копил
         err * 4.44 мс. Интеграл шёл в 16 раз быстрее реального времени,
         P и D пересчитывались по устаревшим данным. Теперь ПИД и прямая
         связь работают только на slow_tick, а между обновлениями их
         решение удерживается в sp_want: медленная петля одна, на быстром
         такте остались только slew и контур тока. */
      if (slow_tick)
      {
        /* ВНИМАНИЕ: здесь dt_us — БЫСТРЫЙ шаг (BLOCK_DT_US = 273 мкс), потому
           что это mc_task, а не speed_and_limits. Умножение на div даёт
           реальный интервал между вызовами контура (546 мкс при SL=2).
           Второй раз не масштабировать: внутри speed_loop() шаг идёт в
           интегратор как есть, isc при SP_INT_EQ_DIV=0 равен 1. */
        sp_want_pid = speed_loop(mc_rpm_set, mc_rpm_meas, i_max,
                                 dt_us * (speed_loop_div ? speed_loop_div : 4u));
        sp_want = sp_want_pid;
        sp_ff   = 0;    /* добавки нет, если прямая связь не работает */

        /* --- Прямая связь по току --------------------------------------
           Наброс нагрузки виден по току раньше, чем по оборотам. Берём
           отклонение от медленного среднего, чтобы не давать постоянного
           смещения: в установившемся режиме добавка равна нулю.
           Коэффициент 1/3 подобран по записям: при 1/2 добавка перекрывала
           работу ПИД и контур «подгазовывал». Добавка ограничена ±20 %
           предела тока: больший выброс тока виден и без выхода за эту вилку,
           а одному броску тока выкрутить уставку на весь предел не даём.
           Итоговая уставка в любом случае не выше current_limit.
           Фильтр среднего обновляется здесь же: 256 вызовов по 4.44 мс —
           это ~1.14 с; отклонение живёт дольше и FF успевает на наброс. */
        i_ff_slow += (mc_i_meas - i_ff_slow) / 256;

        /* Отклонение сглаживаем ОТДЕЛЬНО от среднего: сырое отклонение на ШИМ
           шумит и дёргало бы уставку. Затем мёртвая зона и коэффициент 1/3. */
        {
          int32_t d = mc_i_meas - i_ff_slow;
          ff_dev += (d - ff_dev) >> I_FF_DEV_SHIFT;
        }
        if (0)   /* SP0: прямая связь по току отключена */
        {
          int32_t dfi = ff_dev;
          int32_t dlim = (int32_t)(current_limit / 5u);   /* ±20 % предела */

          if (dfi < I_FF_THR_CNT && dfi > -I_FF_THR_CNT) dfi = 0;  /* мелочь не двигает уставку */
          else dfi /= 3;
#if I_FF_POS_ONLY
          if (dfi < 0) dfi = 0;   /* только наброс нагрузки, на сбросе работает ПИД */
#endif
          if (dfi >  dlim) dfi =  dlim;
          if (dfi < -dlim) dfi = -dlim;
          sp_ff = dfi;      /* для телеметрии: вклад прямой связи отдельно от ПИД */
          sp_want += dfi;
          if (sp_want > (int32_t)current_limit) sp_want = (int32_t)current_limit;
          if (sp_want < 0) sp_want = 0;
        }
      }

#if MC_SL_START_ENABLE
      /* На пуске моментом управляет автомат, а не ПИД: уставка тока
         задаётся ступенями mc_sl_i_cmd, slew и контур тока работают штатно.
         Интеграл держим в нуле — он начнёт копиться только после передачи. */
      if (mc_sl_start_active())
      {
        sp_want     = mc_sl_i_cmd;
        sp_want_pid = mc_sl_i_cmd;
        sp_ff       = 0;
        sp_integral_fx = 0;
      }
#endif




      int32_t dslew = sp_want - i_ref_slew;
      /* В бездатчиковом режиме уставку ведём втрое медленнее: быстрые
         ступеньки тока и давали те самые «подгазовки» (по записи скачки
         до 0,56 А за кадр при p99). */
      int32_t slew_max = (int32_t)I_REF_SLEW_MAX;
      if (dslew >  slew_max) dslew =  slew_max;
      if (dslew < -slew_max) dslew = -slew_max;
      i_ref_slew += dslew;
      mc_i_ref = i_ref_slew;




      tq_ref_ramp = mc_i_meas;   /* бесшовный переход в тягу */
      tq_hold_us = 0;
    }

#if MC_SL_START_ENABLE
    /* PRECHARGE: мост закрыт, ток ноль, ждём начала разгона.
       FAULT: пуск не удался — тоже держим выход в нуле, пока не будет нового
       старта через control_reset(1). Иначе после RS обычный ПИД незаметно
       подхватил бы привод другим алгоритмом управления. */
    if (mc_sl_state == MC_SL_PRECHARGE || mc_sl_state == MC_SL_FAULT)
    {
      mc_i_ref = 0;
      mc_duty = 0;
      ci_integral_fx = 0;
      pwm_apply(0);
      duty_tract_sat = 0u;
      continue;
    }
#endif

    /* --- 2. потолок ШИМ: soft-start + окно пуска --- */
    int32_t duty_max = PWM_MAX;
    if (soft_start < (uint32_t)PWM_MAX) duty_max = (int32_t)soft_start;

    /* Окно пуска ограничивает ШИМ только на раскрутке: 30 % от PWM_MAX —
       это ровно 27 % скважности, и если условие по времени не снимается
       (start_tick взводится повторно при сбросах контура), мотор навсегда
       остаётся без запаса по напряжению — на 6000 об/мин под нагрузкой он
       валился до 2500. Поэтому добавляем условие по оборотам: пока вал
       вращается, потолок пуска не действует. */
    /* Плюс страховка от «слепого» разгона: пока ход не подтверждён
       (enc_moved==0), пусковой потолок держим до ENC_START_CONFIRM_MS.
       Обычный пуск достигает 500 об/мин за <800 мс и снимает потолок как
       раньше — на нормальную работу не влияет, только на мёртвый энкодер. */
    if (START_PWM_MAX_PCT > 0 &&
        ((mc_rpm_meas < 500 && (HAL_GetTick() - start_tick) < START_PWM_TIME_MS) ||
         (!enc_moved && (HAL_GetTick() - start_tick) < ENC_START_CONFIRM_MS)))
    {
      int32_t sm = (PWM_MAX * (int32_t)START_PWM_MAX_PCT) / 100;
      if (duty_max > sm) duty_max = sm;
    }

    /* --- 2а. жёсткий предел скважности: защита от разноса ---
       Если энкодер откажет и обороты «пропадут», контур скорости начнёт
       просить всё больше тока, а тот — всё больше ШИМ. Этот потолок не даёт
       мотору разогнаться выше скорости, соответствующей заданному проценту.
       Задаётся командой DL, 0 = ограничение снято. */
    int32_t dl_pct = (int32_t)duty_lim_pct;
    if (dl_pct > 0)
    {
      int32_t dl = ((int32_t)PWM_MAX * dl_pct) / 100;
      if (duty_max > dl) duty_max = dl;
    }


    /* --- 3. внутренний контур: ШИМ под заданный ток --- */
    mc_duty = current_loop(mc_i_ref, mc_i_meas, duty_max, dt_us);
    /* Насыщение тракта: ШИМ в потолке, а ток не догоняет уставку. */
    duty_tract_sat = (mc_duty >= (duty_max - DUTY_SAT_MARGIN_CNT) &&
                      (mc_i_ref - mc_i_meas) > DUTY_SAT_I_LAG_CNT) ? 1u : 0u;
    pwm_apply_control(mc_duty);
  }
  }  /* конец while (half_ready || full_ready) */

  /* RS после TRIP_HW: ждать реального останова и выдержку, затем разрешить
     аппаратный выход. Пока pending установлен, button_task держит mc_inverter_on
     в нуле и не даёт soft_start расти под защёлкой. */
  if (hw_stop_pending)
  {
    int32_t rpe = (mc_rpm_enc < 0) ? -mc_rpm_enc : mc_rpm_enc;
    uint32_t now_ms = HAL_GetTick();
    if (rpe < RPM_MIN)
    {
      if (hw_stop_confirm_tick == 0u) hw_stop_confirm_tick = now_ms;
      if ((uint32_t)(now_ms - hw_stop_confirm_tick) >= 500u)
      {
        hw_stop_pending = 0u;
        hw_stop_confirm_tick = 0u;
        __HAL_TIM_MOE_ENABLE(&htim1);
      }
    }
    else
    {
      hw_stop_confirm_tick = 0u;
    }
  }

  /* Сторож контура: ни одного блока не пришло (сбой АЦП/DMA) */
  if (!processed)
  {
    if (loop_alive_us && (mc_us() - loop_alive_us) > 100000u)
    {
      mc_duty = 0; pwm_apply(0);
      duty_tract_sat = 0u;
    }
  }

  /* --- телеметрия строго раз в 100 мс, один раз за вызов --- */
  if ((mc_us() - telem_last_us) >= TELEM_PERIOD_US)
  {
    telem_last_us = mc_us();
    telemetry();
  }

  /* --- трасса контура: из ГЛАВНОГО цикла, по строке за вызов, только USB.
     В telemetry() её не ставим: оттуда кадр уходит и в Wi-Fi мост, а строки
     T в нём ломают разбор на панели ESP. --- */
  trace_dump_step();
}

/* ==========================================================================
 *  ИНИЦИАЛИЗАЦИЯ
 * ========================================================================== */
/* --- Контроль стека -------------------------------------------------------
   Стек растёт вниз от _estack (вершина RAM из linker script). Заполняем
   сигнатурой свободную часть — от нижней границы зарезервированной области
   до текущего SP — и потом считаем, сколько байт сигнатуры уцелело. Разница
   даёт фактический максимум использования: запас видно без отладчика.
   Заливка делается в mc_init(), то есть рано: тяжёлый путь (телеметрия со
   snprintf, USB, обработчики) идёт позже, его сигнатура и зацепит.
   Нижняя граница заливки — _ebss + _Min_Heap_Size. В прошивке куча не
   используется (нет malloc/realloc), поэтому _Min_Heap_Size=0 и сигнатурой
   покрывается весь доступный стек от _ebss до _estack (1328 Б по текущему map). */
extern uint32_t _estack;          /* из STM32F103C8TX_FLASH.ld, вершина RAM */
extern uint32_t _ebss;            /* конец .bss из linker script              */

#define MC_HEAP_RESERVE  0x000u   /* = _Min_Heap_Size в linker script */
#define MC_STACK_SIGN    0xA5A5A5A5u
#define MC_STACK_GUARD   32u      /* не заливать под самым SP */

static uint32_t stk_lo = 0u;      /* нижняя граница области стека */
static uint8_t  stk_ok = 0u;

static void stack_mark(void)
{
  uint32_t sp  = (uint32_t)__get_MSP();
  uint32_t lo  = (uint32_t)&_ebss + MC_HEAP_RESERVE;
  uint32_t end = (sp > MC_STACK_GUARD) ? (sp - MC_STACK_GUARD) : sp;

  stk_lo = lo;
  stk_ok = 0u;
  if (end <= lo) return;          /* некуда заливать — молча выходим */

  for (uint32_t *p = (uint32_t *)lo; p < (uint32_t *)end; p++) *p = MC_STACK_SIGN;
  stk_ok = 1u;
}

/* Сколько байт стека реально использовано на момент вызова. */
uint32_t mc_stack_used(void)
{
  if (!stk_ok) return 0u;

  const uint32_t *p = (const uint32_t *)stk_lo;
  const uint32_t *e = (const uint32_t *)&_estack;
  while (p < e && *p == MC_STACK_SIGN) p++;
  return (uint32_t)((uint32_t)&_estack - (uint32_t)p);
}

/* --- Команды USB: ISR только копирует строку -----------------------------
   mc_cmd_parse() меняет общее состояние (зоны, уставки, журнал), поэтому
   разбирать команды прямо в USB-прерывании нельзя: Wi-Fi-задача зовёт ту же
   функцию из главного цикла. ISR копирует пакет, разбор — mc_usb_cmd_poll()
   в главном цикле, по одному в такт. */
static uint8_t  usb_cmd_buf[128];
static volatile uint16_t usb_cmd_len = 0u;
static volatile uint8_t  usb_cmd_pending = 0u;

void mc_usb_cmd_put(const uint8_t *buf, uint32_t len)
{
  if (usb_cmd_pending) return;          /* прошлый ещё не разобран */
  if (len > sizeof(usb_cmd_buf)) len = sizeof(usb_cmd_buf);
  memcpy(usb_cmd_buf, buf, len);
  usb_cmd_len = (uint16_t)len;
  usb_cmd_pending = 1u;
}

void mc_usb_cmd_poll(void)
{
  uint8_t tmp[128];
  uint16_t n;

  if (!usb_cmd_pending) return;
  n = usb_cmd_len;
  if (n > sizeof(tmp)) n = sizeof(tmp);
  memcpy(tmp, usb_cmd_buf, n);
  usb_cmd_pending = 0u;
  mc_cmd_parse(tmp, n);
}

void mc_init(void)
{
  stack_mark();     /* первым делом: дальше стек только растёт */
  /* DWT cycle counter — замер времени process_block (телеметрия pblk, мкс). */
  CoreDebug->DEMCR |= CoreDebug_DEMCR_TRCENA_Msk;
  DWT->CYCCNT = 0u;
  DWT->CTRL |= DWT_CTRL_CYCCNTENA_Msk;
  /* Конфиг лежит в последней странице 128-КБ области. На настоящем
     F103C8 (64 КБ) такой страницы нет — обращения к ней дают HardFault.
     Размер flash — системный регистр 0x1FFFF7E0 (КБ). */
  flash_ok = (*(volatile uint16_t *)0x1FFFF7E0u >= 128u) ? 1u : 0u;
  if (flash_ok)
  {
    cfg_load();
  }
  /* SP0: энкодер-онли — миграция режимов/модели не нужна. */

  /* TIM2 — счётчик 1 МГц с прерыванием переполнения (расширение до 32 бит) */
  __HAL_RCC_TIM2_CLK_ENABLE();
  TIM2->PSC  = 71;
  TIM2->ARR  = 0xFFFF;
  TIM2->EGR  = TIM_EGR_UG;
  TIM2->SR   = 0;
  TIM2->DIER = TIM_DIER_UIE;
  TIM2->CR1  = TIM_CR1_CEN;
  HAL_NVIC_SetPriority(TIM2_IRQn, 1, 0);
  HAL_NVIC_EnableIRQ(TIM2_IRQn);

  /* Кнопка PB4 — вход с подтяжкой, активный LOW (обрыв провода = ВЫКЛ) */
  __HAL_RCC_GPIOB_CLK_ENABLE();
  GPIO_InitTypeDef g = {0};
  g.Pin  = GPIO_PIN_4;
  g.Mode = GPIO_MODE_INPUT;
  g.Pull = GPIO_PULLUP;
  HAL_GPIO_Init(GPIOB, &g);

  /* ПРИОРИТЕТЫ ПРЕРЫВАНИЙ. Раньше у всех стоял 0 и они конкурировали:
     USB мог задержать фронт энкодера и исказить измерение скорости.
       0 — энкодер (точность измерения времени важнее всего)
       1 — TIM2 overflow
       2 — DMA АЦП
       3 — USB (самый терпеливый) */
  HAL_NVIC_SetPriority(EXTI9_5_IRQn, 0, 0);
  HAL_NVIC_SetPriority(DMA1_Channel1_IRQn, 2, 0);
  HAL_NVIC_SetPriority(USB_LP_CAN1_RX0_IRQn, 3, 0);

  mc_inverter_on = 0;
  btn_raw_prev = 1;
  start_prev = 0u;
  mc_trip = TRIP_NONE;
  mc_armed = 0;          /* после подачи питания выход заперт до UL1 */
  control_reset(4);

  /* Восстановить только конфигурацию EA/DR; запуск, курок и выход — нет.
     DR1 после reboot дополнительно заперт до первого валидного отпускания. */
  if (cfg_boot_enc_src != enc_src) mc_enc_src_set(cfg_boot_enc_src);
  if (cfg_boot_drill_mode && enc_src == 1u)
  {
    mc_drill_set_mode(1u);
    drill_boot_lock = 1u;
  }

  ramp_last_us  = mc_us();
  telem_last_us = mc_us();
  start_tick    = HAL_GetTick();

  if (HAL_ADCEx_MultiModeStart_DMA(&hadc1, (uint32_t *)mc_adc_buf,
                                   ADC_BUF_LEN) != HAL_OK)
  {
    Error_Handler();
  }
  HAL_TIM_PWM_Start(&htim1, TIM_CHANNEL_1);
  __HAL_TIM_MOE_ENABLE(&htim1);
  pwm_apply(0);

  /* Разрешить прерывание аппаратного срыва. NVIC уже разрешён в Msp, но
     без бита BIE в TIM1->DIER таймер не выставит запрос вообще: железо
     погасит ключ, а прошивка об этом не узнает — trip останется 0,
     светодиод не мигнёт кодом 700, а регулятор накрутит интеграл в
     закрытый выход (при снятии аварии — бросок тока). */
  __HAL_TIM_ENABLE_IT(&htim1, TIM_IT_BREAK);

  /* Мост телеметрии в Wi-Fi модуль (USART3 + DMA). Ставится последним,
     чтобы основной контур уже был поднят; если модуль не подключён или
     не запитан — просто молчит, на управление не влияет. */
  mc_wifi_init();
}
