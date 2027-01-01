/**
  ******************************************************************************
  * @file    enc_abs.c
  * @brief   Абсолютный магнитный энкодер MT6701 (аналоговая пила 0..360°)
  *          через AMC1311: угол, развёртка, обороты, скорость.
  ******************************************************************************
  */

#include "enc_abs.h"
#include "mc.h"

/* ==========================================================================
 *  НАСТРОЙКИ
 *
 *  raw — усреднённая за полублок АЦП (273 мкс) разность ADC1_IN9 − ADC1_IN8
 *  (VOUTN − VOUTP: на этой плате плюс на входе AMC1311 даёт N > P).
 *  Номинал: 0…1.824 В входа → ≈0…2264 отсчёта (1.824/3.3 · 4096).
 *  Точные zero/span уточняются по amin/amax на железе; в контур модуль
 *  идёт только после переключения enc_src=1 (EA1).
 * ========================================================================== */

#define ABS_RAW_ZERO_NOM    0
#define ABS_RAW_SPAN_NOM    2264

/* Допуск у краёв пилы (шум у нуля и максимума), отсчёты. */
#define ABS_EDGE_MARGIN     64
/* Правдоподобность сигнала для входа в drill: у самых краёв raw — отказ
   (обрыв/полка AMC1311); нужны свежие обновления АЦП и недавнее изменение raw
   (heartbeat), а не только накопленный когда-то размах. */
#define ABS_PLAUS_EDGE_MARGIN 8
#define ABS_DATA_MAX_AGE_US   100000u  /* данные АЦП не старше 100 мс */
#define ABS_RAW_HEARTBEAT_US  500000u  /* raw менялся не более 500 мс назад */

/* Глитч: скачок угла за блок больше порога. Базовый порог 20° (Q16 = 3641):
   на 6000 об/мин шаг 9.8°; выше ~8100 об/мин порог растёт как 1.5× ожидаемый
   шаг (на 10000 об/мин ≈ 24.6°) — иначе сам шаг пилы подходит к 20°.
   ABS_GLITCH_SKIP — сколько подряд глитчей до ресинхронизации. Было 8: на
   каждом обороте терялось 8 блоков ≈ 2.2 мс; по ревью Copilot 24.12 — 3. */
#define ABS_GLITCH_Q16      3641
#define ABS_GLITCH_SKIP     3u

/* Движение: сдвиг позиции на 3 отсчёта (≈0.48° = 87 Q16). */
#define ABS_MOVE_Q16        87

/* Окна скорости: кольцо из N позиций даёт N−1 интервалов по 273 мкс.
   Мелкое окно: 31·273 = 8463 мкс (выше 400–300 об/мин с гистерезисом);
   длинное: 31·12·273 = 101 556 мкс (низкие обороты, шаг 12 блоков).
   На старте длинное окно заполняется progressively: от 3 интервалов
   (9.8 мс) после 4-й записи до полного 101.6 мс. */
#define ABS_FINE_N          32u
#define ABS_COARSE_N        32u
#define ABS_COARSE_STRIDE   12u
#define ABS_FINE_MIN_RPM    400    /* порог перехода на мелкое окно         */
#define ABS_FINE_MIN_RPM_LOW 300   /* гистерезис: назад на длинное окно     */
#define ABS_COARSE_MIN_FILL 4u     /* минимум записей для оценки скорости   */

static int32_t  raw_zero = ABS_RAW_ZERO_NOM;
static int32_t  raw_span = ABS_RAW_SPAN_NOM;

static int32_t  last_raw  = 0;
static int32_t  raw_min   = 0, raw_max = 0;
static int32_t  hb_prev_raw = 0;   /* предыдущий годный raw для heartbeat */
static uint8_t  hb_have     = 0u;
static uint32_t raw_change_us = 0u; /* последнее изменение годного raw */
static uint8_t  mm_ok     = 0u;
static uint8_t  ok        = 0u;
static uint8_t  have_first = 0u;
static uint8_t  skip_cnt  = 0u;
static uint8_t  use_fine  = 0u;    /* гистерезис выбора окна скорости */
/* EF: отключаемый медианный фильтр сырого raw (до преобразования в угол).
   0 — выкл (по умолчанию), 1 — медиана 3, 2 — медиана 5 (по блокам 273 мкс).
   Медиана давит одиночные выбросы-помехи; на переходе 360→0 это не панацея
   (усреднённый блок «в середине» пилы — не иголка), там работают порог/ресинк. */
static uint8_t  filt_mode = 0u;
static int32_t  filt_buf[5];
static uint8_t  filt_n = 0u, filt_i = 0u;

static uint16_t angle_prev = 0u;   /* предыдущий угол Q16 (для развёртки) */
static int32_t  angle_q16  = 0;    /* текущий угол Q16 (0..65535)          */
/* Позиция Q16 — БЕЗЗНАКОВЫЙ счётчик с переносом (обёртка через 2^32 — это
   штатная работа, а не UB). Знаковые разности считаются как
   (int32_t)(a − b) — тоже по модулю 2^32. 2^32 Q16 = 65536 оборотов
   (при 6000 об/мин — ~11 минут между обёртками, для окон < 0.11 с разности
   всегда малы). */
static uint32_t pos_q16    = 0u;
static uint32_t rev_raw    = 0u;   /* обороты: беззнаковый счётчик, к знаковому
                                      приводится через (int32_t)rev_raw        */
static int32_t  rpm_val    = 0;    /* скорость со знаком, об/мин               */

/* Диагностика для разбора недосчёта arev/калибровки (копятся до enc_abs_reset):
   agl — отклонённые шаги (|d| > порога; принятые умным ресинком не входят);
   ars — ресинхронизации
   (skip_cnt >= ABS_GLITCH_SKIP); arc — принятые переходы границы 0/360 (rev ±);
   amd — максимальный |d| шага в Q16 (геттер отдаёт 0.1°); anr — отсчёты вне
   in_range. */
static uint32_t glitch_cnt  = 0u;
static uint32_t resync_cnt  = 0u;
static uint32_t cross_cnt   = 0u;
static uint32_t maxstep_q16 = 0u;
static uint32_t norange_cnt = 0u;

/* Счётчики умного ресинка у границы 0/360 (ревью Copilot docs/15, вывод
   командой ER): smart_cnt — принят; rej_* — почему шаг у границы не принят:
   не пересекает границу / не то направление / |d| > 2·thr / |d| > 3·exp+1. */
static uint32_t smart_cnt    = 0u;
static uint32_t rej_bnd_cnt  = 0u;
static uint32_t rej_dir_cnt  = 0u;
static uint32_t rej_2thr_cnt = 0u;
static uint32_t rej_3exp_cnt = 0u;

static uint32_t last_valid_us = 0u;   /* последний годный замер          */
static uint32_t last_move_us  = 0u;   /* последнее движение              */
static uint32_t move_pos_q16  = 0u;

static uint32_t ring_fine[ABS_FINE_N];
static uint8_t  fine_idx = 0u, fine_fill = 0u;
static uint32_t ring_coarse[ABS_COARSE_N];
static uint8_t  coarse_idx = 0u, coarse_fill = 0u, coarse_div = 0u;

void enc_abs_reset(void)
{
  const uint32_t now = mc_us();
  ok = 0u;
  have_first = 0u;
  skip_cnt = 0u;
  glitch_cnt = 0u;
  resync_cnt = 0u;
  cross_cnt = 0u;
  maxstep_q16 = 0u;
  norange_cnt = 0u;
  smart_cnt = 0u;
  rej_bnd_cnt = 0u;
  rej_dir_cnt = 0u;
  rej_2thr_cnt = 0u;
  rej_3exp_cnt = 0u;
  use_fine = 0u;
  filt_n = 0u;
  filt_i = 0u;
  angle_prev = 0u;
  angle_q16 = 0;
  pos_q16 = 0u;
  rev_raw = 0u;
  rpm_val = 0;
  last_valid_us = now;
  last_move_us = now;
  move_pos_q16 = 0u;
  mm_ok = 0u;
  raw_min = 0;
  raw_max = 0;
  hb_prev_raw = 0;
  hb_have = 0u;
  raw_change_us = now;
  fine_idx = 0u;
  fine_fill = 0u;
  coarse_idx = 0u;
  coarse_fill = 0u;
  coarse_div = 0u;
  for (uint16_t i = 0; i < ABS_FINE_N; i++) ring_fine[i] = 0u;
  for (uint16_t i = 0; i < ABS_COARSE_N; i++) ring_coarse[i] = 0u;
}

/* Калибровка с терминала/панели (команды AZ/AS, см. mc_cmd.c):
   raw_zero — raw при угле 0° (минимум пилы), raw_span — raw на оборот (360°).
   После изменения — сброс развёртки/колец (amin/amax начинают копиться заново). */
void enc_abs_set_zero(int32_t v)
{
  if (v >= 0 && v <= 4095)
  {
    raw_zero = v;
    enc_abs_reset();
  }
}

void enc_abs_set_span(int32_t v)
{
  if (v >= 500 && v <= 4095)
  {
    raw_span = v;
    enc_abs_reset();
  }
}

/* EF0/EF1/EF2 — отключаемый медианный фильтр сырого raw (до угла). */
void enc_abs_set_filter(uint8_t m)
{
  if (m > 2u) return;
  filt_mode = m;
  filt_n = 0u;
  filt_i = 0u;
}

uint8_t enc_abs_filter(void) { return filt_mode; }

void enc_abs_update(int32_t raw)
{
  const uint32_t now = mc_us();

  /* EF1/EF2: медиана по последним 3/5 блокам raw (до raw→угол). */
  if (filt_mode)
  {
    filt_buf[filt_i] = raw;
    filt_i = (uint8_t)((filt_i + 1u) % 5u);
    if (filt_n < 5u) filt_n++;
    const uint8_t m = (filt_mode == 1u) ? 3u : 5u;
    if (filt_n >= m)
    {
      int32_t t[5];
      uint8_t k;
      for (k = 0u; k < m; k++)
        t[k] = filt_buf[(uint8_t)((filt_i + 5u - 1u - k) % 5u)];
      for (k = 1u; k < m; k++)
      {
        const int32_t v = t[k];
        uint8_t j = k;
        while (j > 0u && t[j - 1u] > v) { t[j] = t[j - 1u]; j--; }
        t[j] = v;
      }
      raw = t[m / 2u];
    }
  }
  last_raw = raw;

  if (!mm_ok)
  {
    raw_min = raw;
    raw_max = raw;
    mm_ok = 1u;
  }
  else
  {
    if (raw < raw_min) raw_min = raw;
    if (raw > raw_max) raw_max = raw;
  }

  const uint8_t in_range =
      (raw >= (raw_zero - ABS_EDGE_MARGIN)) &&
      (raw <= (raw_zero + raw_span + ABS_EDGE_MARGIN)) ? 1u : 0u;
  ok = in_range;
  if (!in_range) norange_cnt++;

  if (in_range)
  {
    last_valid_us = now;

    /* Heartbeat текущего сигнала: любой сдвиг годного raw (включая шум ±1)
       обновляет отметку; застывший после движения raw через 500 мс перестаёт
       считаться живым. Это не накопленный размах, а свежесть изменений. */
    if (!hb_have)
    {
      hb_prev_raw = raw;
      hb_have = 1u;
      raw_change_us = now;
    }
    else if (raw != hb_prev_raw)
    {
      hb_prev_raw = raw;
      raw_change_us = now;
    }

    int32_t a = (int32_t)(((int64_t)(raw - raw_zero) * 65536LL) / (int64_t)raw_span);
    if (a < 0) a = 0;
    if (a > 65535) a = 65535;
    angle_q16 = a;

    if (!have_first)
    {
      have_first = 1u;
      angle_prev = (uint16_t)a;
      last_move_us = now;
      move_pos_q16 = 0u;
    }
    else
    {
      int32_t d = a - (int32_t)angle_prev;
      if (d < -32768) d += 65536;
      else if (d > 32767) d -= 65536;

      {
        const int32_t ad = (d < 0) ? -d : d;
        if ((uint32_t)ad > maxstep_q16) maxstep_q16 = (uint32_t)ad;
      }

      /* Порог глитча: базовые 20°, а выше ~8100 об/мин — 1.5× ожидаемый шаг
         за блок (rpm × 273 мкс / 60 × 360° × 1.5 = rpm × 0.447 Q16).
         64 бита (uint32 переполнялся бы на >96 тыс. об/мин; отрицание
         INT32_MIN — тоже сбой) и ограничение скоростью порога разноса. */
      int32_t thr = ABS_GLITCH_Q16;
      {
        const uint64_t r_abs = (rpm_val < 0) ? (uint64_t)(-(int64_t)rpm_val)
                                             : (uint64_t)rpm_val;
        const uint64_t adapt_raw = (r_abs * 44724u) / 100000u;
        const uint64_t adapt_cap =
            (uint64_t)(RPM_MAX + RPM_MAX / 5) * 44724u / 100000u;
        const int32_t adapt =
            (int32_t)((adapt_raw < adapt_cap) ? adapt_raw : adapt_cap);
        if (adapt > thr) thr = adapt;
      }

      if (d <= thr && d >= -thr)
      {
        const uint16_t ap = angle_prev;
        if (ap > 49152u && (uint32_t)a < 16384u) { rev_raw++; cross_cnt++; }      /* +1 оборот */
        else if (ap < 16384u && (uint32_t)a > 49152u) { rev_raw--; cross_cnt++; } /* −1 оборот */
        angle_prev = (uint16_t)a;
        skip_cnt = 0u;
        pos_q16 += (uint32_t)d;      /* беззнаковая арифметика с переносом */

        const int32_t dm = (int32_t)(pos_q16 - move_pos_q16);
        if (dm > ABS_MOVE_Q16 || dm < -ABS_MOVE_Q16)
        {
          last_move_us = now;
          move_pos_q16 = pos_q16;
        }
      }
      else
      {
        /* Выброс. Либо это переход через границу 0/360 (умный ресинк),
           либо пропуск. Ресинк — только если направление скачка совпадает
           с оценённой скоростью и |d| ≤ 3 ожидаемых шагов за блок (ревью
           Copilot docs/13: иначе шум у границы можно принять за оборот). */
        const uint16_t ap = angle_prev;
        const int32_t  ad = (d < 0) ? -d : d;
        const uint64_t ra = (rpm_val < 0) ? (uint64_t)(-(int64_t)rpm_val)
                                          : (uint64_t)rpm_val;
        const uint64_t exp_step = (ra * 29815u) / 100000u;   /* Q16 */
        const uint8_t  dir_ok = (rpm_val != 0) && ((d > 0) == (rpm_val > 0));
        const uint8_t  boundary = ((ap > 49152u && (uint32_t)a < 16384u) ||
                                   (ap < 16384u && (uint32_t)a > 49152u));
        const uint8_t  ok2thr = ((uint64_t)ad <= 2u * (uint64_t)thr) ? 1u : 0u;
        const uint8_t  ok3exp = ((uint64_t)ad <= 3u * exp_step + 1u) ? 1u : 0u;
        if (boundary && dir_ok && ok2thr && ok3exp)
        {
          /* Умный ресинк у границы 0/360: считаем оборот и сразу принимаем
             угол/позицию, не дожидаясь ABS_GLITCH_SKIP глитчей подряд
             (иначе после «среднего» блока на каждом обороте терялись 8 блоков).
             В glitch_cnt не входит — шаг принят, а не отброшен. */
          smart_cnt++;
          if (ap > 49152u) rev_raw++;
          else             rev_raw--;
          cross_cnt++;
          angle_prev = (uint16_t)a;
          skip_cnt = 0u;
          pos_q16 += (uint32_t)d;
          const int32_t dm = (int32_t)(pos_q16 - move_pos_q16);
          if (dm > ABS_MOVE_Q16 || dm < -ABS_MOVE_Q16)
          {
            last_move_us = now;
            move_pos_q16 = pos_q16;
          }
        }
        else
        {
          /* Причина отказа умного ресинка — счётчики для команды ER */
          if (!boundary)    rej_bnd_cnt++;
          else if (!dir_ok) rej_dir_cnt++;
          else if (!ok2thr) rej_2thr_cnt++;
          else              rej_3exp_cnt++;
          glitch_cnt++;
          if (++skip_cnt >= ABS_GLITCH_SKIP)
          {
            angle_prev = (uint16_t)a;
            skip_cnt = 0u;
            resync_cnt++;
          }
        }
      }
    }
  }

  /* --- кольца позиций: обновляем всегда, чтобы окно было готово ---------- */
  ring_fine[fine_idx] = pos_q16;
  fine_idx = (uint8_t)((fine_idx + 1u) % ABS_FINE_N);
  if (fine_fill < ABS_FINE_N) fine_fill++;

  coarse_div++;
  if (coarse_div >= ABS_COARSE_STRIDE)
  {
    coarse_div = 0u;
    ring_coarse[coarse_idx] = pos_q16;
    coarse_idx = (uint8_t)((coarse_idx + 1u) % ABS_COARSE_N);
    if (coarse_fill < ABS_COARSE_N) coarse_fill++;
  }

  /* --- скорость: Δпозиция/Δt по скользящему окну -------------------------- */
  if (in_range)
  {
    const int32_t rpm_old_abs = (rpm_val < 0) ? -rpm_val : rpm_val;

    /* гистерезис: 400 об/мин вверх на мелкое окно, 300 вниз — на длинное */
    if (!use_fine)
    {
      if (rpm_old_abs >= ABS_FINE_MIN_RPM) use_fine = 1u;
    }
    else
    {
      if (rpm_old_abs < ABS_FINE_MIN_RPM_LOW) use_fine = 0u;
    }

    int32_t rpm_new = rpm_val;
    if (use_fine)
    {
      if (fine_fill >= ABS_FINE_N)
      {
        const int32_t diff = (int32_t)(pos_q16 - ring_fine[fine_idx]);
        const int64_t den = 65536LL * (int64_t)((ABS_FINE_N - 1u) * BLOCK_DT_US);
        rpm_new = (int32_t)(((int64_t)diff * 60000000LL) / den);
      }
    }
    else if (coarse_fill >= ABS_COARSE_MIN_FILL)
    {
      /* Прогрессивное окно на старте: k = fill−1 интервалов (от 3 до 31),
         затем полное окно 31·12 = 372 блока = 101.6 мс. */
      const uint8_t k = (uint8_t)(coarse_fill - 1u);
      uint8_t newest;
      if (coarse_fill < ABS_COARSE_N) newest = (uint8_t)(coarse_fill - 1u);
      else newest = (uint8_t)((coarse_idx + ABS_COARSE_N - 1u) % ABS_COARSE_N);
      const uint8_t head = (uint8_t)((newest + ABS_COARSE_N - k) % ABS_COARSE_N);
      const int32_t diff = (int32_t)(pos_q16 - ring_coarse[head]);
      const int64_t den = 65536LL * (int64_t)k *
                          (int64_t)(ABS_COARSE_STRIDE * BLOCK_DT_US);
      rpm_new = (int32_t)(((int64_t)diff * 60000000LL) / den);
    }
    rpm_val = rpm_new;
  }
  else
  {
    rpm_val = 0;
  }
}

int32_t  enc_abs_rpm(void)         { return rpm_val; }
int32_t  enc_abs_rpm_abs(void)     { return (rpm_val < 0) ? -rpm_val : rpm_val; }
int32_t  enc_abs_angle_d10(void)   { return (int32_t)(((uint32_t)angle_q16 * 3600u) >> 16); }
int32_t  enc_abs_rev(void)         { return (int32_t)rev_raw; }
int32_t  enc_abs_raw(void)         { return last_raw; }
int32_t  enc_abs_min(void)         { return raw_min; }
int32_t  enc_abs_max(void)         { return raw_max; }
/* Правдоподобность аналогового тракта MT6701→AMC1311→АЦП:
   - последний raw внутри калиброванного диапазона и не у самых краёв (не 0/не полка);
   - АЦП обновляет годные отсчёты не старше 100 мс;
   - raw менялся не более 500 мс назад (heartbeat; ловит застывший после отклика raw).
   На совершенно тихом угле без шума вход потребует лёгкого шевеления вала;
   это сознательный компромисс: накопленный размах не доказывает живость сейчас. */
uint8_t enc_abs_signal_plausible(void)
{
  if (!ok || !hb_have || raw_span <= (2 * ABS_PLAUS_EDGE_MARGIN)) return 0u;
  const uint32_t now = mc_us();
  if ((uint32_t)(now - last_valid_us) > ABS_DATA_MAX_AGE_US) return 0u;
  if ((uint32_t)(now - raw_change_us) > ABS_RAW_HEARTBEAT_US) return 0u;
  const int32_t lo = raw_zero + ABS_PLAUS_EDGE_MARGIN;
  const int32_t hi = raw_zero + raw_span - ABS_PLAUS_EDGE_MARGIN;
  if (last_raw < lo || last_raw > hi) return 0u;
  return 1u;
}
uint32_t enc_abs_age_ms(void)      { return (mc_us() - last_valid_us) / 1000u; }
uint32_t enc_abs_move_age_ms(void) { return (mc_us() - last_move_us) / 1000u; }
uint8_t  enc_abs_ok(void)          { return ok; }
uint32_t enc_abs_glitch_cnt(void)  { return glitch_cnt; }
uint32_t enc_abs_resync_cnt(void)  { return resync_cnt; }
uint32_t enc_abs_cross_cnt(void)   { return cross_cnt; }
uint32_t enc_abs_maxstep_d10(void) { return (uint32_t)(((uint64_t)maxstep_q16 * 3600u) >> 16); }
uint32_t enc_abs_norange_cnt(void) { return norange_cnt; }
uint32_t enc_abs_smart_cnt(void)   { return smart_cnt; }
uint32_t enc_abs_rej_bnd_cnt(void) { return rej_bnd_cnt; }
uint32_t enc_abs_rej_dir_cnt(void) { return rej_dir_cnt; }
uint32_t enc_abs_rej_2thr_cnt(void){ return rej_2thr_cnt; }
uint32_t enc_abs_rej_3exp_cnt(void){ return rej_3exp_cnt; }
