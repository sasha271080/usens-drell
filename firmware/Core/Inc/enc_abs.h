/**
  ******************************************************************************
  * @file    enc_abs.h
  * @brief   Абсолютный магнитный энкодер MT6701 через AMC1311 (PB0/PB1).
  *
  *  Сигнал: аналоговая пила 0..360° за оборот (0…~1.82 В на входе AMC1311
  *  после делителя 2.2к/1.5к и RC 1к+100нФ). Разность выходов AMC1311
  *  читается каналами ADC1_IN8 (PB0, VOUTP) и ADC2_IN9 (PB1, VOUTN)
  *  одновременно в rank 5; полярность платы — N − P (старшие − младшие
  *  16 бит CDR-слова buf[k*s+4]).
  *
  *  Модуль вызывается из process_block() на каждом полублоке АЦП
  *  (BLOCK_DT_US = 273 мкс, 21 набор × 6 каналов). Считает угол (Q16),
  *  разворачивает его (обороты, направление), скорость по скользящему
  *  окну Δпозиции/Δt. В контур идёт только при enc_src = 1 (команда EA1);
  *  до проверки на железе enc_src = 0 (работает импульсный энкодер PB5).
  ******************************************************************************
  */
#ifndef ENC_ABS_H
#define ENC_ABS_H

#include <stdint.h>

void     enc_abs_reset(void);               /* полный сброс состояния (смена EA) */
void     enc_abs_set_zero(int32_t v);       /* AZ<raw>: raw при угле 0°         */
void     enc_abs_set_span(int32_t v);       /* AS<raw>: raw на оборот (360°)    */
void     enc_abs_set_filter(uint8_t m);     /* EF: 0 выкл, 1 медиана 3, 2 медиана 5 */
uint8_t  enc_abs_filter(void);              /* текущий режим EF                 */
void     enc_abs_update(int32_t raw);       /* из process_block, каждые 273 мкс */
int32_t  enc_abs_rpm(void);                 /* об/мин со знаком (направление)  */
int32_t  enc_abs_rpm_abs(void);             /* |об/мин| — для контура и защит  */
int32_t  enc_abs_angle_d10(void);           /* угол 0..3599 (0.1°)             */
int32_t  enc_abs_rev(void);                 /* целые обороты со знаком         */
int32_t  enc_abs_raw(void);                 /* последний raw (N−P, отсчёты)    */
int32_t  enc_abs_min(void);                 /* мин. raw с запуска              */
int32_t  enc_abs_max(void);                 /* макс. raw с запуска             */
uint32_t enc_abs_age_ms(void);              /* возраст последнего годного замера */
uint32_t enc_abs_move_age_ms(void);         /* возраст последнего движения, мс */
uint8_t  enc_abs_ok(void);                  /* 1 = сигнал в калиброванном диапазоне */
uint8_t  enc_abs_signal_plausible(void);    /* 1 = raw не у краёв и был отклик датчика */
uint32_t enc_abs_glitch_cnt(void);          /* agl: отклонённые шаги (без ресинка)     */
uint32_t enc_abs_resync_cnt(void);          /* ars: ресинхронизации (ABS_GLITCH_SKIP подряд) */
uint32_t enc_abs_cross_cnt(void);           /* arc: принятые переходы границы 0/360   */
uint32_t enc_abs_maxstep_d10(void);         /* amd: макс. |d| шага, 0.1°              */
uint32_t enc_abs_norange_cnt(void);         /* anr: отсчёты вне in_range              */
uint32_t enc_abs_smart_cnt(void);           /* умный ресинк принят (ER)               */
uint32_t enc_abs_rej_bnd_cnt(void);         /* отказ ресинка: не граница 0/360        */
uint32_t enc_abs_rej_dir_cnt(void);         /* отказ ресинка: не то направление       */
uint32_t enc_abs_rej_2thr_cnt(void);        /* отказ ресинка: |d| > 2·thr             */
uint32_t enc_abs_rej_3exp_cnt(void);        /* отказ ресинка: |d| > 3·exp_step+1      */

#endif /* ENC_ABS_H */
