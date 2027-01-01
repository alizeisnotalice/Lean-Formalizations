module

public import Gap.Moving.ActualBandEnvelope

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace YauGap.Moving

/-- The integrable initial heat-time singularity in (W:8), with the factor of
the moving time retained through integration. -/
theorem short_heat_envelope_lintegral {t z : ℝ} (ht : 0 < t) (hz : 1 ≤ z) :
    (∫⁻ l in Ioo 0 (z*t), ENNReal.ofReal (1+(t/l)^(3/4 : ℝ))) ≤ ENNReal.ofReal (5*z*t) := by
  let J := Ioo 0 (z*t)
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  have hzt : 0 < z*t := mul_pos hz₀ ht
  have hμ : volume J ≠ ∞ := by rw [Real.volume_Ioo,sub_zero]; exact ENNReal.ofReal_ne_top
  have hpow : IntegrableOn (fun l : ℝ => l^(-(3/4 : ℝ))) J := 
    (intervalIntegral.integrableOn_Ioo_rpow_iff hzt).mpr (by norm_num)
  have hR (l : ℝ) (hl : l ∈ J) :
      (t/l)^(3/4 : ℝ) = t^(3/4 : ℝ)*l^(-(3/4 : ℝ)) := by
    rw [Real.div_rpow ht.le hl.1.le,Real.rpow_neg hl.1.le,div_eq_mul_inv]
  have hI : IntegrableOn (fun l : ℝ => 1+(t/l)^(3/4 : ℝ)) J := by
    apply ((integrableOn_const hμ (C := (1 : ℝ))).add (hpow.const_mul (t^(3/4 : ℝ)))).congr_fun
      _ measurableSet_Ioo
    intro l hl
    change 1+t^(3/4 : ℝ)*l^(-(3/4 : ℝ)) = 1+(t/l)^(3/4 : ℝ)
    rw [hR l hl]
  have hN : ∀ᵐ l ∂volume.restrict J, 0 ≤ 1+(t/l)^(3/4 : ℝ) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo] with l hl
    exact add_nonneg zero_le_one (Real.rpow_nonneg (div_nonneg ht.le hl.1.le) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hI hN]
  apply ENNReal.ofReal_le_ofReal
  have hp : (∫ l in J, l^(-(3/4 : ℝ))) = 4*(z*t)^(1/4 : ℝ) := by
    rw [show J = Ioo 0 (z*t) from rfl,restrict_Ioo_eq_restrict_Ioc,← intervalIntegral.integral_of_le hzt.le,
      integral_rpow (Or.inl (by norm_num : (-1:ℝ)< -(3/4 : ℝ)))]
    rw [show -(3/4 : ℝ)+1=1/4 by norm_num,Real.zero_rpow (by norm_num : (1/4 : ℝ) ≠ 0),sub_zero]
    ring
  have hIeq : (∫ l in J, 1+(t/l)^(3/4 : ℝ)) = z*t+4*t*z^(1/4 : ℝ) := by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun l hl => congrArg (1+·) (hR l hl)),
      integral_add (integrableOn_const hμ) (hpow.const_mul (t^(3/4 : ℝ))),
      setIntegral_const,Measure.real,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal hzt.le,
      smul_eq_mul,mul_one,integral_const_mul,hp,Real.mul_rpow hz₀.le ht.le]
    have hT : t^(3/4:ℝ)*t^(1/4:ℝ) = t := by
      rw [← Real.rpow_add ht,show (3/4:ℝ)+1/4=1 by norm_num,Real.rpow_one]
    calc
      _ = z*t+4*(t^(3/4 : ℝ)*t^(1/4 : ℝ))*z^(1/4 : ℝ) := by ring
      _ = _ := by rw [hT]
  rw [hIeq]
  have hz' : z^(1/4 : ℝ) ≤ z := by
    exact (Real.rpow_le_rpow_of_exponent_le hz (by norm_num : (1/4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  nlinarith only [mul_le_mul_of_nonneg_left hz' ht.le]

/-- The late-time part of the envelope has at most logarithmic occupation
when the log-time cutoff lies below the diffusion cutoff. -/
theorem late_heat_lintegral {T U z : ℝ} (hT : 0 < T) (hTU : 2*T ≤ U) (hz : 1 ≤ z) :
    (∫⁻ w in Iic (Real.log T),
       ENNReal.ofReal (if U < 2*(z*Real.exp w) then (1 : ℝ) else 0)) ≤
      ENNReal.ofReal (Real.log z) := by
  let J := Iic (Real.log T)
  let S := Ioi (Real.log T-Real.log z)
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  have hL : 0 ≤ Real.log z := Real.log_nonneg hz
  have hSub (w : ℝ) (hw : U < 2*(z*Real.exp w)) : w ∈ S := by
    have he : T/z < Real.exp w := (div_lt_iff₀ hz₀).mpr (by linarith only [hw,hTU])
    have hl := Real.log_lt_log (div_pos hT hz₀) he
    rw [Real.log_div hT.ne' hz₀.ne',Real.log_exp] at hl
    exact hl
  calc
    _ ≤ ∫⁻ w in J, S.indicator (fun _ => (1 : ℝ≥0∞)) w := by
      apply lintegral_mono
      intro w
      change ENNReal.ofReal (if U < 2*(z*Real.exp w) then (1:ℝ) else 0) ≤ _
      split
      · rw [indicator_of_mem (hSub w ‹_›),ENNReal.ofReal_one]
      · rw [ENNReal.ofReal_zero]; exact zero_le
    _ = (volume.restrict J) S := by rw [lintegral_indicator measurableSet_Ioi,setLIntegral_const,one_mul]
    _ ≤ ENNReal.ofReal (Real.log z) := le_of_eq (by
      rw [Measure.restrict_apply measurableSet_Ioi,show S ∩ J = Ioc (Real.log T-Real.log z) (Real.log T) from rfl,
        Real.volume_Ioc,show Real.log T-(Real.log T-Real.log z)=Real.log z by ring])

end YauGap.Moving
