module

public import Gap.Moving.HeatTimeEnvelope
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public noncomputable section

open MeasureTheory Set

namespace YauGap.Moving

theorem timeKernel_eq_one {t l : ℝ} (hl : 0 < l) (hlt : l ≤ t) : timeKernel t l = 1 :=
  min_eq_left (one_le_pow₀ ((one_le_div hl).mpr hlt))

theorem timeKernel_eq_power {t l : ℝ} (ht : 0 ≤ t) (hl : 0 < l) (htl : t ≤ l) :
    timeKernel t l = (t/l)^96 :=
  min_eq_right (pow_le_one₀ (div_nonneg ht hl.le) ((div_le_one hl).mpr htl))

/-- Exact Mellin integral of a heat moment below the moving time. -/
theorem timeKernel_short_moment {t a p : ℝ} (ht : 0 < t) (hpa : p < a) :
    IntegrableOn (fun l => timeKernel t l * (t/l)^p * l^a/l) (Ioo 0 t) ∧
      (∫ l in Ioo 0 t, timeKernel t l * (t/l)^p * l^a/l) = t^a/(a-p) := by
  have hE (l : ℝ) (hl : l ∈ Ioo 0 t) :
      timeKernel t l*(t/l)^p*l^a/l=t^p*l^(a-p-1) := by
    rw [timeKernel_eq_one hl.1 hl.2.le,one_mul,Real.div_rpow ht.le hl.1.le]
    calc
      _ = t^p*(l^(-p)*l^a*l^(-1 : ℝ)) := by
        rw [Real.rpow_neg hl.1.le,Real.rpow_neg hl.1.le,Real.rpow_one]
        ring
      _ = _ := by
        rw [← Real.rpow_add hl.1,← Real.rpow_add hl.1]
        congr 2
        ring
  have hExp : -1 < a-p-1 := by linarith only [hpa]
  have hI : IntegrableOn (fun l => t^p*l^(a-p-1)) (Ioo 0 t) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr hExp).const_mul (t^p)
  refine ⟨hI.congr_fun (fun l hl => (hE l hl).symm) measurableSet_Ioo,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hE,integral_const_mul,restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le ht.le,integral_rpow (Or.inl hExp),
    show a-p-1+1=a-p by ring,Real.zero_rpow (sub_pos.mpr hpa).ne',sub_zero,
    ← mul_div_assoc,← Real.rpow_add ht,show p+(a-p)=a by ring]

/-- Exact Mellin integral of the positive heat-time tail above any fixed
time greater than the moving time. -/
theorem timeKernel_long_moment {t L a : ℝ} (ht : 0 < t) (htL : t ≤ L) (ha : a < 96) :
    IntegrableOn (fun l => timeKernel t l * l^a/l) (Ioi L) ∧
      (∫ l in Ioi L, timeKernel t l * l^a/l) = t^96*L^(a-96)/(96-a) := by
  have hL := ht.trans_le htL
  have hE (l : ℝ) (hl : l ∈ Ioi L) :
      timeKernel t l*l^a/l = t^96*l^(a-96-1) := by
    have hl₀ := hL.trans hl
    rw [timeKernel_eq_power ht.le hl₀ (htL.trans hl.le),div_pow]
    calc
      _ = t^96*(l^(-96 : ℝ)*l^a*l^(-1 : ℝ)) := by
        rw [Real.rpow_neg hl₀.le,Real.rpow_neg hl₀.le,Real.rpow_one]
        rw [show l^(96 : ℝ)=l^(96:ℕ) by
          simpa only [Nat.cast_ofNat] using Real.rpow_natCast l 96]
        ring
      _ = _ := by
        rw [← Real.rpow_add hl₀,← Real.rpow_add hl₀]
        congr 2
        ring
  have ha' : a-96-1 < -1 := by linarith only [ha]
  have hI : IntegrableOn (fun l => t^96*l^(a-96-1)) (Ioi L) :=
    (integrableOn_Ioi_rpow_of_lt ha' hL).const_mul (t^96)
  refine ⟨hI.congr_fun (fun l hl => (hE l hl).symm) measurableSet_Ioi,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hE,integral_const_mul,integral_Ioi_rpow_of_lt ha' hL]
  rw [show a-96-1+1=a-96 by ring]
  have hNe : 96-a ≠ 0 := (sub_pos.mpr ha).ne'
  have hNe' : a-96 ≠ 0 := (sub_neg.mpr ha).ne
  field_simp [hNe,hNe']
  <;> ring

end YauGap.Moving
