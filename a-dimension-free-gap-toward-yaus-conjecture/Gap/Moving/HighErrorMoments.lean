module

public import Gap.Moving.HeatErrorMoments

@[expose] public noncomputable section

open MeasureTheory Set

namespace YauGap.Moving

/-- Scalar majorant for the high-support heat-time error. The short
time part includes the extra quadratic decay from (W:21). -/
def highErrorEnvelope (t a l : ℝ) : ℝ :=
  timeKernel t l*l^a/l*(if l ≤ t then (t/l)^(3/4 : ℝ)*(l/t)^2 else 1)

/-- Exact integrability and scale of the two high-source moment terms. -/
theorem highErrorEnvelope_moments {t a : ℝ} (ht : 0 < t) (ha₁ : -(5/4 : ℝ) < a)
    (ha₂ : a < 96) :
    IntegrableOn (highErrorEnvelope t a) (Ioo 0 t) ∧
      (∫ l in Ioo 0 t, highErrorEnvelope t a l) = t^a/(a+5/4) ∧
      IntegrableOn (highErrorEnvelope t a) (Ioi t) ∧
      (∫ l in Ioi t, highErrorEnvelope t a l) = t^a/(96-a) := by
  have hshort := timeKernel_short_moment (a := a+2) (p := 3/4) ht (by linarith only [ha₁])
  have hlong := timeKernel_long_moment ht (le_refl t) ha₂
  have hE (l : ℝ) (hl : l ∈ Ioo 0 t) :
      highErrorEnvelope t a l = (t^2)⁻¹*(timeKernel t l*(t/l)^(3/4:ℝ)*l^(a+2)/l) := by
    have h₂ (x : ℝ) : x^(2 : ℝ) = x^(2:ℕ) := by
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast x 2
    rw [highErrorEnvelope,ite_eq_left hl.2.le,Real.rpow_add hl.1,h₂,div_pow]
    ring
  have hL (l : ℝ) (hl : l ∈ Ioi t) :
      highErrorEnvelope t a l = timeKernel t l*l^a/l := by
    rw [highErrorEnvelope,ite_eq_right hl.not_ge,mul_one]
  have hs : IntegrableOn (fun l => (t^2)⁻¹*(timeKernel t l*(t/l)^(3/4:ℝ)*l^(a+2)/l)) (Ioo 0 t) :=
    hshort.1.const_mul _
  refine ⟨hs.congr_fun (fun l hl => (hE l hl).symm) measurableSet_Ioo,
    ?_, hlong.1.congr_fun (fun l hl => (hL l hl).symm) measurableSet_Ioi, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ioo hE,integral_const_mul,hshort.2,Real.rpow_add ht,
      show t^(2:ℝ)=t^(2:ℕ) by simpa only [Nat.cast_ofNat] using Real.rpow_natCast t 2,
      show a+2-3/4=a+5/4 by ring]
    have h : t^2 ≠ 0 := pow_ne_zero _ ht.ne'
    field_simp [h]
  · rw [setIntegral_congr_fun measurableSet_Ioi hL,hlong.2]
    rw [div_eq_div_iff (sub_pos.mpr ha₂).ne' (sub_pos.mpr ha₂).ne']
    rw [show t^(96:ℕ)=t^(96:ℝ) by simpa only [Nat.cast_ofNat] using (Real.rpow_natCast t 96).symm,
      ← Real.rpow_add ht,show (96:ℝ)+(a-96)=a by ring]

end YauGap.Moving
