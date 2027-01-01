module

public import Gap.Moving.TimeAbsorption
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

namespace YauGap.Moving

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The moving-time absorption only spends growth and score
bounds where the smooth nonnegative weight is positive. -/
theorem moving_time_absorption_on_positive_support
    {v V h : ℝ → ℝ} {M : ℝ → H} {I Dv Dh : ℝ → ℝ} {DM : ℝ → H}
    {a b s : ℝ} (hab : a ≤ b) (hs : s ≠ 0)
    (hh₀ : ∀ z, 0 ≤ h z)
    (hData : ∀ r ∈ Icc a b, 0 < v r ∧ HasDerivAt v (Dv r) r ∧
      HasDerivAt V (v r) r ∧ HasDerivAt h (Dh r) (V r/s) ∧ HasDerivAt M (DM r) r)
    (hActive : ∀ r ∈ Icc a b, 0 < h (V r/s) →
      0 < Dv r-(1/8)*v r ∧ Dv r-(1/8)*v r ≤ 96*v r ∧ ‖DM r‖^2/(Dv r-(1/8)*v r) ≤ I r)
    (hBoundary : h (V a/s)*‖M a‖^2/v a ≤ h (V b/s)*‖M b‖^2/v b)
    (hBase : IntervalIntegrable (fun r => h (V r/s)*I r+(Dh r/s)*‖M r‖^2) volume a b)
    (hEnergy : IntervalIntegrable (fun r => h (V r/s)*(I r+‖M r‖^2/v r)) volume a b)
    (hDer : IntervalIntegrable (fun r => deriv (fun l => h (V l/s)*‖M l‖^2/v l) r) volume a b) :
    (1/1600 : ℝ)*(∫ r in a..b, h (V r/s)*(I r+‖M r‖^2/v r)) ≤
      ∫ r in a..b, h (V r/s)*I r+(Dh r/s)*‖M r‖^2 := by
  let F := fun r => h (V r/s)*‖M r‖^2/v r
  let E := fun r => h (V r/s)*(I r+‖M r‖^2/v r)
  let Z := fun r => h (V r/s)*I r+(Dh r/s)*‖M r‖^2
  have hF (r : ℝ) (hr : r ∈ Icc a b) : DifferentiableAt ℝ F r := by
    rcases hData r hr with ⟨hv,hv',hV',hh',hM'⟩
    exact ((((hh'.comp r (hV'.div_const s)).mul hM'.norm_sq).div hv' hv.ne').differentiableAt)
  have hInt := intervalIntegral.integral_deriv_eq_sub (fun r hr => hF r (uIcc_of_le hab ▸ hr)) hDer
  have hBound (r : ℝ) (hr : r ∈ Icc a b) : (1/1600 : ℝ)*E r+deriv F r ≤ Z r := by
    rcases hData r hr with ⟨hv,hv',hV',hh',hM'⟩
    have hh := hh₀ (V r/s)
    rcases eq_or_lt_of_le hh with hZero|hPos
    · have hMin : IsLocalMin h (V r/s) := by
        change ∀ᶠ y in 𝓝 (V r/s), h (V r/s) ≤ h y
        exact Eventually.of_forall fun y => hZero.symm.trans_le (hh₀ y)
      have hDh : Dh r = 0 := hMin.hasDerivAt_eq_zero hh'
      have hF' := (((hh'.comp r (hV'.div_const s)).mul hM'.norm_sq).div hv' hv.ne')
      have hZeroDer : deriv F r = 0 := by
        change HasDerivAt F _ r at hF'
        rw [hF'.deriv]
        simp [hDh,← hZero,Function.comp_apply]
      change (1/1600:ℝ)*E r+deriv F r ≤ Z r
      rw [hZeroDer]
      simp only [E,Z,← hZero,hDh,zero_mul,zero_div,add_zero,mul_zero,le_refl]
    · rcases hActive r hr hPos with ⟨hB,hBL,hI⟩
      have he := moving_time_identity hs hv.ne'
        (show Dv r-(1/4 : ℝ)/2*v r ≠ 0 by convert hB.ne' using 1; ring)
        hv' hV' hh' hM' (I := I r)
      have hS := moving_time_square_absorption (M := M r) hv hB hBL hh hI
      change Z r = _ at he
      rw [show (1/4:ℝ)/2 = 1/8 by norm_num] at he
      rw [mul_assoc (1/1600 : ℝ)] at hS
      change (1/1600 : ℝ)*E r ≤ _ at hS
      change (1/1600 : ℝ)*E r+deriv (fun l => h (V l/s)*‖M l‖^2/v l) r ≤ Z r
      linarith only [hS,he]
  have hI₂ : IntervalIntegrable (fun r => (1/1600 : ℝ)*E r+deriv F r) volume a b :=
    (hEnergy.const_mul _).add hDer
  have hMono := intervalIntegral.integral_mono_on hab hI₂ hBase hBound
  rw [intervalIntegral.integral_add (hEnergy.const_mul _) hDer,intervalIntegral.integral_const_mul,hInt] at hMono
  exact (le_add_of_nonneg_right (sub_nonneg.mpr hBoundary)).trans hMono

end YauGap.Moving
