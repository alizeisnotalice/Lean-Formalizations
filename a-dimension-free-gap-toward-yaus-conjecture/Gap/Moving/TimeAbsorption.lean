module

public import Gap.Moving.TimeIdentity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

namespace YauGap.Moving

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On the active logarithmic scale the residual and completed square
control both parts of the time energy with the same absolute constant. -/
theorem moving_time_square_absorption {v b h I : ℝ} {M N : H}
    (hv : 0 < v) (hb : 0 < b) (hbv : b ≤ 96*v) (hh : 0 ≤ h)
    (hI : ‖N‖^2/b ≤ I) :
    (1/1600 : ℝ)*h*(I+‖M‖^2/v) ≤
      h*(I-‖N‖^2/b)+h/b*‖N-(b/v) • M‖^2+(1/8)*h*‖M‖^2/v := by
  let E := ‖N-(b/v) • M‖^2/b
  let P := ‖N‖^2/b
  let R := ‖M‖^2/v
  have hE : 0 ≤ E := div_nonneg (sq_nonneg _) hb.le
  have hR : 0 ≤ R := div_nonneg (sq_nonneg _) hv.le
  have hD : 0 ≤ I-P := sub_nonneg.mpr hI
  have hs : ‖N‖^2 ≤ 2*‖N-(b/v) • M‖^2+2*‖(b/v) • M‖^2 := by
    let Y := N-(b/v) • M
    let Z := (b/v) • M
    have hT := norm_add_le Y Z
    have he : Y+Z=N := sub_add_cancel _ _
    rw [he] at hT
    have hp := pow_le_pow_left₀ (norm_nonneg N) hT 2
    exact hp.trans (by nlinarith only [sq_nonneg (‖Y‖-‖Z‖)])
  have hpR : 0 ≤ b/v := div_nonneg hb.le hv.le
  have hP : P ≤ 2*E+192*R := by
    rw [norm_smul,Real.norm_of_nonneg hpR,mul_pow] at hs
    have hBR : (b/v) ≤ 96 := (div_le_iff₀ hv).mpr (by linarith only [hbv])
    have hx : (2*((b/v)^2*‖M‖^2))/b = 2*(b/v)*R := by
      dsimp only [R]
      field_simp [hv.ne',hb.ne']
      <;> ring
    have hh := div_le_div_of_nonneg_right hs hb.le
    rw [add_div, mul_div_assoc,hx] at hh
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBR (by norm_num : (0:ℝ) ≤ 2)) hR
    linarith only [hh,he]
  have hsum : (1/1600 : ℝ)*(I+R) ≤ (I-P)+E+(1/8)*R := by
    linarith only [hP,hD,hE,hR]
  calc
    _ = h*((1/1600 : ℝ)*(I+R)) := by dsimp only [R]; ring
    _ ≤ h*((I-P)+E+(1/8)*R) := mul_le_mul_of_nonneg_left hsum hh
    _ = _ := by dsimp only [P,E,R]; ring

/-- Drop the favorable integrated endpoint term from the exact time
identity, with the original growth parameter (1/4). -/
theorem moving_time_absorption_integrated
    {v V h : ℝ → ℝ} {M : ℝ → H} {I Dv Dh : ℝ → ℝ} {DM : ℝ → H}
    {a b s : ℝ} (hab : a ≤ b) (hs : s ≠ 0)
    (hData : ∀ r ∈ Icc a b,
      0 < v r ∧ 0 < Dv r-(1/8)*v r ∧ Dv r-(1/8)*v r ≤ 96*v r ∧ 0 ≤ h (V r/s) ∧
      ‖DM r‖^2/(Dv r-(1/8)*v r) ≤ I r ∧
      HasDerivAt v (Dv r) r ∧ HasDerivAt V (v r) r ∧ HasDerivAt h (Dh r) (V r/s) ∧
      HasDerivAt M (DM r) r)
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
    rcases hData r hr with ⟨hv,hB,hBL,hh,hI,hv',hV',hh',hM'⟩
    exact ((((hh'.comp r (hV'.div_const s)).mul hM'.norm_sq).div hv' hv.ne').differentiableAt)
  have hInt := intervalIntegral.integral_deriv_eq_sub (fun r hr => hF r (uIcc_of_le hab ▸ hr)) hDer
  have hBound (r : ℝ) (hr : r ∈ Icc a b) : (1/1600 : ℝ)*E r+deriv F r ≤ Z r := by
    rcases hData r hr with ⟨hv,hB,hBL,hh,hI,hv',hV',hh',hM'⟩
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
