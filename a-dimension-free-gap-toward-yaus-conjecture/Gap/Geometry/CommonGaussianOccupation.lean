module

public import Gap.Endpoint.DisplacedBandOccupation

/-! # Log-time occupation for the long common-band Gaussian -/

@[expose] public noncomputable section

open Filter MeasureTheory Set YauGap.Endpoint YauGap.Moving YauGap.Comparison
open scoped ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonGaussianOccupationConstant (c C : ℝ) :=
  Real.exp 2 * (20*(1+Real.log (C/c)+(52:ℝ)*Real.log 2)) * 240001 * 2000000001^2

theorem commonGaussianOccupationConstant_nonneg {c C : ℝ} (hc : 0 < c) (hcc : c ≤ C) :
    0 ≤ commonGaussianOccupationConstant c C := by
  have := Real.log_nonneg ((one_le_div hc).mpr hcc)
  have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  unfold commonGaussianOccupationConstant
  positivity

theorem common_gaussian_occupation (S : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {c C T z : ℝ} (hc : 0 < c) (hcc : c ≤ C)
    (hT : 0 < T) (hTU : 2*T ≤ S.U) (hz : 1 ≤ z)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (∫⁻ t, ENNReal.ofReal (Real.exp (-(max 0 (distBand c C s S.scale t x-240000*z))^2/(1000000000*z)))
      ∂logTime T) ≤ ENNReal.ofReal (commonGaussianOccupationConstant c C*z^3) := by
  let r := (1000000000*z)⁻¹
  let a := 240000*z
  let L := 20*(1+Real.log (C/c)+(52:ℝ)*Real.log 2)
  have hz₀ := zero_lt_one.trans_le hz
  have hr : 0 < r := by unfold r; positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have hV := common_occupation S hs hc hcc hT hTU hr ha hx
  rw [logTime_formula hT]
  have hEq (w : ℝ) :
    -(max 0 (distBand c C s S.scale (Real.exp w) x-240000*z))^2/(1000000000*z) =
      -(r*max 0 (distBand c C s S.scale (Real.exp w) x-a)^2) := by
    unfold a r
    ring
  simp_rw [hEq]
  refine hV.trans (ENNReal.ofReal_le_ofReal ?_)
  have hL : 0 ≤ L := by
    have := Real.log_nonneg ((one_le_div hc).mpr hcc)
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    unfold L
    positivity
  have hr₁ : r ≤ 1 := (inv_le_one_of_one_le₀ (show 1 ≤ 1000000000*z by linarith only [hz]))
  have he : Real.exp (2*r) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith only [hr₁])
  have hA : 1+a ≤ 240001*z := by unfold a; linarith only [hz]
  have hR : 1+2/r ≤ 2000000001*z := by
    have heq : 2/r = 2000000000*z := by unfold r; simp [div_eq_mul_inv] <;> ring
    rw [heq]
    linarith only [hz]
  have hDen : 0 < 1-Real.exp (-r/2) := by
    apply sub_pos.mpr (Real.exp_lt_one_iff.mpr ?_)
    linarith only [hr]
  have hRec : (1-Real.exp (-r/2))⁻¹ ≤ 1+2/r := by
    have hP := Real.add_one_le_exp (r/2)
    have hP' : Real.exp (-r/2) ≤ (1+r/2)⁻¹ := by
      rw [show -r/2 = -(r/2) by ring,Real.exp_neg]
      apply (inv_le_inv₀ (Real.exp_pos _) (show 0 < 1+r/2 by positivity)).mpr
      linarith only [hP]
    rw [← one_div]
    apply (div_le_iff₀ hDen).mpr
    have hP'' := mul_le_mul_of_nonneg_left hP' (show 0 ≤ 1+2/r by positivity)
    have hE : (1+2/r)*(1-(1+r/2)⁻¹) = 1 := by
      field_simp [hr.ne',show 1+r/2 ≠ 0 by positivity] <;> ring
    nlinarith only [hP'',hE]
  change Real.exp (2*r)*L*(1+a)*(1+2/r)/(1-Real.exp (-r/2)) ≤ _
  rw [div_eq_mul_inv]
  have hProd₀ := mul_le_mul he (le_rfl : L ≤ L) hL (Real.exp_pos _).le
  have hProd₁ := mul_le_mul hProd₀ hA (by positivity) (by positivity)
  have hProd₂ := mul_le_mul hProd₁ hR (by positivity) (by positivity)
  have hProd₃ := mul_le_mul hProd₂ (hRec.trans hR) (inv_nonneg.mpr hDen.le) (by positivity)
  exact hProd₃.trans_eq (by unfold commonGaussianOccupationConstant L; ring)

end YauGap.Geometry
