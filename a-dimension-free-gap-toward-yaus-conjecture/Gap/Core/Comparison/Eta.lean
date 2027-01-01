module
public import Gap.Core.Comparison.Second

/-! # Angle replacement with arbitrarily small relative loss -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {η : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem square_split (hη : 0 < η) (a b : ℝ) :
    (a+b)^2 ≤ (1+η⁻¹)*a^2 + (1+η)*b^2 := by
  apply (mul_le_mul_iff_right₀ hη).mp
  rw [mul_add,← mul_assoc, mul_add η _ η⁻¹,mul_inv_cancel₀ hη.ne']
  linarith only [sq_nonneg (a-η*b)]

theorem gap_split (hη : 0 < η) {a b c : E} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    lineGap a c ≤ (1+η⁻¹)*lineGap a b + (1+η)*lineGap b c := by
  have he := norm_sub_le_norm_sub_add_norm_sub (lineTensor a) (lineTensor b) (lineTensor c)
  have h1 := (pow_le_pow_left₀ (norm_nonneg _) he 2).trans (square_split hη _ _)
  rw [norm_lineTensor_sub_sq ha hc,norm_lineTensor_sub_sq ha hb,norm_lineTensor_sub_sq hb hc] at h1
  linarith only [h1]

theorem line_gap_transport (hη : 0 < η) (R : E ≃ₗᵢ[ℝ] E) {x a b : E}
    (hx : ‖x‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hxa : ⟪x,a⟫_ℝ = 0) (hyb : ⟪R x,b⟫_ℝ = 0) :
    lineGap (bivector x a) (bivector (R x) b) ≤ (1+η)*lineGap (R a) b +
      4*(1+η⁻¹)*(‖R x-x‖^2+‖R a-a‖^2) := by
  have hy := (R.norm_map x).trans hx
  have h1 := norm_bivector_of_unit_orthogonal hx ha hxa
  have h2 := norm_bivector_of_unit_orthogonal hy ((R.norm_map a).trans ha)
    ((R.inner_map_map x a).trans hxa)
  have h3 := norm_bivector_of_unit_orthogonal hy hb hyb
  have hh := gap_split hη h1 h2 h3
  rw [bivector_lineGap_at hy hyb] at hh
  have hm := norm_bivector_sub_le (x := x) (w := R a) ha hy
  have hs := (norm_lineTensor_sub_le h1 h2).trans (mul_le_mul_of_nonneg_left hm (by norm_num))
  have hv := pow_le_pow_left₀ (norm_nonneg _) hs 2
  rw [norm_lineTensor_sub_sq h1 h2,norm_sub_rev x (R x),norm_sub_rev a (R a)] at hv
  have he : lineGap (bivector x a) (bivector (R x) (R a)) ≤
      4*(‖R x-x‖^2+‖R a-a‖^2) := by
    linarith only [hv,sq_nonneg (‖R x-x‖-‖R a-a‖)]
  linarith only [hh,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+η⁻¹)]

end YauGap.Comparison
