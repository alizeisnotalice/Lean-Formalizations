module

public import Gap.Endpoint.ConditionalProjection
public import Gap.Angular.ProjectedScore

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory InnerProductSpace
open scoped InnerProductSpace

variable {Ω H U : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Conditional Cauchy–Schwarz for the error in replacing a sampled
projector by its normalized mean. The square of the tensor test's
operator norm is multiplied by the actual unnormalized variance. -/
theorem conditional_projection_replace_sq (ν : Measure Ω) [IsFiniteMeasure ν]
    (J : Ω → H) (hJ : AEStronglyMeasurable J ν) (hUnit : ∀ᵐ z ∂ν, ‖J z‖ = 1)
    (hMass : 0 < ν.real Set.univ) (V : Ω → U) (hV : MemLp V 2 ν) (Y : U →L[ℝ] H) :
    let p := ν.real Set.univ
    let N := ∫ z, J z ∂ν
    let m := p⁻¹ • N
    |∫ z, ⟪Y (V z),J z-m⟫_ℝ ∂ν|^2 ≤
      ‖Y‖^2 * (∫ z, ‖V z‖^2 ∂ν) * (p - ‖N‖^2/p) := by
  let p := ν.real Set.univ
  let N := ∫ z, J z ∂ν
  let m := p⁻¹ • N
  let D : Ω → H := fun z => J z - m
  have hLpD : MemLp D 2 ν := by
    apply MemLp.of_bound (hJ.sub aestronglyMeasurable_const) (1+‖m‖)
    filter_upwards [hUnit] with z h
    exact (norm_sub_le _ _).trans_eq (by rw [h])
  have hJint : Integrable J ν := Integrable.of_bound hJ 1 (hUnit.mono fun _ h => h.le)
  have hVar := unnormalized_unit_variance ν J hJint hUnit hMass
  have hProd : Integrable (fun z => ‖V z‖*‖D z‖) ν :=
    memLp_one_iff_integrable.mp (hV.norm.mul hLpD.norm)
  have hFirst : |∫ z, ⟪Y (V z),D z⟫_ℝ ∂ν| ≤ ‖Y‖*(∫ z, ‖V z‖*‖D z‖ ∂ν) := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => abs_nonneg _)) (hProd.const_mul _)
    exact Eventually.of_forall fun z => by
      change |⟪Y (V z),D z⟫_ℝ| ≤ ‖Y‖*(‖V z‖*‖D z‖)
      exact ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (Y.le_opNorm (V z)) (norm_nonneg _))).trans_eq (by ring)
  have hCS := integral_abs_mul_le_sqrt_mul_sqrt hV.norm hLpD.norm
  simp only [abs_of_nonneg (norm_nonneg _)] at hCS
  have hSecond := hFirst.trans (mul_le_mul_of_nonneg_left hCS (norm_nonneg Y))
  have hSq := pow_le_pow_left₀ (abs_nonneg _) hSecond 2
  rw [mul_pow,mul_pow,
    Real.sq_sqrt (integral_nonneg (fun z => sq_nonneg ‖V z‖)),
    Real.sq_sqrt (integral_nonneg (fun z => sq_nonneg ‖D z‖))] at hSq
  change (∫ z, ‖D z‖^2 ∂ν) = p-‖N‖^2/p at hVar
  rw [hVar] at hSq
  exact hSq.trans_eq (by ring)

/-- Integrating over retained centers converts the variance threshold
(R ≤ ηs/t) to the squared replacement error with the same test mass. -/
theorem good_center_replacement_bound {X : Type*} [MeasurableSpace X] (ω : Measure X)
    {q v E R : X → ℝ} {η s t : ℝ} (hη : 0 ≤ η) (hs : 0 ≤ s) (ht : 0 < t)
    (hq : AEStronglyMeasurable q ω) (hv : MemLp v 2 ω)
    (hE : Integrable E ω) (hE₀ : ∀ᵐ x ∂ω, 0 ≤ E x)
    (hR : ∀ᵐ x ∂ω, R x ≤ η*s/t)
    (hPoint : ∀ᵐ x ∂ω, q x^2 ≤ v x^2*E x*R x) :
    (∫ x, |q x| ∂ω)^2 ≤
      (η*s/t)*(∫ x, v x^2 ∂ω)*(∫ x, E x ∂ω) := by
  let K := η*s/t
  have hK : 0 ≤ K := by unfold K; positivity
  have hS : MemLp (fun x => Real.sqrt (E x)) 2 ω := by
    refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      hE.aestronglyMeasurable)).2 ?_
    exact hE.congr (hE₀.mono fun _ h => (Real.sq_sqrt h).symm)
  have hProd : Integrable (fun x => |v x| * Real.sqrt (E x)) ω := by
    have h' : MemLp (fun x => |v x|) 2 ω := by
      simpa only [Real.norm_eq_abs] using hv.norm
    exact memLp_one_iff_integrable.mp (h'.mul hS)
  have hAbs : ∀ᵐ x ∂ω, |q x| ≤ Real.sqrt K*(|v x| * Real.sqrt (E x)) := by
    filter_upwards [hE₀,hR,hPoint] with x he hr hp
    have hR' : R x ≤ K := hr
    have h' := hp.trans (mul_le_mul_of_nonneg_left hR' (mul_nonneg (sq_nonneg _) he))
    have hV : 0 ≤ Real.sqrt K*(|v x| * Real.sqrt (E x)) := by positivity
    apply (sq_le_sq₀ (abs_nonneg _) hV).1
    rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt hK,sq_abs,Real.sq_sqrt he]
    exact h'.trans_eq (by ring)
  have hI : Integrable (fun x => |q x|) ω :=
    ((hProd.const_mul (Real.sqrt K)).mono' (by simpa only [Real.norm_eq_abs] using hq.norm)
      (by simpa only [Real.norm_eq_abs,abs_abs] using hAbs))
  have hUpper := integral_mono_ae hI (hProd.const_mul (Real.sqrt K)) hAbs
  rw [integral_const_mul] at hUpper
  have hCS := integral_abs_mul_le_sqrt_mul_sqrt hv hS
  simp only [abs_of_nonneg (Real.sqrt_nonneg _)] at hCS
  have hBound := hUpper.trans (mul_le_mul_of_nonneg_left hCS (Real.sqrt_nonneg K))
  have hPow := pow_le_pow_left₀ (integral_nonneg (fun _ => abs_nonneg _)) hBound 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hK,
    Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg (v x))),
    Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg (Real.sqrt (E x))))] at hPow
  have hIntegral :
      (∫ x, (Real.sqrt (E x))^2 ∂ω) = ∫ x, E x ∂ω :=
    integral_congr_ae (hE₀.mono fun _ he => Real.sq_sqrt he)
  rw [hIntegral] at hPow
  exact hPow.trans_eq (by change K*((∫ x, v x^2 ∂ω)*(∫ x, E x ∂ω)) = _; ring)

end YauGap.Endpoint
