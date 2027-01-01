module

public import Gap.Endpoint.ResponseGradientLaw
public import Gap.Endpoint.OverlapStressCost

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Geometry Mixed Moving Selection
open scoped ENNReal Topology ContDiff InnerProductSpace

variable {n : ℕ} {ρ a : Amb n → ℝ} {A : Amb n → End n}

/-- The selected response gradient law uses the actual tangential
derivative in its stress component. -/
theorem responseGradientLaw_eq_tangent (pair : SmoothPair ρ A) (s : ℝ) :
    responseGradientLaw ρ A s a =
      (weighted ρ).withDensity (fun x => ENNReal.ofReal ⟪A x (gradS a x),gradS a x⟫_ℝ) +
      ENNReal.ofReal s • (round n).withDensity (fun x => ENNReal.ofReal (‖gradS a x‖^2)) := by
  unfold responseGradientLaw
  congr 1
  apply withDensity_congr_ae
  filter_upwards [pair.2.2.1.2.2.2.1] with x hx
  congr 1
  have hAg : A x (proj x (gradient a x)) = A x (gradient a x) :=
    DFunLike.congr_fun (comp_proj_of_annihilates hx.1) _
  have hPg : proj x (A x (gradient a x)) = A x (gradient a x) :=
    DFunLike.congr_fun (proj_comp_of_admissible hx) _
  rw [gradS,hAg,← proj_inner_swap,hPg]

/-- The (P:21) error law on the original time product is the sum of the
intrinsic and scaled round errors with their actual derivative densities. -/
theorem lintegral_responseGradient_product {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [SFinite ν] (pair : SmoothPair ρ A) (ha : ContDiff ℝ ∞ a) (s : ℝ)
    (F : Amb n × T → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z,F z ∂(responseGradientLaw ρ A s a).prod ν) =
      (∫⁻ z,ENNReal.ofReal ⟪A z.1 (gradS a z.1),gradS a z.1⟫_ℝ*F z ∂(weighted ρ).prod ν)+
      ENNReal.ofReal s*(∫⁻ z,ENNReal.ofReal (‖gradS a z.1‖^2)*F z ∂(round n).prod ν) := by
  let τ := weighted ρ
  let μ := round n
  let E x := ENNReal.ofReal ⟪A x (gradS a x),gradS a x⟫_ℝ
  let V x := ENNReal.ofReal (‖gradS a x‖^2)
  have hE : Measurable E :=
    ((pair.2.1.continuous.clm_apply (contDiff_gradS ha).continuous).inner
      (contDiff_gradS ha).continuous).measurable.ennreal_ofReal
  have hV : Measurable V := ((contDiff_gradS ha).continuous.norm.pow 2).measurable.ennreal_ofReal
  let _ := pair.2.2.1.1
  rw [responseGradientLaw_eq_tangent pair s]
  change (∫⁻ z,F z ∂(τ.withDensity E+ENNReal.ofReal s • μ.withDensity V).prod ν)=_
  have hE' : Measurable (fun z : Amb n × T => E z.1) := hE.comp measurable_fst
  have hV' : Measurable (fun z : Amb n × T => V z.1) := hV.comp measurable_fst
  rw [Measure.add_prod,lintegral_add_measure,Measure.prod_smul_left,lintegral_smul_measure,smul_eq_mul,
    prod_withDensity_left hE,prod_withDensity_left hV,
    lintegral_withDensity_eq_lintegral_mul _ hE' hF,
    lintegral_withDensity_eq_lintegral_mul _ hV' hF]
  rfl

end YauGap.Endpoint
