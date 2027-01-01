module

public import Gap.Endpoint.DyadicMixedForms

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Mixed Geometry Moving Selection
open scoped ENNReal Topology InnerProductSpace

variable {X T V : Type*} [MeasurableSpace X] [MeasurableSpace T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V]

/-- Product-space square energy is recovered directly from the physical
slice classes. This does not assume that the choice of representatives
is measurable as a map into L². -/
theorem product_lintegral_square_of_slices (μ : Measure X) (ν : Measure T)
    [SFinite μ] [SFinite ν]
    (F : X × T → V) (hF : Measurable F) (q : T → Lp V 2 μ)
    (hQ : ∀ᵐ t ∂ν, ⇑(q t) =ᵐ[μ] fun x => F (x,t)) :
    (∫⁻ z,ENNReal.ofReal (‖F z‖^2) ∂μ.prod ν) = ∫⁻ t,ENNReal.ofReal (‖q t‖^2) ∂ν := by
  have hFm : Measurable (fun z => ENNReal.ofReal (‖F z‖^2)) := (hF.norm.pow_const 2).ennreal_ofReal
  rw [lintegral_prod_symm _ hFm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hQ] with t ht
  have hI : Integrable (fun x => ‖F (x,t)‖^2) μ :=
    ((Lp.memLp (q t)).integrable_norm_pow (p := 2) (by norm_num)).congr
      (ht.mono fun x hx => congrArg (fun v : V => ‖v‖^2) hx)
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => sq_nonneg _),
    lp_norm_sq_eq_of_ae _ _ ht]

/-- A finite squared cost of the physical time slices gives actual
product-space L² membership and the corresponding real budget. -/
theorem product_memLp_of_slice_costs (μ : Measure X) (ν : Measure T)
    [SFinite μ] [SFinite ν]
    (F : X × T → V) (hF : Measurable F) (q : T → Lp V 2 μ)
    (hQ : ∀ᵐ t ∂ν, ⇑(q t) =ᵐ[μ] fun x => F (x,t))
    {B : ℝ} (hB : 0 ≤ B) (hCost : (∫⁻ t,ENNReal.ofReal (‖q t‖^2) ∂ν) ≤ ENNReal.ofReal B) :
    MemLp F 2 (μ.prod ν) ∧ (∫ z,‖F z‖^2 ∂μ.prod ν) ≤ B := by
  have hE := (product_lintegral_square_of_slices μ ν F hF q hQ).trans_le hCost
  have hPos := Eventually.of_forall (f := ae (μ.prod ν)) (fun z : X × T => sq_nonneg ‖F z‖)
  have hI : Integrable (fun z => ‖F z‖^2) (μ.prod ν) :=
    ⟨hF.aestronglyMeasurable.norm.pow 2,(hasFiniteIntegral_iff_ofReal hPos).mpr
      (hE.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr hI,?_⟩
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp ((ofReal_integral_eq_lintegral_ofReal hI hPos).trans_le hE)

end YauGap.Endpoint
