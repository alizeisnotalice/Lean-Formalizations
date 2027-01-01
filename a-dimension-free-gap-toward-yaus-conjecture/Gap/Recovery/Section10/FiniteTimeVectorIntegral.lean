module

public import Gap.Endpoint.ActualObstacleComparison
public import Gap.Selection.WeightedResolvent
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter InnerProductSpace Moving
open scoped ENNReal InnerProductSpace

/-- On a finite time interval the Bochner integral of a bounded family in
physical L² is represented by its pointwise integral. -/
theorem finite_time_vector_L2_integral_ae {Ω U H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [MeasurableSpace Ω] [MeasurableSpace U]
    (τ : Measure Ω) [IsFiniteMeasure τ] (ν : Measure U) [IsFiniteMeasure ν]
    (w : U × Ω → H) (hw : Measurable w) {B : ℝ} (hB : ∀ y, ‖w y‖ ≤ B)
    (W : U → Lp H 2 τ) (hW : Integrable W ν)
    (hRep : ∀ᵐ t ∂ν, ⇑(W t) =ᵐ[τ] fun x => w (t,x)) :
    ⇑(∫ t, W t ∂ν) =ᵐ[τ] fun x => ∫ t, w (t,x) ∂ν := by
  let g := fun x => ∫ t, w (t,x) ∂ν
  have hg : MemLp g 2 τ := MemLp.of_bound
    hw.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable (B*ν.real Set.univ) (by
      filter_upwards [] with x
      exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun t => hB (t,x)))
  have hId : (∫ t, W t ∂ν) = hg.toLp g := by
    apply ext_inner_left ℝ
    intro z
    have hz : Integrable (⇑z) τ := memLp_one_iff_integrable.mp ((Lp.memLp z).mono_exponent (by norm_num))
    let u := fun y : U × Ω => ⟪z y.2,w y⟫_ℝ
    have hmZ:Measurable (fun y:U×Ω=>z y.2):=(Lp.stronglyMeasurable z).measurable.comp measurable_snd
    have hm : Measurable u := (show Continuous (fun q:H×H=>⟪q.1,q.2⟫_ℝ) from continuous_fst.inner continuous_snd).measurable.comp (hmZ.prodMk hw)
    have hd : Integrable (fun y : U × Ω => B*‖z y.2‖) (ν.prod τ) :=
      (integrable_const (μ := ν) B).mul_prod hz.norm
    have hu : Integrable u (ν.prod τ) := hd.mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (by rw [mul_comm B];exact mul_le_mul_of_nonneg_left (hB y) (norm_nonneg _)))
    have hLift : ⟪z,hg.toLp g⟫_ℝ = ∫ x, ⟪z x,g x⟫_ℝ ∂τ := by
      change (∫ x, ⟪z x,hg.toLp g x⟫_ℝ ∂τ)=_
      exact integral_congr_ae ((hg.coeFn_toLp).mono fun x hx => by dsimp only; rw [hx])
    rw [← integral_inner hW,hLift]
    calc
      (∫ t, ⟪z,W t⟫_ℝ ∂ν) = ∫ t, ∫ x, u (t,x) ∂τ ∂ν := by
        apply integral_congr_ae
        filter_upwards [hRep] with t ht
        change (∫ x, ⟪z x,W t x⟫_ℝ ∂τ)=_
        exact integral_congr_ae (ht.mono fun x hx => by dsimp only; rw [hx])
      _ = ∫ y, u y ∂ν.prod τ := (integral_prod u hu).symm
      _ = ∫ x, ⟪z x,g x⟫_ℝ ∂τ := by
        rw [integral_prod_symm u hu]
        apply integral_congr_ae
        apply ae_of_all
        intro x
        have hI:Integrable (fun t=>w (t,x)) ν:=Integrable.of_bound (hw.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B (ae_of_all _ fun t=>hB (t,x))
        exact ((innerSL ℝ (z x)).integral_comp_comm hI)
  rw [hId]
  exact hg.coeFn_toLp

end YauGap.Endpoint
