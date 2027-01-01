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
theorem finite_time_L2_integral_ae {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    (τ : Measure Ω) [IsFiniteMeasure τ] (ν : Measure U) [IsFiniteMeasure ν]
    (w : U × Ω → ℝ) (hw : Measurable w) {B : ℝ} (hB : ∀ y, ‖w y‖ ≤ B)
    (W : U → Lp ℝ 2 τ) (hW : Integrable W ν)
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
    let u := fun y : U × Ω => z y.2*w y
    have hm : Measurable u := ((Lp.stronglyMeasurable z).measurable.comp measurable_snd).mul hw
    have hd : Integrable (fun y : U × Ω => B*‖z y.2‖) (ν.prod τ) :=
      (integrable_const (μ := ν) B).mul_prod hz.norm
    have hu : Integrable u (ν.prod τ) := hd.mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [norm_mul,mul_comm B]
        exact mul_le_mul_of_nonneg_left (hB y) (norm_nonneg _))
    have hLift : ⟪z,hg.toLp g⟫_ℝ = ∫ x, z x * g x ∂τ := by
      change (∫ x, ⟪z x,hg.toLp g x⟫_ℝ ∂τ)=_
      exact integral_congr_ae ((hg.coeFn_toLp).mono fun x hx => by dsimp only; rw [hx,real_inner_comm]; rfl)
    rw [← integral_inner hW,hLift]
    calc
      (∫ t, ⟪z,W t⟫_ℝ ∂ν) = ∫ t, ∫ x, u (t,x) ∂τ ∂ν := by
        apply integral_congr_ae
        filter_upwards [hRep] with t ht
        change (∫ x, ⟪z x,W t x⟫_ℝ ∂τ)=_
        exact integral_congr_ae (ht.mono fun x hx => by dsimp only; rw [hx,real_inner_comm]; rfl)
      _ = ∫ y, u y ∂ν.prod τ := (integral_prod u hu).symm
      _ = ∫ x, z x*g x ∂τ := by
        rw [integral_prod_symm u hu]
        exact integral_congr_ae (Eventually.of_forall fun x => by change (∫ t, z x*w (t,x) ∂ν)=z x*g x; rw [integral_const_mul])
  rw [hId]
  exact hg.coeFn_toLp

/-- A positive L² resolvent preserving constants transfers the pointwise
sum bound on a finite time restriction. The pointwise representatives
are the measurable fields that define the two log-time integrals. -/
theorem finite_time_marker_resolvent_overlap {Ω U ι : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    (τ : Measure Ω) [IsFiniteMeasure τ] (ν : Measure U) [IsFiniteMeasure ν]
    (indices : Finset ι) (P : Lp ℝ 2 τ →L[ℝ] Lp ℝ 2 τ)
    (hP : Monotone P) {C : ℝ} (hPC : P (Lp.const 2 τ C) = Lp.const 2 τ C)
    (w F : ι → U × Ω → ℝ) (W : ι → U → Lp ℝ 2 τ)
    (hw : ∀ i ∈ indices, Measurable (w i)) (hF : ∀ i ∈ indices, Measurable (F i))
    (hwB : ∀ i ∈ indices, ∀ y, ‖w i y‖ ≤ 1) (hFB : ∀ i ∈ indices, ∀ y, ‖F i y‖ ≤ 1)
    (hW : ∀ i ∈ indices, Integrable (W i) ν)
    (hwRep : ∀ i ∈ indices, ∀ᵐ t ∂ν, ⇑(W i t) =ᵐ[τ] fun x => w i (t,x))
    (hFRep : ∀ i ∈ indices, ∀ᵐ t ∂ν, ⇑(P (W i t)) =ᵐ[τ] fun x => F i (t,x))
    (hOverlap : ∀ᵐ x ∂τ, (∑ i ∈ indices, ∫ t, w i (t,x) ∂ν) ≤ C) :
    ∀ᵐ x ∂τ, (∑ i ∈ indices, ∫ t, F i (t,x) ∂ν) ≤ C := by
  let WI := ∑ i ∈ indices, ∫ t, W i t ∂ν
  let FI := ∑ i ∈ indices, ∫ t, P (W i t) ∂ν
  have hWId : ⇑WI =ᵐ[τ] fun x => ∑ i ∈ indices, ∫ t, w i (t,x) ∂ν := by
    refine (Lp.coeFn_finsetSum indices _).trans ?_
    have hIts := indices.eventually_all.mpr (fun i hi =>
      finite_time_L2_integral_ae τ ν (w i) (hw i hi) (hwB i hi) (W i) (hW i hi) (hwRep i hi))
    filter_upwards [hIts] with x hx
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl hx
  have hFId : ⇑FI =ᵐ[τ] fun x => ∑ i ∈ indices, ∫ t, F i (t,x) ∂ν := by
    refine (Lp.coeFn_finsetSum indices _).trans ?_
    have hIts := indices.eventually_all.mpr (fun i hi =>
      finite_time_L2_integral_ae τ ν (F i) (hF i hi) (hFB i hi) (fun t => P (W i t))
        (P.integrable_comp (hW i hi)) (hFRep i hi))
    filter_upwards [hIts] with x hx
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl hx
  have hInt : P WI = FI := by
    unfold WI FI
    rw [map_sum]
    exact Finset.sum_congr rfl fun i hi => (P.integral_comp_comm (hW i hi)).symm
  have hUpper : WI ≤ Lp.const 2 τ C := (Lp.coeFn_le _ _).mp (by
    filter_upwards [hWId,hOverlap,Lp.coeFn_const 2 τ C] with x hx hxc hc
    change WI x ≤ Lp.const 2 τ C x
    rw [hx,hc]
    exact hxc)
  have hUpper_F := hP hUpper
  rw [hInt,hPC] at hUpper_F
  filter_upwards [(Lp.coeFn_le _ _).mpr hUpper_F,hFId,Lp.coeFn_const 2 τ C]
    with x hx hf hc
  change FI x ≤ Lp.const 2 τ C x at hx
  simpa only [hf,hc,Function.const_apply] using hx

end YauGap.Endpoint
