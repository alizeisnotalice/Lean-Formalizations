module

public import Gap.Endpoint.LogMarkerOverlap
public import Gap.Endpoint.ProjectionDualSum

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery
open scoped ENNReal

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- A nonnegative fixed spatial density depending on the marker label
can be paired with that label's time-dependent multiplier. A uniform
pointwise integrated overlap bounds the bracket with the original weights. -/
theorem marker_fixed_density_log_bracket (τ : Measure Ω) [SFinite τ] (I : Finset ι)
    {T : ℝ} (m : ι → ℝ≥0∞) {C : ℝ≥0∞}
    (F : ι → ℝ × Ω → ℝ≥0∞) (D : ι → Ω → ℝ≥0∞)
    (hF : ∀ i ∈ I, Measurable (F i)) (hD : ∀ i ∈ I, Measurable (D i))
    (hOverlap : ∀ᵐ x ∂τ, (∑ i ∈ I,∫⁻ t,F i (t,x) ∂logTime T) ≤ C) :
    (∑ i ∈ I,m i*∫⁻ t,∫⁻ x,F i (t,x)*D i x ∂τ ∂logTime T) ≤
      C*(∑ i ∈ I,m i*(∫⁻ x,D i x ∂τ)) := by
  let ν := logTime T
  have h (i : ι) (hi : i ∈ I) :
      (∫⁻ t,∫⁻ x,F i (t,x)*D i x ∂τ ∂ν) ≤ C*(∫⁻ x,D i x ∂τ) := by
    rw [lintegral_lintegral_swap ((hF i hi).mul ((hD i hi).comp measurable_snd)).aemeasurable]
    have hEval (x : Ω) : (∫⁻ t,F i (t,x)*D i x ∂ν)=D i x*(∫⁻ t,F i (t,x) ∂ν) := by
      exact (lintegral_congr fun t => mul_comm (F i (t,x)) (D i x)).trans
        (lintegral_const_mul _ ((hF i hi).comp (measurable_id.prodMk measurable_const)))
    simp_rw [hEval]
    rw [← lintegral_const_mul _ (hD i hi)]
    apply lintegral_mono_ae
    filter_upwards [hOverlap] with x hx
    have h_i : (∫⁻ t,F i (t,x) ∂ν) ≤ ∑ l ∈ I,∫⁻ t,F l (t,x) ∂ν :=
      Finset.single_le_sum (f := fun j => ∫⁻ t,F j (t,x) ∂ν) (fun _ _ => zero_le) hi
    rw [mul_comm C (D i x)]
    exact mul_le_mul' le_rfl (h_i.trans hx)
  refine (Finset.sum_le_sum fun i hi => mul_le_mul' le_rfl (h i hi)).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ac_rfl

/-- The same overlap pays both squared marker amplitudes in (P:22),
including the squared resolvent residual with any positive fixed δ.
The actual original positive activation and its second marker are
bounded between zero and one. -/
theorem marker_value_residual_fixed_bracket (τ : Measure Ω) [SFinite τ] (I : Finset ι)
    {T δ : ℝ} (hδ : 0 < δ) (m : ι → ℝ≥0∞) {C : ℝ≥0∞}
    (w F : ι → ℝ × Ω → ℝ) (D : ι → Ω → ℝ≥0∞)
    (hw : ∀ i ∈ I, Measurable (w i)) (hF : ∀ i ∈ I, Measurable (F i))
    (hD : ∀ i ∈ I, Measurable (D i))
    (hwB : ∀ i ∈ I, ∀ y, w i y ∈ Icc 0 1)
    (hFB : ∀ i ∈ I, ∀ y, F i y ∈ Icc 0 1)
    (hOverlap : ∀ᵐ x ∂τ, (∑ i ∈ I,∫⁻ t,ENNReal.ofReal (w i (t,x)+F i (t,x)) ∂logTime T) ≤ C) :
    let G i y := ENNReal.ofReal ((F i y)^2+((F i y-w i y)/δ)^2)
    (∑ i ∈ I,m i*∫⁻ t,∫⁻ x,G i (t,x)*D i x ∂τ ∂logTime T) ≤
      (ENNReal.ofReal (1+δ⁻¹^2)*C)*(∑ i ∈ I,m i*(∫⁻ x,D i x ∂τ)) := by
  let ν := logTime T
  let G i y := ENNReal.ofReal ((F i y)^2+((F i y-w i y)/δ)^2)
  let W i y := ENNReal.ofReal (w i y+F i y)
  let K := 1+δ⁻¹^2
  have hK : 0 ≤ K := by unfold K; positivity
  have hCmp (i : ι) (hi : i ∈ I) (y : ℝ × Ω) : G i y ≤ ENNReal.ofReal K*W i y := by
    rw [← ENNReal.ofReal_mul hK]
    apply ENNReal.ofReal_le_ofReal
    have hF₂ : (F i y)^2 ≤ F i y := by
      nlinarith only [mul_nonneg (hFB i hi y).1 (sub_nonneg.mpr (hFB i hi y).2)]
    have hw₂ : (w i y)^2 ≤ w i y := by
      nlinarith only [mul_nonneg (hwB i hi y).1 (sub_nonneg.mpr (hwB i hi y).2)]
    have hX : (F i y-w i y)^2 ≤ (F i y)^2+(w i y)^2 := by
      nlinarith only [mul_nonneg (hFB i hi y).1 (hwB i hi y).1]
    have hXX := mul_le_mul_of_nonneg_right (hX.trans (add_le_add hF₂ hw₂)) (sq_nonneg δ⁻¹)
    change (F i y)^2+((F i y-w i y)/δ)^2 ≤ K*(w i y+F i y)
    rw [div_eq_mul_inv,mul_pow]
    unfold K
    nlinarith only [hXX,hF₂,(hwB i hi y).1]
  have hBudget :
      ∀ᵐ x ∂τ, (∑ i ∈ I,∫⁻ t,G i (t,x) ∂ν) ≤ ENNReal.ofReal K*C := by
    filter_upwards [hOverlap] with x hx
    have hW (i : ι) (hi : i ∈ I) : Measurable (fun t => W i (t,x)) :=
      ((hw i hi).add (hF i hi)).ennreal_ofReal.comp (measurable_id.prodMk measurable_const)
    calc
      _ ≤ ∑ i ∈ I,∫⁻ t,ENNReal.ofReal K*W i (t,x) ∂ν :=
        Finset.sum_le_sum fun i hi => lintegral_mono fun t => hCmp i hi (t,x)
      _ = ENNReal.ofReal K*(∑ i ∈ I,∫⁻ t,W i (t,x) ∂ν) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi => lintegral_const_mul _ (hW i hi)
      _ ≤ _ := mul_le_mul' le_rfl hx
  exact marker_fixed_density_log_bracket τ I m G D
    (fun i hi => (((hF i hi).pow_const (2:ℕ)).add
      (((hF i hi).sub (hw i hi)).div_const δ |>.pow_const (2:ℕ))).ennreal_ofReal) hD hBudget

end YauGap.Endpoint
