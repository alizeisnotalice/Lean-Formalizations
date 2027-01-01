module

public import Gap.Recovery.RecoveryAverageLaw
public import Gap.Endpoint.HeatDisplacement

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Endpoint
open scoped ENNReal

variable {ι : Type*}

/-- The bracket of a nonnegative row-and-time cost in Proposition 9.1. -/
def recoveryBracket (indices : Finset ι) (weight : ι → ℝ≥0∞) (T : ℝ)
    (F : ι → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ i ∈ indices,weight i*(∫⁻ t, F i t ∂logTime T)

theorem logTime_ae_pos (T : ℝ) : ∀ᵐ t ∂logTime T, 0 < t := by
  exact (withDensity_absolutelyContinuous _ _).ae_le ((ae_restrict_mem measurableSet_Ioc).mono
    (fun _ (ht : _ ∈ Ioc 0 T) => ht.1))

private theorem sigmaFinite_logTime (T : ℝ) : SigmaFinite (logTime T) := by
  unfold logTime
  infer_instance

theorem recoveryBracket_mono_ae (indices : Finset ι) (weight : ι → ℝ≥0∞) (T : ℝ)
    {F G : ι → ℝ → ℝ≥0∞} (h : ∀ i ∈ indices, F i ≤ᵐ[logTime T] G i) :
    recoveryBracket indices weight T F ≤ recoveryBracket indices weight T G :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (lintegral_mono_ae (h i hi)) bot_le

theorem recoveryBracket_add (indices : Finset ι) (weight : ι → ℝ≥0∞) (T : ℝ)
    {F G : ι → ℝ → ℝ≥0∞} (hF : ∀ i ∈ indices, Measurable (F i)) :
    recoveryBracket indices weight T (fun i t => F i t+G i t) =
      recoveryBracket indices weight T F+recoveryBracket indices weight T G := by
  unfold recoveryBracket
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [lintegral_add_left (hF i hi),mul_add]

theorem recoveryBracket_const_mul (indices : Finset ι) (weight : ι → ℝ≥0∞) (T : ℝ)
    {F : ι → ℝ → ℝ≥0∞} (hF : ∀ i ∈ indices, Measurable (F i)) (a : ℝ≥0∞) :
    recoveryBracket indices weight T (fun i t => a*F i t) =
      a*recoveryBracket indices weight T F := by
  rw [recoveryBracket,recoveryBracket,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [lintegral_const_mul _ (hF i hi)]
  ac_rfl

/-- Bracket and normalized fraction average commute for the actual
two log-time and fraction variables. -/
theorem recoveryBracket_fraction_fubini (indices : Finset ι) (weight : ι → ℝ≥0∞) (T h : ℝ)
    {F : ι → ℝ → ℝ → ℝ≥0∞}
    (hF : ∀ i ∈ indices, Measurable (Function.uncurry (F i))) :
    recoveryBracket indices weight T (fun i t => ∫⁻ r,F i t r ∂recoveryAverageLaw h) =
      ∫⁻ r,recoveryBracket indices weight T (fun i t => F i t r) ∂recoveryAverageLaw h := by
  let ν := recoveryAverageLaw h
  let _ : SFinite ν := by unfold ν recoveryAverageLaw; infer_instance
  let _ : SigmaFinite (logTime T) := sigmaFinite_logTime T
  unfold recoveryBracket
  have hm (i : ι) (hi : i ∈ indices) : Measurable (fun r => ∫⁻ t,F i t r ∂logTime T) :=
    (hF i hi).lintegral_prod_left'
  change (∑ i ∈ indices,weight i*(∫⁻ t, ∫⁻ r,F i t r ∂ν ∂logTime T)) =
    ∫⁻ r, (∑ i ∈ indices,weight i*(∫⁻ t,F i t r ∂logTime T)) ∂ν
  rw [lintegral_finsetSum _ (fun i hi => (hm i hi).const_mul (weight i))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [lintegral_const_mul _ (hm i hi)]
  congr 1
  exact lintegral_lintegral_swap (hF i hi).aemeasurable

/-- The physical area marginal for all weighted rows, log times and
normalized fractions. The row labels are retained in each outer integral. -/
def recoveryBracketArea (indices : Finset ι) (weight : ι → ℝ≥0∞) (T h : ℝ)
    {X : Type*} [MeasurableSpace X] (ω : Measure X)
    (F : ι → ℝ → ℝ → X → ℝ≥0∞) : ℝ≥0∞ :=
  recoveryBracket indices weight T (fun i t => ∫⁻ r,∫⁻ x,F i t r x ∂ω ∂recoveryAverageLaw h)

/-- A single measure with index, physical time, fraction and area
realizes the iterated recovery bracket. -/
def recoveryBracketAreaLaw (indices : Finset ι) [MeasurableSpace ι] (weight : ι → ℝ≥0∞)
    (T h : ℝ) {X : Type*} [MeasurableSpace X] (ω : Measure X) :
    Measure (ι × (ℝ × (ℝ × X))) :=
  ∑ i ∈ indices,weight i • Measure.map (fun p => (i,p))
    ((logTime T).prod ((recoveryAverageLaw h).prod ω))

theorem recoveryBracketAreaLaw_lintegral (indices : Finset ι) [MeasurableSpace ι] (weight : ι → ℝ≥0∞)
    (T h : ℝ) {X : Type*} [MeasurableSpace X] (ω : Measure X) [SFinite ω]
    {F : ι × (ℝ × (ℝ × X)) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ a,F a ∂recoveryBracketAreaLaw indices weight T h ω) =
      recoveryBracketArea indices weight T h ω (fun i t r x => F (i,t,r,x)) := by
  let ν := recoveryAverageLaw h
  let _ : SFinite ν := by unfold ν recoveryAverageLaw; infer_instance
  rw [recoveryBracketAreaLaw,lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro i hi
  have hFi : Measurable (fun p : ℝ × (ℝ × X) => F (i,p)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hmap : Measurable (fun p : ℝ × (ℝ × X) => (i,p)) := measurable_const.prodMk measurable_id
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_map hF hmap,lintegral_prod _ hFi.aemeasurable]
  congr 1
  apply lintegral_congr
  intro t
  exact lintegral_prod _ (hFi.comp (measurable_const.prodMk measurable_id)).aemeasurable

/-- Passing a rowwise product-measure assertion to the finite weighted
area law preserves all positive rows and permits zero coefficients. -/
theorem recoveryBracketAreaLaw_ae (indices : Finset ι) [MeasurableSpace ι] (weight : ι → ℝ≥0∞)
    (T h : ℝ) {X : Type*} [MeasurableSpace X] (ω : Measure X) [SFinite ω]
    {P : ι × (ℝ × (ℝ × X)) → Prop} (hP : MeasurableSet {a | P a})
    (hRows : ∀ i ∈ indices, ∀ᵐ t ∂logTime T, ∀ᵐ r ∂recoveryAverageLaw h, ∀ᵐ x ∂ω, P (i,t,r,x)) :
    ∀ᵐ a ∂recoveryBracketAreaLaw indices weight T h ω, P a := by
  let ν := recoveryAverageLaw h
  let _ : SFinite ν := by unfold ν recoveryAverageLaw; infer_instance
  rw [recoveryBracketAreaLaw,ae_finsetSum_measure_iff]
  intro i hi
  apply Measure.ae_smul_measure _ (weight i)
  have hm : Measurable (fun p : ℝ × (ℝ × X) => (i,p)) := measurable_const.prodMk measurable_id
  rw [ae_map_iff hm.aemeasurable hP]
  apply (Measure.ae_prod_iff_ae_ae (hP.preimage hm)).2
  filter_upwards [hRows i hi] with t ht
  have hs : MeasurableSet {p : ℝ × X | P (i,t,p.1,p.2)} :=
    hP.preimage (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  exact (Measure.ae_prod_iff_ae_ae hs).2 ht

end YauGap.Recovery
