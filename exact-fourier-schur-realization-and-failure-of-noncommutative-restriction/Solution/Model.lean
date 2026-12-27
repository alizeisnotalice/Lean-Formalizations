module

public import Solution.BudgetAmbient

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Classical ENNReal Topology Matrix.Norms.Elementwise ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
namespace PalomarR407
attribute [local instance] slMeasurable
variable {d : ℕ}

namespace ModelBridge
open Set R407
open scoped InnerProductSpace NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

local instance slBorel (n : ℕ) : BorelSpace (SL n) := ⟨rfl⟩

variable {Γ : Subgroup (SL d)} {D : Set (V d)} {k : ℕ}
variable [Countable Γ] [DiscreteTopology Γ]

abbrev E (Γ : Subgroup (SL d)) (k : ℕ) := Hilbert (Measure.count : Measure Γ) k
abbrev I (Γ : Subgroup (SL d)) (k : ℕ) := Γ × Fin k
abbrev Sec {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (Γ : Subgroup (SL d)) (k : ℕ) :=
  Lp ℂ 2 (μ.prod (Measure.count : Measure (I Γ k)))
abbrev EndSec {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (Γ : Subgroup (SL d)) (k : ℕ) :=
  Sec μ Γ k →L[ℂ] Sec μ Γ k

lemma fiber_measure :
    ampMeasure (Measure.count : Measure Γ) k = (Measure.count : Measure (I Γ k)) :=
  CoordinateBridge.counts

lemma l2_mem {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {f : Y → ℂ}
    (hf : AEMeasurable f μ) :
    MemLp f 2 μ ↔ (∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ) < (⊤ : ℝ≥0∞) := by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]

lemma l2_energy {Y : Type} [MeasurableSpace Y] {μ : Measure Y} (u : Lp ℂ 2 μ) :
    ENNReal.ofReal (‖u‖ ^ 2) = ∫⁻ y, ‖u y‖ₑ ^ 2 ∂μ := by
  rw [Lp.norm_def, ← ENNReal.toReal_pow,
    ENNReal.ofReal_toReal (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top u)),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) (Lp.stronglyMeasurable u).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  norm_num

lemma fiber_energy (u : E Γ k) :
    ENNReal.ofReal (‖u‖ ^ 2) = ∑' i, ‖u i‖ₑ ^ 2 := by
  have h (f : I Γ k → ℝ≥0∞) :
      (∫⁻ i, f i ∂ampMeasure (Measure.count : Measure Γ) k) = ∑' i, f i := by
    rw [fiber_measure, lintegral_count]
  exact (l2_energy u).trans (h _)

lemma vec_apply (j i : I Γ k) : unitVec j i = if i = j then 1 else 0 := by
  let a (i : I Γ k) := if i = j then (1 : ℂ) else 0
  have hm : MemLp a 2 (ampMeasure (Measure.count : Measure Γ) k) := by
    rw [fiber_measure, l2_mem (measurable_of_countable a).aemeasurable, lintegral_count,
      tsum_eq_single j]
    · simp [a]
    · intro i hi
      simp [a, hi]
  change (if h : MemLp a 2 (ampMeasure (Measure.count : Measure Γ) k) then h.toLp a else 0) i = a i
  rw [dif_pos hm]
  exact TraceBridge.amp_count_ae (P := fun t => hm.toLp a t = a t) hm.coeFn_toLp i

lemma inner_series (u v : E Γ k) :
    ⟪u, v⟫_ℂ = ∑' i, star (u i) * v i := by
  have h (i : I Γ k) : (ampMeasure (Measure.count : Measure Γ) k).real {i} = 1 := by
    simp [fiber_measure, measureReal_def]
  rw [L2.inner_def, integral_countable (L2.integrable_inner (𝕜 := ℂ) u v)]
  simp only [h, one_smul, RCLike.inner_apply, starRingEnd_apply, mul_comm]

lemma inner_unit (u : E Γ k) (j : I Γ k) : ⟪unitVec j, u⟫_ℂ = u j := by
  rw [inner_series, tsum_eq_single j]
  · simp [vec_apply]
  · intro i hi
    simp [vec_apply, hi]

lemma row (B : FiberOp Γ k) (u : E Γ k) (i : I Γ k) :
    B u i = ∑' j, entry B i j * u j := by
  have he (j : I Γ k) : entry B i j = star ((ContinuousLinearMap.adjoint B (unitVec i)) j) := by
    unfold entry
    rw [← inner_unit, ← ContinuousLinearMap.adjoint_inner_left, inner_series, tsum_eq_single j]
    · simp [vec_apply]
    · intro t ht
      simp [vec_apply, ht]
  rw [← inner_unit (B u) i, ← ContinuousLinearMap.adjoint_inner_left, inner_series]
  exact tsum_congr fun j => by rw [he]

lemma fiber_ext {u v : E Γ k} (h : ∀ i, u i = v i) : u = v :=
  Lp.ext (Eventually.of_forall h)

lemma entries_ext {A B : FiberOp Γ k} (h : ∀ i j, entry A i j = entry B i j) : A = B := by
  apply ContinuousLinearMap.ext
  intro u
  apply fiber_ext
  intro i
  rw [row A, row B]
  exact tsum_congr fun j => by rw [h]

lemma eval_add (u v : E Γ k) (i : I Γ k) : (u + v) i = u i + v i :=
  TraceBridge.amp_count_ae (P := fun j => (u + v) j = u j + v j) (Lp.coeFn_add u v) i

lemma eval_smul (c : ℂ) (u : E Γ k) (i : I Γ k) : (c • u) i = c * u i :=
  TraceBridge.amp_count_ae (P := fun j => (c • u) j = c * u j) (Lp.coeFn_smul c u) i

section Sections
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]

def WField (μ : Measure Y) (F : Y → FiberOp Γ k) : Prop :=
  (∀ i j, AEMeasurable (fun y => entry (F y) i j) μ) ∧
  ∃ C : ℝ, ∀ᵐ y ∂μ, ‖F y‖ ≤ C

def slice (u : Sec μ Γ k) (y : Y) : E Γ k :=
  let f := fun i : I Γ k => u (y,i)
  if h : MemLp f 2 (ampMeasure (Measure.count : Measure Γ) k) then h.toLp f else 0

def cost (u : Sec μ Γ k) (y : Y) : ℝ≥0∞ := ∑' i : I Γ k, ‖u (y,i)‖ₑ ^ 2

lemma cost_meas (u : Sec μ Γ k) : Measurable (cost u) :=
  Measurable.tsum fun _ =>
    (((Lp.stronglyMeasurable u).measurable.comp measurable_prodMk_right).eNorm.pow_const (2 : ℕ))

lemma cost_integral (u : Sec μ Γ k) :
    (∫⁻ y, cost u y ∂μ) = ENNReal.ofReal (‖u‖ ^ 2) := by
  rw [l2_energy, lintegral_prod _
    ((Lp.stronglyMeasurable u).measurable.eNorm.pow_const (2 : ℕ)).aemeasurable]
  simp only [lintegral_count, cost]

lemma slice_eval (u : Sec μ Γ k) : ∀ᵐ y ∂μ, ∀ i, slice u y i = u (y,i) := by
  have hf : (∫⁻ y, cost u y ∂μ) < (⊤ : ℝ≥0∞) := by rw [cost_integral]; exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (cost_meas u) hf.ne] with y hy
  let f (i : I Γ k) := u (y,i)
  have hm : MemLp f 2 (ampMeasure (Measure.count : Measure Γ) k) := by
    rw [fiber_measure, l2_mem (measurable_of_countable f).aemeasurable, lintegral_count]
    exact hy
  change ∀ i, (if h : MemLp f 2 (ampMeasure (Measure.count : Measure Γ) k)
      then h.toLp f else 0) i = f i
  rw [dif_pos hm]
  exact TraceBridge.amp_count_ae (P := fun t => hm.toLp f t = f t) hm.coeFn_toLp

lemma slice_cost (u : Sec μ Γ k) :
    ∀ᵐ y ∂μ, cost u y = ENNReal.ofReal (‖slice u y‖ ^ 2) := by
  filter_upwards [slice_eval u] with y hy
  rw [fiber_energy]
  exact tsum_congr fun i => by rw [hy]

lemma sec_all {P : Y × I Γ k → Prop}
    (h : ∀ᵐ z ∂μ.prod (Measure.count : Measure (I Γ k)), P z) :
    ∀ᵐ y ∂μ, ∀ i, P (y,i) :=
  (Measure.ae_ae_of_ae_prod h).mono fun _ hy => Measure.ae_count_iff.mp hy

lemma sec_ext {u v : Sec μ Γ k} (h : ∀ᵐ y ∂μ, slice u y = slice v y) : u = v := by
  have he : ∀ᵐ y ∂μ, ∀ i, u (y,i) = v (y,i) := by
    filter_upwards [h, slice_eval u, slice_eval v] with y hy hu hv
    intro i
    rw [← hu, ← hv, hy]
  apply Lp.ext
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with z hz
  exact hz z.2

lemma slice_add (u v : Sec μ Γ k) :
    ∀ᵐ y ∂μ, slice (u + v) y = slice u y + slice v y := by
  filter_upwards [slice_eval (u + v), slice_eval u, slice_eval v, sec_all (Lp.coeFn_add u v)]
    with y he hu hv ha
  exact fiber_ext fun i => by rw [he, eval_add, hu, hv]; exact ha i

lemma slice_sub (u v : Sec μ Γ k) :
    ∀ᵐ y ∂μ, slice (u - v) y = slice u y - slice v y := by
  have h := slice_add (u - v) v
  rw [sub_add_cancel] at h
  exact h.mono fun _ hy => eq_sub_iff_add_eq.mpr hy.symm

lemma slice_smul (c : ℂ) (u : Sec μ Γ k) :
    ∀ᵐ y ∂μ, slice (c • u) y = c • slice u y := by
  filter_upwards [slice_eval (c • u), slice_eval u, sec_all (Lp.coeFn_smul c u)]
    with y he hu ha
  exact fiber_ext fun i => by rw [he, eval_smul, hu]; exact ha i

lemma eval_meas (u : Sec μ Γ k) (i : I Γ k) :
    AEMeasurable (fun y => slice u y i) μ :=
  ((Lp.stronglyMeasurable u).measurable.comp
    (show Measurable (fun y : Y => (y,i)) from measurable_prodMk_right)).aemeasurable.congr
      ((slice_eval u).mono fun _ h => (h i).symm)

lemma assemble {a : Y → E Γ k} (ha : ∀ i, AEMeasurable (fun y => a y i) μ)
    {B : ℝ≥0∞} (hB : B < (⊤ : ℝ≥0∞))
    (h : (∫⁻ y, ENNReal.ofReal (‖a y‖ ^ 2) ∂μ) ≤ B) :
    ∃ v : Sec μ Γ k, (∀ᵐ y ∂μ, slice v y = a y) ∧ ENNReal.ofReal (‖v‖ ^ 2) ≤ B := by
  choose b hb he using ha
  let f (z : Y × I Γ k) := b z.2 z.1
  have hf : Measurable f := measurable_from_prod_countable_left hb
  have hall : ∀ᵐ y ∂μ, ∀ i, a y i = b i y := ae_all_iff.mpr he
  have hi : (∫⁻ z, ‖f z‖ₑ ^ 2 ∂μ.prod Measure.count) ≤ B := by
    rw [lintegral_prod _ (hf.eNorm.pow_const (2 : ℕ)).aemeasurable]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h
    filter_upwards [hall] with y hy
    rw [lintegral_count, fiber_energy]
    exact tsum_congr fun i => by rw [hy] <;> rfl
  have hm := (l2_mem hf.aemeasurable).mpr (hi.trans_lt hB)
  let v := hm.toLp f
  refine ⟨v, ?_, ?_⟩
  · filter_upwards [slice_eval v, hall, sec_all hm.coeFn_toLp] with y hy h1 h2
    apply fiber_ext
    intro i
    rw [hy, h1]
    exact h2 i
  · rw [l2_energy]
    exact (lintegral_congr_ae (hm.coeFn_toLp.mono fun z hz =>
      congrArg (fun c : ℂ => ‖c‖ₑ ^ 2) hz)).trans_le hi

/-- A field is realized from the scalar coefficients, without strong measurability
    into the operator norm topology. -/
theorem realize {F : Y → FiberOp Γ k} (hF : WField μ F) :
    ∃ T : EndSec μ Γ k, ∀ u, ∀ᵐ y ∂μ, slice (T u) y = F y (slice u y) := by
  obtain ⟨C, hC⟩ := hF.2
  let K := max C 0
  have hK : 0 ≤ K := le_max_right _ _
  have hex (u : Sec μ Γ k) : ∃ v : Sec μ Γ k,
      (∀ᵐ y ∂μ, slice v y = F y (slice u y)) ∧ ‖v‖ ≤ K * ‖u‖ := by
    let a (y : Y) := F y (slice u y)
    have ha (i : I Γ k) : AEMeasurable (fun y => a y i) μ := by
      have hm : AEMeasurable (fun y => ∑' j, entry (F y) i j * slice u y j) μ :=
        AEMeasurable.tsum fun j => (hF.1 i j).mul (eval_meas u j)
      exact hm.congr (Eventually.of_forall fun y => (row (F y) (slice u y) i).symm)
    have hi : (∫⁻ y, ENNReal.ofReal (‖a y‖ ^ 2) ∂μ) ≤ ENNReal.ofReal ((K * ‖u‖) ^ 2) := by
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ← cost_integral,
        ← lintegral_const_mul _ (cost_meas u)]
      apply lintegral_mono_ae
      filter_upwards [hC, slice_cost u] with y hy he
      rw [he, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
      apply ENNReal.ofReal_le_ofReal
      exact pow_le_pow_left₀ (norm_nonneg _) ((F y).le_of_opNorm_le (hy.trans (le_max_left _ _)) _) 2
    obtain ⟨v,hv,hb⟩ := assemble ha ENNReal.ofReal_lt_top hi
    exact ⟨v,hv,(sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
      ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hb)⟩
  choose T hT hb using hex
  let L : Sec μ Γ k →ₗ[ℂ] Sec μ Γ k :=
    { toFun := T
      map_add' := by
        intro u v
        apply sec_ext
        filter_upwards [hT (u + v), hT u, hT v, slice_add u v, slice_add (T u) (T v)]
          with y hn hu hv he h'
        rw [hn, he, map_add, h', hu, hv]
      map_smul' := by
        intro c u
        apply sec_ext
        filter_upwards [hT (c • u), hT u, slice_smul c u, slice_smul c (T u)]
          with y hn hu he h'
        simp only [RingHom.id_apply]
        rw [hn, he, map_smul, h', hu] }
  exact ⟨L.mkContinuous K hb, hT⟩

def maskFun (S : Set Y) (y : Y) : ℂ := if y ∈ S then 1 else 0

lemma maskFun_meas {S : Set Y} (hS : MeasurableSet S) : Measurable (maskFun S) :=
  Measurable.ite hS measurable_const measurable_const

lemma maskFun_bound (S : Set Y) (y : Y) : ‖maskFun S y‖ ≤ 1 := by
  unfold maskFun
  split <;> simp

def mask (μ : Measure Y) (Γ : Subgroup (SL d)) (k : ℕ) (S : Set Y) (hS : MeasurableSet S) :
    EndSec μ Γ k :=
  boundedMulOp (maskFun S ∘ Prod.fst) ((maskFun_meas hS).comp measurable_fst)
    (fun z => maskFun_bound S z.1)

lemma mask_eval {S : Set Y} (hS : MeasurableSet S) (u : Sec μ Γ k) :
    ∀ᵐ y ∂μ, ∀ i, mask μ Γ k S hS u (y,i) = maskFun S y * u (y,i) :=
  sec_all (boundedMulOp_ae (maskFun S ∘ Prod.fst) ((maskFun_meas hS).comp measurable_fst)
    (fun z => maskFun_bound S z.1) u)

lemma mask_energy {S : Set Y} (hS : MeasurableSet S) (u : Sec μ Γ k) :
    (∫⁻ y in S, cost u y ∂μ) = ENNReal.ofReal (‖mask μ Γ k S hS u‖ ^ 2) := by
  rw [← lintegral_indicator hS, ← cost_integral]
  apply lintegral_congr_ae
  filter_upwards [mask_eval hS u] with y hy
  by_cases h : y ∈ S
  · simp [h, cost, hy, maskFun]
  · simp [h, cost, hy, maskFun]

def Local (T : EndSec μ Γ k) : Prop :=
  ∀ (S : Set Y) (hS : MeasurableSet S), T.comp (mask μ Γ k S hS) = (mask μ Γ k S hS).comp T

lemma slice_le {T : EndSec μ Γ k} (hT : Local T) (u : Sec μ Γ k) :
    ∀ᵐ y ∂μ, ‖slice (T u) y‖ ≤ ‖T‖ * ‖slice u y‖ := by
  have h : cost (T u) ≤ᵐ[μ] fun y => ENNReal.ofReal (‖T‖ ^ 2) * cost u y := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (cost_meas _) ?_
    intro S hS _
    have he : T (mask μ Γ k S hS u) = mask μ Γ k S hS (T u) :=
      DFunLike.congr_fun (hT S hS) u
    rw [lintegral_const_mul _ (cost_meas u), mask_energy hS, mask_energy hS,
      ← he, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2)
  filter_upwards [h, slice_cost u, slice_cost (T u)] with y hy hu hv
  change cost (T u) y ≤ ENNReal.ofReal (‖T‖ ^ 2) * cost u y at hy
  rw [hu, hv, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow,
    ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hy
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hy

lemma slice_dist {T : EndSec μ Γ k} (hT : Local T) (u v : Sec μ Γ k) :
    ∀ᵐ y ∂μ, dist (slice (T u) y) (slice (T v) y) ≤ ‖T‖ * dist (slice u y) (slice v y) := by
  have h := slice_le hT (u - v)
  rw [map_sub] at h
  filter_upwards [h, slice_sub (T u) (T v), slice_sub u v] with y hy he he'
  rwa [dist_eq_norm, dist_eq_norm, ← he, ← he']

/-- Local constant sections are needed only on a countable exhaustion. -/
lemma constants (μ : Measure Y) [SigmaFinite μ] (v : E Γ k) (n : ℕ) :
    ∃ u : Sec μ Γ k, ∀ᵐ y ∂μ, y ∈ spanningSets μ n → slice u y = v := by
  let S := spanningSets μ n
  have hS : MeasurableSet S := measurableSet_spanningSets μ n
  let a (y : Y) : E Γ k := if y ∈ S then v else 0
  have ha (i : I Γ k) : AEMeasurable (fun y => a y i) μ := by
    have he : (fun y => a y i) = (fun y => if y ∈ S then v i else (0 : E Γ k) i) := by
      funext y
      unfold a
      split <;> rfl
    rw [he]
    exact (Measurable.ite hS measurable_const measurable_const).aemeasurable
  have hi : (∫⁻ y, ENNReal.ofReal (‖a y‖ ^ 2) ∂μ) < (⊤ : ℝ≥0∞) := by
    have he : (fun y => ENNReal.ofReal (‖a y‖ ^ 2)) =
        S.indicator (fun _ => ENNReal.ofReal (‖v‖ ^ 2)) := by
      funext y
      by_cases h : y ∈ S <;> simp [a, h]
    rw [he, lintegral_indicator_const hS]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_spanningSets_lt_top μ n)
  obtain ⟨u, hu, _⟩ := assemble ha hi le_rfl
  exact ⟨u, hu.mono fun _ hy h => hy.trans (if_pos h)⟩

/-- The local images of a fixed vector, with no exceptional set selected
    in advance for the uncountable family of possible vectors. -/
def testImage (T : EndSec μ Γ k) (v : E Γ k) (y : Y) : E Γ k :=
  slice (T (constants μ v (spanningSetsIndex μ y)).choose) y

lemma test_compare {T : EndSec μ Γ k} (hT : Local T) (u : Sec μ Γ k) (v : E Γ k) :
    ∀ᵐ y ∂μ, dist (slice (T u) y) (testImage T v y) ≤ ‖T‖ * dist (slice u y) v := by
  filter_upwards [ae_all_iff.mpr (fun n => (constants μ v n).choose_spec),
    ae_all_iff.mpr (fun n => slice_dist hT u (constants μ v n).choose)] with y he hh
  have h := hh (spanningSetsIndex μ y)
  rw [he _ (mem_spanningSetsIndex μ y)] at h
  exact h

lemma test_dist {T : EndSec μ Γ k} (hT : Local T) (v w : E Γ k) :
    ∀ᵐ y ∂μ, dist (testImage T v y) (testImage T w y) ≤ ‖T‖ * dist v w := by
  filter_upwards [ae_all_iff.mpr (fun n => (constants μ v n).choose_spec),
    ae_all_iff.mpr (fun n => test_compare hT (constants μ v n).choose w)] with y he hh
  have h := hh (spanningSetsIndex μ y)
  rw [he _ (mem_spanningSetsIndex μ y)] at h
  exact h

/-- Extend countably many samples by the common Lipschitz bound. For every
    section, its comparison with all these samples holds off a single null set. -/
lemma continuous_model {T : EndSec μ Γ k} (hT : Local T)
    (S : Set (E Γ k)) (hS : S.Countable) (hd : Dense S) :
    ∃ b : Y → E Γ k → E Γ k,
      (∀ᵐ y ∂μ, LipschitzWith ‖T‖₊ (b y)) ∧
      ∀ u : Sec μ Γ k, ∀ᵐ y ∂μ, slice (T u) y = b y (slice u y) := by
  letI : Countable S := hS.to_subtype
  let a (y : Y) (v : S) := testImage T v.val y
  let b (y : Y) := hd.extend (a y)
  have hL : ∀ᵐ y ∂μ, LipschitzWith ‖T‖₊ (a y) := by
    filter_upwards [ae_all_iff.mpr (fun v : S => ae_all_iff.mpr
      (fun w : S => test_dist hT v.val w.val))] with y hy
    exact lipschitzWith_iff_dist_le_mul.mpr hy
  refine ⟨b, hL.mono fun _ h => hd.lipschitzWith_extend h, ?_⟩
  intro u
  filter_upwards [hL, ae_all_iff.mpr (fun v : S => test_compare hT u v.val)] with y h hy
  let W := {v : E Γ k | dist (slice (T u) y) (b y v) ≤ ‖T‖ * dist (slice u y) v}
  have hc : Continuous (b y) := (hd.lipschitzWith_extend h).continuous
  have hW : IsClosed W := isClosed_le (continuous_const.dist hc)
    (continuous_const.mul (continuous_const.dist continuous_id))
  have hs : S ⊆ W := by
    intro v hv
    change dist _ (hd.extend (a y) v) ≤ _
    rw [hd.extend_eq h.continuous ⟨v,hv⟩]
    exact hy ⟨v,hv⟩
  have hu : dist (slice (T u) y) (b y (slice u y)) ≤
      ‖T‖ * dist (slice u y) (slice u y) := closure_minimal hs hW (hd _)
  simpa using hu

lemma local_linear {T : EndSec μ Γ k} {b : Y → E Γ k → E Γ k}
    (hb : ∀ u, ∀ᵐ y ∂μ, slice (T u) y = b y (slice u y))
    (v w : E Γ k) (c : ℂ) :
    ∀ᵐ y ∂μ, b y (v + w) = b y v + b y w ∧ b y (c • v) = c • b y v := by
  have h (n : ℕ) : ∀ᵐ y ∂μ, y ∈ spanningSets μ n →
      b y (v + w) = b y v + b y w ∧ b y (c • v) = c • b y v := by
    obtain ⟨u, hu⟩ := constants μ v n
    obtain ⟨s, hs⟩ := constants μ w n
    have h₁ := hb (u + s)
    have h₂ := hb (c • u)
    rw [map_add] at h₁
    rw [map_smul] at h₂
    filter_upwards [hu, hs, hb u, hb s, h₁, h₂, slice_add (T u) (T s), slice_add u s,
      slice_smul c (T u), slice_smul c u] with y hu' hs' h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
    intro hy
    rw [← hu' hy, ← hs' hy, ← h₈, ← h₁₀, ← h₅, ← h₆, h₇, h₉, h₃, h₄]
    exact ⟨rfl,rfl⟩
  exact (ae_all_iff.mpr h).mono fun y hy => hy _ (mem_spanningSetsIndex μ y)

lemma model_linear {T : EndSec μ Γ k} {b : Y → E Γ k → E Γ k}
    (hL : ∀ᵐ y ∂μ, LipschitzWith ‖T‖₊ (b y))
    (hb : ∀ u, ∀ᵐ y ∂μ, slice (T u) y = b y (slice u y))
    (S : Set (E Γ k)) (hS : S.Countable) (hd : Dense S) :
    ∀ᵐ y ∂μ, ∃ B : FiberOp Γ k, (∀ v, B v = b y v) ∧ ‖B‖ ≤ ‖T‖ := by
  obtain ⟨K, hK, hk⟩ := TopologicalSpace.exists_countable_dense ℂ
  letI : Countable S := hS.to_subtype
  letI : Countable K := hK.to_subtype
  have hadd : ∀ᵐ y ∂μ, ∀ v w : S, b y (v.val + w.val) = b y v.val + b y w.val :=
    ae_all_iff.mpr fun v => ae_all_iff.mpr fun w =>
      (local_linear hb v.val w.val 0).mono fun _ h => h.1
  have hsm : ∀ᵐ y ∂μ, ∀ c : K, ∀ v : S, b y (c.val • v.val) = c.val • b y v.val :=
    ae_all_iff.mpr fun c => ae_all_iff.mpr fun v =>
      (local_linear hb v.val v.val c.val).mono fun _ h => h.2
  filter_upwards [hL, hadd, hsm] with y h hy hz
  have hc := h.continuous
  have h1 : ∀ v w, b y (v + w) = b y v + b y w := by
    have hcl : IsClosed {p : E Γ k × E Γ k | b y (p.1 + p.2) = b y p.1 + b y p.2} :=
      isClosed_eq (hc.comp (continuous_fst.add continuous_snd))
        ((hc.comp continuous_fst).add (hc.comp continuous_snd))
    have hsub : S ×ˢ S ⊆ {p : E Γ k × E Γ k | b y (p.1 + p.2) = b y p.1 + b y p.2} :=
      fun p hp => hy ⟨p.1,hp.1⟩ ⟨p.2,hp.2⟩
    exact fun v w => closure_minimal hsub hcl ((hd.prod hd) (v,w))
  have h2 : ∀ (c : ℂ) v, b y (c • v) = c • b y v := by
    have hcl : IsClosed {p : ℂ × E Γ k | b y (p.1 • p.2) = p.1 • b y p.2} :=
      isClosed_eq (hc.comp (continuous_fst.smul continuous_snd))
        (continuous_fst.smul (hc.comp continuous_snd))
    have hsub : K ×ˢ S ⊆ {p : ℂ × E Γ k | b y (p.1 • p.2) = p.1 • b y p.2} :=
      fun p hp => hz ⟨p.1,hp.1⟩ ⟨p.2,hp.2⟩
    exact fun c v => closure_minimal hsub hcl ((hk.prod hd) (c,v))
  let B : FiberOp Γ k :=
    { toFun := b y
      map_add' := h1
      map_smul' := h2
      cont := hc }
  refine ⟨B, fun _ => rfl, B.opNorm_le_bound (norm_nonneg _) fun v => ?_⟩
  have ht : LipschitzWith ‖T‖₊ B := h
  simpa [dist_zero_right] using ht.dist_le_mul v 0

section ExtractField
attribute [local irreducible] spanningSetsIndex spanningSets
set_option maxHeartbeats 4500000 in
set_option diagnostics true in
lemma extract_entry_measurable {T : EndSec μ Γ k} {F : Y → FiberOp Γ k}
    (hr : ∀ u : Sec μ Γ k, ∀ᵐ y ∂μ, slice (T u) y = F y (slice u y))
    (i j : I Γ k) : AEMeasurable (fun y => entry (F y) i j) μ := by
  let u (n : ℕ) := (constants μ (unitVec j) n).choose
  let a (n : ℕ) (y : Y) := T (u n) (y,i)
  have hm (n : ℕ) : Measurable (a n) :=
    (Lp.stronglyMeasurable (T (u n))).measurable.comp measurable_prodMk_right
  have he (n : ℕ) : ∀ᵐ y ∂μ, y ∈ spanningSets μ n → a n y = entry (F y) i j := by
    filter_upwards [(constants μ (unitVec j) n).choose_spec, hr (u n), slice_eval (T (u n))]
      with y hy h1 h2
    intro ht
    have hlocal : slice (u n) y = unitVec j := hy ht
    change T (u n) (y,i) = F y (unitVec j) i
    rw [← h2, h1, hlocal]
  trace "entry: before measurable selector"
  have hm' : Measurable (fun y => a (spanningSetsIndex μ y) y) :=
    (show Measurable (fun p : Y × ℕ => a p.2 p.1) from measurable_from_prod_countable_left hm).comp
      (measurable_id.prodMk (measurableSet_spanningSetsIndex μ))
  trace "entry: before AE selector"
  have hh : ∀ᵐ y ∂μ, ∀ n : ℕ, y ∈ spanningSets μ n → a n y = entry (F y) i j :=
    ae_all_iff.mpr he
  have hEq : (fun y => a (spanningSetsIndex μ y) y) =ᵐ[μ] (fun y => entry (F y) i j) :=
    hh.mono fun y hy => hy (spanningSetsIndex μ y) (mem_spanningSetsIndex μ y)
  exact hm'.aemeasurable.congr hEq

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 4500000 in
set_option diagnostics true in
theorem extract {T : EndSec μ Γ k} (hT : Local T) :
    ∃ F : Y → FiberOp Γ k, WField μ F ∧
      ∀ u, ∀ᵐ y ∂μ, slice (T u) y = F y (slice u y) := by
  letI : SecondCountableTopology Γ := DiscreteTopology.secondCountableTopology_of_countable
  letI : SigmaFinite (ampMeasure (Measure.count : Measure Γ) k) := by
    rw [fiber_measure]; infer_instance
  letI : Fact ((2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : MeasurableSpace.CountablyGenerated (I Γ k) := inferInstance
  letI : IsSeparable (ampMeasure (Measure.count : Measure Γ) k) := inferInstance
  letI : SecondCountableTopology (Lp ℂ 2 (ampMeasure (Measure.count : Measure Γ) k)) := Lp.SecondCountableTopology
  letI : TopologicalSpace.SeparableSpace (E Γ k) :=
    (inferInstance : TopologicalSpace.SeparableSpace (Lp ℂ 2 (ampMeasure (Measure.count : Measure Γ) k)))
  trace "extract: before dense"
  obtain ⟨S,hS,hd⟩ := TopologicalSpace.exists_countable_dense (E Γ k)
  trace "extract: before model"
  obtain ⟨b,hL,hb⟩ := continuous_model hT S hS hd
  let P (y : Y) := ∃ B : FiberOp Γ k, (∀ v, B v = b y v) ∧ ‖B‖ ≤ ‖T‖
  trace "extract: before linear"
  have hp : ∀ᵐ y ∂μ, P y := model_linear hL hb S hS hd
  let F (y : Y) : FiberOp Γ k := if h : P y then h.choose else 0
  have hf : ∀ᵐ y ∂μ, (∀ v, F y v = b y v) ∧ ‖F y‖ ≤ ‖T‖ := by
    filter_upwards [hp] with y hy
    unfold F
    rw [dif_pos hy]
    exact hy.choose_spec
  have hr (u : Sec μ Γ k) : ∀ᵐ y ∂μ, slice (T u) y = F y (slice u y) := by
    filter_upwards [hf, hb u] with y hy hu
    rw [hu, hy.1]
  trace "extract: before field"
  refine ⟨F, ⟨?_, ‖T‖, hf.mono fun _ h => h.2⟩, hr⟩
  exact fun i j => extract_entry_measurable hr i j

end ExtractField

end Sections

abbrev base (D : Set (V d)) (Γ : Subgroup (SL d)) := (onSet D).prod (Measure.count : Measure Γ)
abbrev Room (D : Set (V d)) (Γ : Subgroup (SL d)) (k : ℕ) := Sec (base D Γ) Γ k

def pack (D : Set (V d)) (Γ : Subgroup (SL d)) (k : ℕ) :
    ((D × Γ) × I Γ k) ≃ᵐ ((D × Γ × Γ) × Fin k) where
  toFun z := ((z.1.1,z.2.1,z.1.2),z.2.2)
  invFun z := ((z.1.1,z.1.2.2),z.1.2.1,z.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun z : (D × Γ) × I Γ k => ((z.1.1,z.2.1,z.1.2),z.2.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : (D × Γ × Γ) × Fin k => ((z.1.1,z.1.2.2),z.1.2.1,z.2))
    fun_prop

variable [SigmaFinite (onSet D)]

lemma pack_pres :
    MeasurePreserving (pack D Γ k) ((base D Γ).prod Measure.count)
      (ampMeasure (orbitMeasure Γ D) k) := by
  have hswap := (MeasurePreserving.id (onSet D)).prod
    (Measure.measurePreserving_swap (μ := (Measure.count : Measure Γ))
      (ν := (Measure.count : Measure Γ)))
  have ha := measurePreserving_prodAssoc (onSet D) (Measure.count : Measure Γ)
    (Measure.count : Measure Γ)
  have hb := measurePreserving_prodAssoc (base D Γ) (Measure.count : Measure Γ)
    (Measure.count : Measure (Fin k))
  rw [← CoordinateBridge.counts (Γ := Γ) (k := k)]
  exact ((hswap.comp ha).prod (MeasurePreserving.id Measure.count)).comp
    (hb.symm MeasurableEquiv.prodAssoc)

def regroup : Hilbert (orbitMeasure Γ D) k ≃ₗᵢ[ℂ] Room D Γ k :=
  lpPullbackEquiv (pack D Γ k) pack_pres

def W (U : OrbitUnitary Γ D k) : Hilbert (haar Γ) k ≃ₗᵢ[ℂ] Room D Γ k := U.trans regroup

lemma W_eval (U : OrbitUnitary Γ D k) (u : Hilbert (haar Γ) k) :
    ∀ᵐ y ∂base D Γ, ∀ i : I Γ k, slice (W U u) y i = U u ((y.1,i.1,y.2),i.2) := by
  have h := lpPullbackEquiv_ae (pack D Γ k) pack_pres (U u)
  filter_upwards [slice_eval (W U u), sec_all h] with y hy he
  exact fun i => (hy i).trans (he i)

def transfer (U : OrbitUnitary Γ D k) (A : Op (haar Γ) k) : EndSec (base D Γ) Γ k :=
  (W U).conjStarAlgEquiv A

lemma transfer_apply (U : OrbitUnitary Γ D k) (A : Op (haar Γ) k) (u : Hilbert (haar Γ) k) :
    transfer U A (W U u) = W U (A u) := by
  change W U (A ((W U).symm (W U u))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

lemma base_all {P : D × Γ → Prop} (h : ∀ᵐ y ∂base D Γ, P y) :
    ∀ᵐ x ∂onSet D, ∀ r, P (x,r) :=
  (Measure.ae_ae_of_ae_prod h).mono fun _ hy => Measure.ae_count_iff.mp hy

lemma orbit_of_all {P : (D × Γ × Γ) × Fin k → Prop}
    (h : ∀ᵐ x ∂onSet D, ∀ t r : Γ, ∀ i : Fin k, P ((x,t,r),i)) :
    ∀ᵐ z ∂ampMeasure (orbitMeasure Γ D) k, P z := by
  have h' : ∀ᵐ y ∂orbitMeasure Γ D, ∀ t r : Γ, ∀ i : Fin k, P ((y.1,t,r),i) :=
    Measure.quasiMeasurePreserving_fst.ae h
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h'] with z hz
  exact hz z.1.2.1 z.1.2.2 z.2

lemma represents_iff (U : OrbitUnitary Γ D k) (A : Op (haar Γ) k) (F : D → FiberOp Γ k) :
    Represents U A F ↔
      ∀ u, ∀ᵐ y ∂base D Γ, slice (transfer U A u) y = F y.1 (slice u y) := by
  constructor
  · intro h u
    obtain ⟨v,rfl⟩ := (W U).surjective u
    rw [transfer_apply]
    have hall := TraceBridge.orbit_all (h v)
    filter_upwards [W_eval U (A v), W_eval U v, Measure.quasiMeasurePreserving_fst.ae hall]
      with y h1 h2 h3
    apply fiber_ext
    intro i
    rw [h1, row, h3 i.1 y.2 i.2]
    exact tsum_congr fun j => by rw [h2]
  · intro h u
    have he := h (W U u)
    rw [transfer_apply] at he
    apply orbit_of_all
    filter_upwards [base_all (W_eval U (A u)), base_all (W_eval U u), base_all he]
      with x h1 h2 h3
    intro t r i
    calc
      _ = slice (W U (A u)) (x,r) (t,i) := (h1 r (t,i)).symm
      _ = _ := by
        rw [h3, row]
        exact tsum_congr fun j => by rw [h2]

def dual (y : D × Γ) : RealMat d := beta y.2⁻¹ y.1.val

lemma dual_data (hD : Domain Γ D) :
    MeasurableEmbedding (dual (D := D) (Γ := Γ)) ∧
      MeasurePreserving (dual (D := D) (Γ := Γ)) (base D Γ) volume := by
  obtain ⟨e,he,hp⟩ := hD.2.2.2.2
  letI : MeasurableInv Γ := ⟨measurable_of_countable _⟩
  let q : D × Γ ≃ᵐ D × Γ :=
    { toFun := fun y => (y.1,y.2⁻¹)
      invFun := fun y => (y.1,y.2⁻¹)
      left_inv := by intro y; simp
      right_inv := by intro y; simp
      measurable_toFun := measurable_fst.prodMk measurable_snd.inv
      measurable_invFun := measurable_fst.prodMk measurable_snd.inv }
  have hq : MeasurePreserving q (base D Γ) (base D Γ) :=
    (MeasurePreserving.id _).prod (Measure.measurePreserving_inv _)
  have hx : MeasurableSet (X d) := measurableSet_det_ne d
  have hm : MeasurePreserving ((↑) : X d → V d) (onSet (X d)) (volume : Measure (RealMat d)) := by
    refine ⟨measurable_subtypeVal, ?_⟩
    unfold onSet
    rw [dx_eq, map_comap_subtypeVal hx]
    exact Measure.restrict_eq_self_of_ae_mem (ae_det_ne_zero d)
  have h : (dual (D := D) (Γ := Γ)) = ((↑) : X d → V d) ∘ e ∘ q :=
    funext fun y => (he y.1 y.2⁻¹).symm
  rw [h]
  exact ⟨(MeasurableEmbedding.subtypeVal hx).comp
    (e.measurableEmbedding.comp q.measurableEmbedding), hm.comp (hp.comp hq)⟩

def modulate (hD : Domain Γ D) (k : ℕ) (v : RealMat d) : EndSec (base D Γ) Γ k :=
  boundedMulOp (fun z : (D × Γ) × I Γ k => matChar v (dual z.1))
    ((matChar_cont v).measurable.comp ((dual_data hD).1.measurable.comp measurable_fst))
    (fun z => (matChar_norm v (dual z.1)).le)

lemma modulate_eval (hD : Domain Γ D) (v : RealMat d) (u : Room D Γ k) :
    ∀ᵐ y ∂base D Γ, slice (modulate hD k v u) y = matChar v (dual y) • slice u y := by
  have h := boundedMulOp_ae (fun z : (D × Γ) × I Γ k => matChar v (dual z.1))
    ((matChar_cont v).measurable.comp ((dual_data hD).1.measurable.comp measurable_fst))
    (fun z => (matChar_norm v (dual z.1)).le) u
  filter_upwards [slice_eval (modulate hD k v u), slice_eval u, sec_all h] with y h1 h2 h3
  exact fiber_ext fun i => by rw [h1, eval_smul, h2]; exact h3 i

section CharacterLocality
attribute [local irreducible] dual
set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 4500000 in
set_option diagnostics true in
/-- The characters are indexed by the full matrix frequency variable.
    The set projection is pulled back across the conull embedding. -/
lemma local_of_chars (hD : Domain Γ D) (T : EndSec (base D Γ) Γ k)
    (hT : ∀ v, T.comp (modulate hD k v) = (modulate hD k v).comp T) : Local T := by
  trace "dual: before geometry"
  let e : (D × Γ) × I Γ k → RealMat d × I Γ k := Prod.map dual id
  have he : MeasurableEmbedding e := (dual_data hD).1.prodMap .id
  have hp : MeasurePreserving e ((base D Γ).prod Measure.count) (volume.prod Measure.count) :=
    (dual_data hD).2.prod (MeasurePreserving.id _)
  let Q : FreqH d (I Γ k) ≃ₗᵢ[ℂ] Room D Γ k := lpPullbackEmbedding e he hp
  let B : FreqH d (I Γ k) →L[ℂ] FreqH d (I Γ k) := Q.symm.conjStarAlgEquiv T
  have hQ (u : FreqH d (I Γ k)) : Q (B u) = T (Q u) :=
    Q.apply_symm_apply _
  have hdi (b : RealMat d → ℂ) (hb : Measurable b) :
      Measurable (fun z : (D × Γ) × I Γ k => b (dual z.1)) :=
    hb.comp ((dual_data hD).1.measurable.comp measurable_fst)
  trace "dual: before diag"
  have diag (b : RealMat d → ℂ) (hb : Measurable b) {C : ℝ} (hC : ∀ x, ‖b x‖ ≤ C)
      (u : FreqH d (I Γ k)) :
      Q (freqDiagonal b hb hC u) =
        boundedMulOp (fun z => b (dual z.1))
          (hdi b hb) (fun z : (D × Γ) × I Γ k => hC (dual z.1)) (Q u) := by
    apply Lp.ext
    filter_upwards [lpPullbackEmbedding_ae e he hp (freqDiagonal b hb hC u),
      hp.quasiMeasurePreserving.ae (freqDiagonal_ae b hb hC u),
      lpPullbackEmbedding_ae e he hp u,
      boundedMulOp_ae (fun z : (D × Γ) × I Γ k => b (dual z.1))
        (hdi b hb) (fun z : (D × Γ) × I Γ k => hC (dual z.1)) (Q u)]
      with z h1 h2 h3 h4
    exact h1.trans (h2.trans ((congrArg (b (dual z.1) * ·) h3.symm).trans h4.symm))
  trace "dual: before chars"
  have hc (v : RealMat d) : B.comp (freqCharOp v) = (freqCharOp v).comp B := by
    have hd (u : FreqH d (I Γ k)) : Q (freqCharOp v u) = modulate hD k v (Q u) :=
      diag (matChar v) (matChar_cont v).measurable (fun x => (matChar_norm v x).le) u
    apply ContinuousLinearMap.ext
    intro u
    apply Q.injective
    change Q (B (freqCharOp v u)) = Q (freqCharOp v (B u))
    rw [hQ, hd, hd, hQ]
    exact DFunLike.congr_fun (hT v) (Q u)
  trace "dual: before mask"
  intro S hS
  let b := maskFun (dual '' S)
  have hb : Measurable b := maskFun_meas ((dual_data hD).1.measurableSet_image.mpr hS)
  have hb' := maskFun_bound (dual '' S)
  trace "dual: before hdiag"
  have hdiag (u : FreqH d (I Γ k)) : Q (freqDiagonal b hb hb' u) = mask (base D Γ) Γ k S hS (Q u) := by
    rw [diag]
    apply Lp.ext
    have h := boundedMulOp_ae (fun z : (D × Γ) × I Γ k => b (dual z.1))
      (hdi b hb) (fun z : (D × Γ) × I Γ k => hb' (dual z.1)) (Q u)
    have h' := boundedMulOp_ae (maskFun S ∘ Prod.fst) ((maskFun_meas hS).comp measurable_fst)
      (fun z => maskFun_bound S z.1) (Q u)
    filter_upwards [h,h'] with z hz hz'
    have hm : b (dual z.1) = maskFun S z.1 :=
      if_congr (dual_data hD).1.injective.mem_set_image rfl rfl
    exact hz.trans ((congrArg (· * Q u z) hm).trans hz'.symm)
  trace "dual: before transfer"
  have hB := characters_generate_diagonals B hc b hb hb'
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨a,rfl⟩ := Q.surjective u
  have h := congrArg Q (DFunLike.congr_fun hB a)
  change Q (B (freqDiagonal b hb hb' a)) = Q (freqDiagonal b hb hb' (B a)) at h
  rw [hQ, hdiag, hdiag, hQ] at h
  exact h

end CharacterLocality

/-- The multiplicity coordinate, before any invariance is imposed. -/
def move (δ : Γ) (y : D × Γ) := (y.1, y.2 * δ)

lemma move_pres (δ : Γ) :
    MeasurePreserving (move δ) (base D Γ) (base D Γ) := by
  letI : MeasurableMul Γ :=
    ⟨fun _ => measurable_of_countable _, fun _ => measurable_of_countable _⟩
  exact (MeasurePreserving.id _).prod (measurePreserving_mul_right Measure.count δ)

def shift (D : Set (V d)) [SigmaFinite (onSet D)] (k : ℕ) (δ : Γ) : EndSec (base D Γ) Γ k :=
  (Lp.compMeasurePreservingₗᵢ ℂ (Prod.map (move δ) id)
    ((move_pres (D := D) δ).prod (MeasurePreserving.id Measure.count))).toContinuousLinearMap

lemma shift_eval (δ : Γ) (u : Room D Γ k) :
    ∀ᵐ y ∂base D Γ, slice (shift D k δ u) y = slice u (move δ y) := by
  have h := Lp.coeFn_compMeasurePreserving u
    ((move_pres (D := D) δ).prod (MeasurePreserving.id (Measure.count : Measure (I Γ k))))
  filter_upwards [slice_eval (shift D k δ u), (move_pres δ).quasiMeasurePreserving.ae
    (slice_eval u), sec_all h] with y h1 h2 h3
  exact fiber_ext fun i => by rw [h1, h2]; exact h3 i

def act (hD : Domain Γ D) (k : ℕ) (g : G Γ) : EndSec (base D Γ) Γ k :=
  (modulate hD k (-g.1)).comp (shift D k g.2)

lemma act_eval (hD : Domain Γ D) (g : G Γ) (u : Room D Γ k) :
    ∀ᵐ y ∂base D Γ, slice (act hD k g u) y =
      matChar (-g.1) (dual y) • slice u (move g.2 y) := by
  filter_upwards [modulate_eval hD (-g.1) (shift D k g.2 u), shift_eval g.2 u] with y hy h
  exact hy.trans (congrArg (matChar (-g.1) (dual y) • ·) h)

def right (k : ℕ) (g : G Γ) : Op (haar Γ) k :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (TraceBridge.amp_right g)).toContinuousLinearMap

lemma right_eval (g : G Γ) (u : Hilbert (haar Γ) k) :
    ∀ᵐ z ∂ampMeasure (haar Γ) k, right k g u z = u (mulG z.1 g,z.2) :=
  Lp.coeFn_compMeasurePreserving u (TraceBridge.amp_right g)

lemma vn_right (A : Op (haar Γ) k) :
    InVN (ambient Γ) A ↔ ∀ (g : G Γ) u, A (right k g u) = right k g (A u) := by
  constructor
  · intro h g u
    apply Lp.ext
    filter_upwards [h g u _ (right_eval g u), right_eval g (A u)] with z h1 h2
    exact h1.trans h2.symm
  · intro h g u v hv
    have he : v = right k g u := by
      apply Lp.ext
      filter_upwards [hv, right_eval g u] with z h1 h2
      exact h1.trans h2.symm
    rw [he]
    change ∀ᵐ z ∂ampMeasure (haar Γ) k, A (right k g u) z = A u (mulG z.1 g,z.2)
    rw [h g u]
    exact right_eval g (A u)

lemma scalar_transform (v ξ : V d) : character v ξ = matChar v ξ := by
  unfold character matChar matPairing
  congr 1
  push_cast
  ring

lemma dual_char (w : V d) (x : D) (t r : Γ) :
    matChar (matrixAction Γ.subtype (t * r) (-w)) (beta t x.val) =
      matChar (-w) (dual (x,r)) := by
  have he : realDualAct Γ.subtype (t * r)⁻¹ (realDualAct Γ.subtype t x.val) =
      realDualAct Γ.subtype r⁻¹ x.val := by
    rw [← realDualAct_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have hp : matPairing (matrixAction Γ.subtype (t * r) (-w)) (beta t x.val) =
      matPairing (-w) (dual (x,r)) := by
    unfold matrixAction
    refine (matPairing_alphaAct_betaAct ((Γ.subtype) (t * r)) (-w) (beta t x.val)).trans ?_
    change matPairing (-w) (betaAct (Γ.subtype (t * r))⁻¹ (beta t x.val)) = _
    rw [← map_inv]
    exact congrArg (matPairing (-w)) he
  unfold matChar
  rw [hp]

lemma translated_integral (f : V d → ℂ) (w : V d) (x : D) (t r : Γ) :
    (∫ v, character v (beta t x.val) * f (v + (show V d from matrixAction Γ.subtype (t * r) w)) ∂dx d) =
      matChar (-w) (dual (x,r)) * (∫ v, character v (beta t x.val) * f v ∂dx d) := by
  let b := matrixAction Γ.subtype (t * r) (-w)
  have hn : b = -matrixAction Γ.subtype (t * r) w := by
    change ((t * r).val : V d) * (-w) = -(((t * r).val : V d) * w)
    rw [Matrix.mul_neg]
  have ha (v : V d) :
      (affineMat Γ.subtype b 1).symm v = v + (show V d from matrixAction Γ.subtype (t * r) w) := by
    change matrixAction Γ.subtype (1 : Γ)⁻¹ (v - (show V d from b)) = _
    rw [inv_one, matrixAction_one, hn, sub_neg_eq_add]
  have h := actual_fourier_affine Γ.subtype f b (beta t x.val) 1
  have he : realDualAct Γ.subtype (1 : Γ)⁻¹ (beta t x.val) = beta t x.val := by
    rw [inv_one]
    exact betaAct_one _
  rw [he] at h
  rw [dx_eq, ← dual_char w x t r]
  simp_rw [scalar_transform, ← ha]
  exact h

def rightHomeo (g : G Γ) (k : ℕ) : (G Γ × Fin k) ≃ₜ (G Γ × Fin k) :=
  let e := actualGHomeo Γ.subtype
  ((e.symm.trans (Homeomorph.mulRight (e.symm g))).trans e).prodCongr (Homeomorph.refl _)

lemma fourier_core {U : OrbitUnitary Γ D k} (hU : FourierCoordinates U)
    (u : Hilbert (haar Γ) k) (f : G Γ × Fin k → ℂ)
    (hf : Continuous f) (hc : HasCompactSupport f)
    (he : (u : G Γ × Fin k → ℂ) =ᵐ[ampMeasure (haar Γ) k] f) :
    ∀ᵐ y ∂base D Γ, ∀ i : I Γ k,
      slice (W U u) y i = ∫ v, character v (beta i.1 y.1.val) *
        f ((v,i.1 * y.2),i.2) ∂dx d := by
  have h := TraceBridge.orbit_all (hU u f hf hc he)
  filter_upwards [W_eval U u, Measure.quasiMeasurePreserving_fst.ae h] with y hy h'
  exact fun i => (hy i).trans (h' i.1 y.2 i.2)

lemma core_covariance (hD : Domain Γ D) {U : OrbitUnitary Γ D k} (hU : FourierCoordinates U)
    (g : G Γ) (u : Hilbert (haar Γ) k) (f : G Γ × Fin k → ℂ)
    (hf : Continuous f) (hc : HasCompactSupport f)
    (he : (u : G Γ × Fin k → ℂ) =ᵐ[ampMeasure (haar Γ) k] f) :
    W U (right k g u) = act hD k g (W U u) := by
  let e := rightHomeo g k
  have hc' : HasCompactSupport (f ∘ e) := by
    apply HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image e.symm.continuous)
    intro z hz
    exact ⟨e z, subset_tsupport f hz, e.symm_apply_apply _⟩
  have he' : (right k g u : G Γ × Fin k → ℂ) =ᵐ[ampMeasure (haar Γ) k] f ∘ e := by
    filter_upwards [right_eval g u, (TraceBridge.amp_right g).quasiMeasurePreserving.ae he]
      with z h1 h2
    exact h1.trans h2
  apply sec_ext
  filter_upwards [fourier_core hU (right k g u) _ (hf.comp e.continuous) hc' he',
    (move_pres g.2).quasiMeasurePreserving.ae (fourier_core hU u _ hf hc he),
    act_eval hD g (W U u)] with y h1 h2 h3
  rw [h3]
  apply fiber_ext
  intro i
  rw [h1, eval_smul, h2]
  change (∫ v, character v (beta i.1 y.1.val) *
    f ((v + (show V d from matrixAction Γ.subtype (i.1 * y.2) g.1), (i.1 * y.2) * g.2), i.2) ∂dx d) =
    matChar (-g.1) (dual y) * (∫ v, character v (beta i.1 y.1.val) *
      f ((v,i.1 * (y.2 * g.2)),i.2) ∂dx d)
  simp_rw [← mul_assoc i.1 y.2 g.2]
  exact translated_integral (fun v => f ((v,(i.1 * y.2) * g.2),i.2)) g.1 y.1 i.1 y.2

theorem covariance (hD : Domain Γ D) {U : OrbitUnitary Γ D k} (hU : FourierCoordinates U)
    (g : G Γ) (u : Hilbert (haar Γ) k) :
    W U (right k g u) = act hD k g (W U u) := by
  letI : SecondCountableTopology Γ := DiscreteTopology.secondCountableTopology_of_countable
  letI : IsLocallyFiniteMeasure (Measure.count : Measure Γ) :=
    ⟨fun x => ⟨{x}, (isOpen_discrete _).mem_nhds (mem_singleton_self x), by simp⟩⟩
  letI : IsLocallyFiniteMeasure (Measure.count : Measure (Fin k)) :=
    ⟨fun x => ⟨{x}, (isOpen_discrete _).mem_nhds (mem_singleton_self x), by simp⟩⟩
  letI : IsLocallyFiniteMeasure (volume : Measure (RealMat d)) := inferInstance
  letI : IsLocallyFiniteMeasure (ampMeasure (haar Γ) k) := by
    unfold ampMeasure haar
    rw [dx_eq]
    have hLocal : IsLocallyFiniteMeasure
      (((volume : Measure (RealMat d)).prod (Measure.count : Measure Γ)).prod (Measure.count : Measure (Fin k))) := inferInstance
    exact hLocal
  have hd := Lp.dense_hasCompactSupport_continuous (μ := ampMeasure (haar Γ) k) (E := ℂ)
    (by norm_num : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞))
  have hcl : IsClosed {v : Hilbert (haar Γ) k | W U (right k g v) = act hD k g (W U v)} :=
    isClosed_eq ((W U).continuous.comp (right k g).continuous)
      ((act hD k g).continuous.comp (W U).continuous)
  refine closure_minimal ?_ hcl (hd u)
  rintro v ⟨f,he,hc,hf⟩
  exact core_covariance hD hU g v f hf hc he

lemma vn_iff (hD : Domain Γ D) {U : OrbitUnitary Γ D k} (hU : FourierCoordinates U)
    (A : Op (haar Γ) k) :
    InVN (ambient Γ) A ↔ ∀ (g : G Γ) u,
      transfer U A (act hD k g u) = act hD k g (transfer U A u) := by
  rw [vn_right]
  constructor
  · intro h g u
    obtain ⟨v,rfl⟩ := (W U).surjective u
    rw [← covariance hD hU, transfer_apply, transfer_apply, h, covariance hD hU]
  · intro h g u
    apply (W U).injective
    rw [← transfer_apply, covariance hD hU, h, transfer_apply, covariance hD hU]

lemma act_vector (hD : Domain Γ D) (k : ℕ) (v : RealMat d) :
    act hD k (-v,1) = modulate hD k v := by
  apply ContinuousLinearMap.ext
  intro u
  apply sec_ext
  filter_upwards [act_eval hD (-v,1) u, modulate_eval hD v u] with y h₁ h₂
  rw [h₁,h₂]
  simp [move]

lemma act_group (hD : Domain Γ D) (k : ℕ) (δ : Γ) :
    act hD k (0,δ) = shift D k δ := by
  apply ContinuousLinearMap.ext
  intro u
  apply sec_ext
  filter_upwards [act_eval hD (0,δ) u, shift_eval δ u] with y h₁ h₂
  rw [h₁, h₂]
  simp [matChar, matPairing]

/-- Every represented operator commutes with the right action. This direction
    needs no separate measurability or boundedness of the representing map. -/
theorem vn_of_represents (hD : Domain Γ D) {U : OrbitUnitary Γ D k}
    (hU : FourierCoordinates U) {A : Op (haar Γ) k} {F : D → FiberOp Γ k}
    (hr : Represents U A F) : InVN (ambient Γ) A := by
  have he := (represents_iff U A F).mp hr
  apply (vn_iff hD hU A).mpr
  intro g u
  apply sec_ext
  filter_upwards [he (act hD k g u), act_eval hD g u, act_eval hD g (transfer U A u),
    (move_pres g.2).quasiMeasurePreserving.ae (he u)] with y h1 h2 h3 h4
  rw [h1,h2,h3,h4,map_smul] <;> rfl

lemma base_entry {F : D × Γ → FiberOp Γ k} (hF : WField (base D Γ) F) :
    BoundedField D (fun x => F (x,1)) := by
  obtain ⟨C,hC⟩ := hF.2
  refine ⟨?_,C,(base_all hC).mono fun _ h => h 1⟩
  intro i j
  obtain ⟨a,ha,he⟩ := hF.1 i j
  exact ⟨fun x => a (x,1), ha.comp measurable_prodMk_right,
    (base_all he).mono fun _ h => h 1⟩

/-- Shifting a section tests the field along the entire multiplicity orbit.
    The exhaustion is in (x,r), and does not require D to have finite measure. -/
lemma descend {T : EndSec (base D Γ) Γ k} {F : D × Γ → FiberOp Γ k}
    (hr : ∀ u, ∀ᵐ y ∂base D Γ, slice (T u) y = F y (slice u y))
    (hc : ∀ δ u, T (shift D k δ u) = shift D k δ (T u)) :
    ∀ᵐ y ∂base D Γ, F y = F (y.1,1) := by
  have hs (δ : Γ) (u : Room D Γ k) :
      ∀ᵐ y ∂base D Γ, F (move δ y) (slice u (move δ y)) = F y (slice u (move δ y)) := by
    have h := hr (shift D k δ u)
    rw [hc] at h
    filter_upwards [h, shift_eval δ u, shift_eval δ (T u),
      (move_pres δ).quasiMeasurePreserving.ae (hr u)] with y h1 h2 h3 h4
    rwa [h3, h4, h2] at h1
  have he (r : Γ) (j : I Γ k) :
      ∀ᵐ x ∂onSet D, F (x,r) (unitVec j) = F (x,1) (unitVec j) := by
    have h (n : ℕ) : ∀ᵐ x ∂onSet D, (x,r) ∈ spanningSets (base D Γ) n →
        F (x,r) (unitVec j) = F (x,1) (unitVec j) := by
      obtain ⟨u,hu⟩ := constants (base D Γ) (unitVec j) n
      filter_upwards [base_all hu, base_all (hs r u)] with x hy hz
      intro hn
      have hr' : move r (x,1) = (x,r) := by simp [move]
      have hh := hz 1
      rwa [hr', hy r hn] at hh
    filter_upwards [ae_all_iff.mpr h] with x hx
    exact hx _ (mem_spanningSetsIndex (base D Γ) (x,r))
  have ha : ∀ᵐ x ∂onSet D, ∀ r : Γ, ∀ j : I Γ k,
      F (x,r) (unitVec j) = F (x,1) (unitVec j) :=
    ae_all_iff.mpr fun r => ae_all_iff.mpr fun j => he r j
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha] with y hy
  exact entries_ext fun i j => congrArg (fun v : E Γ k => v i) (hy y.2 j)

theorem represents_of_vn (hD : Domain Γ D) {U : OrbitUnitary Γ D k}
    (hU : FourierCoordinates U) {A : Op (haar Γ) k} (ha : InVN (ambient Γ) A) :
    ∃ F : D → FiberOp Γ k, BoundedField D F ∧ Represents U A F := by
  have hc := (vn_iff hD hU A).mp ha
  have hl : Local (transfer U A) := by
    apply local_of_chars hD
    intro v
    apply ContinuousLinearMap.ext
    intro u
    change transfer U A (modulate hD k v u) = modulate hD k v (transfer U A u)
    simpa only [act_vector] using hc (-v,1) u
  obtain ⟨F,hF,hr⟩ := extract hl
  have hd := descend hr (fun δ u => by simpa only [act_group] using hc (0,δ) u)
  refine ⟨fun x => F (x,1),base_entry hF,(represents_iff _ _ _).mpr ?_⟩
  intro u
  filter_upwards [hr u,hd] with y h1 h2
  rw [h1,h2]

theorem realize_vn (hD : Domain Γ D) {U : OrbitUnitary Γ D k} (hU : FourierCoordinates U)
    {F : D → FiberOp Γ k} (hF : BoundedField D F) :
    ∃ A : Op (haar Γ) k, InVN (ambient Γ) A ∧ Represents U A F := by
  have hf : WField (base D Γ) (fun y => F y.1) := by
    obtain ⟨C,hC⟩ := hF.2
    refine ⟨fun i j => ?_,C,Measure.quasiMeasurePreserving_fst.ae hC⟩
    exact (hF.1 i j).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  obtain ⟨T,hT⟩ := realize hf
  let A := (W U).conjStarAlgEquiv.symm T
  have ha : transfer U A = T := (W U).conjStarAlgEquiv.apply_symm_apply T
  have hr : Represents U A F := by
    rw [represents_iff, ha]
    exact hT
  exact ⟨A, vn_of_represents hD hU hr, hr⟩

/-- No ambiguity on measurable representatives: uniqueness of the field
    is only asserted up to an onSet D null set. -/
theorem field_unique {U : OrbitUnitary Γ D k} {A : Op (haar Γ) k}
    {F J : D → FiberOp Γ k} (hf : Represents U A F) (hj : Represents U A J) :
    F =ᵐ[onSet D] J := by
  have he (i j : I Γ k) : ∀ᵐ x ∂onSet D, entry (F x) i j = entry (J x) i j := by
    have h (n : ℕ) : ∀ᵐ x ∂onSet D, x ∈ spanningSets (onSet D) n →
        entry (F x) i j = entry (J x) i j := by
      obtain ⟨u,hu⟩ := TraceBridge.localized_vector U j n
      filter_upwards [hu, TraceBridge.recover hf i j u, TraceBridge.recover hj i j u]
        with x hx h1 h2
      exact fun hn => (h1 (hx hn)).symm.trans (h2 (hx hn))
    exact (ae_all_iff.mpr h).mono fun x hx => hx _ (mem_spanningSetsIndex (onSet D) x)
  exact (ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => he i j).mono fun _ h => entries_ext h

theorem operator_unique {U : OrbitUnitary Γ D k} {A B : Op (haar Γ) k}
    {F : D → FiberOp Γ k} (ha : Represents U A F) (hb : Represents U B F) : A = B := by
  apply ContinuousLinearMap.ext
  intro u
  apply U.injective
  apply Lp.ext
  filter_upwards [ha u,hb u] with z h1 h2
  exact h1.trans h2.symm

end ModelBridge

/-- The two bounded-operator clauses of TraceModel for the same Fourier
    coordinates, including realization of every bounded weakly measurable field. -/
theorem bounded_correspondence {Γ : Subgroup (SL d)} {D : Set (V d)}
    (hdisc : DiscreteTopology Γ) (hD : Domain Γ D) {k : ℕ}
    {U : OrbitUnitary Γ D k} (hU : FourierCoordinates U) :
    (∀ A : Op (haar Γ) k, InVN (ambient Γ) A ↔
      ∃ F : D → FiberOp Γ k, BoundedField D F ∧ Represents U A F) ∧
    (∀ F : D → FiberOp Γ k, BoundedField D F →
      ∃ A : Op (haar Γ) k, InVN (ambient Γ) A ∧ Represents U A F) := by
  letI : DiscreteTopology Γ := hdisc
  letI : BorelSpace (SL d) := ⟨rfl⟩
  letI : Countable Γ := subgroupCountable_of_discrete Γ
  letI : SigmaFinite (onSet D) := hD.2.2.2.1
  refine ⟨fun A => ⟨ModelBridge.represents_of_vn hD hU, ?_⟩,
    fun _ hF => ModelBridge.realize_vn hD hU hF⟩
  rintro ⟨F,_,hr⟩
  exact ModelBridge.vn_of_represents hD hU hr

/-- A single unitary implements the bounded correspondence at this matrix level. -/
theorem bounded_model_exists {Γ : Subgroup (SL d)} {D : Set (V d)}
    (hdisc : DiscreteTopology Γ) (hD : Domain Γ D) (k : ℕ) (hk : 1 ≤ k) :
    ∃ U : OrbitUnitary Γ D k, FourierCoordinates U ∧
      (∀ A : Op (haar Γ) k, InVN (ambient Γ) A ↔
        ∃ F : D → FiberOp Γ k, BoundedField D F ∧ Represents U A F) ∧
      (∀ F : D → FiberOp Γ k, BoundedField D F →
        ∃ A : Op (haar Γ) k, InVN (ambient Γ) A ∧ Represents U A F) := by
  obtain ⟨U,hU⟩ := fourier_coordinates_exists hdisc hD k hk
  exact ⟨U,hU,bounded_correspondence hdisc hD hU⟩

/- Insert inside PalomarR407. The scalar Fourier transform is the one in
   R407.ActualFourierMat and R493.FourierCore. -/

end PalomarR407
