module

public import Mathlib
public import R411.MainTheorems

/-! ## R411.ActualDirectional -/

@[expose] public section

/-! Genuine Euclidean directional operators and physical/frequency measure bounds.
No scalar stand-in for the all-radius operator or the Fourier-support energy. -/
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Classical RealInnerProductSpace SchwartzMap

noncomputable section

abbrev DVec (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev DInput (n : ℕ) := DVec n → ℂ

/-- The actual centered line average, with the genuine Lebesgue integral. -/
def actualLineAverage {n : ℕ} (v : DVec n) (r : ℝ) (f : DInput n) (x : DVec n) : ℝ≥0∞ :=
  ENNReal.ofReal (1/(2*r)) * ∫⁻ t : ℝ in Icc (-r) r, ‖f (x-t • v)‖ₑ

/-- All positive real radii, not dyadic or a finite list. -/
def actualLineMax {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ // 0 < r}, actualLineAverage v r f x

def actualHilbertTrunc {n : ℕ} (v : DVec n) (r : ℝ) (f : DInput n) (x : DVec n) : ℂ :=
  ((Real.pi : ℂ)⁻¹) * ∫ t : ℝ in {t | r < |t|}, (t:ℂ)⁻¹ * f (x-t • v)

def HasActualHilbertPV {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n) (h : ℂ) : Prop :=
  Tendsto (fun r => actualHilbertTrunc v r f x) (nhdsWithin (0:ℝ) (Ioi 0)) (nhds h)

def actualHilbertPV {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n) : ℂ :=
  if h : ∃ z, HasActualHilbertPV v f x z then Classical.choose h else 0

def actualHilbertMaxTrunc {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ // 0 < r}, ‖actualHilbertTrunc v r f x‖ₑ

/-- A label type for all three line operators in paper Theorem 1.1. -/
inductive DirectionalKind
  | positive | Hilbert | HilbertStar
  deriving DecidableEq

def actualSingleOperator {n : ℕ} (kind : DirectionalKind) (v : DVec n)
    (f : DInput n) (x : DVec n) : ℝ≥0∞ :=
  match kind with
  | .positive => actualLineMax v f x
  | .Hilbert => ‖actualHilbertPV v f x‖ₑ
  | .HilbertStar => actualHilbertMaxTrunc v f x

def actualFiniteMax {n : ℕ} (kind : DirectionalKind) (V : Finset (DVec n))
    (f : DInput n) (x : DVec n) : ℝ≥0∞ :=
  ⨆ v : {v // v ∈ V}, actualSingleOperator kind v f x

/-- Actual strong functional of an extended nonnegative output; infinity is
retained rather than converted to zero. -/
def actualOutputLp {n : ℕ} (p : ℝ) (g : DVec n → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, g x ^ p) ^ (1/p)

def actualInputLp {n : ℕ} (p : ℝ) (f : DInput n) : ℝ≥0∞ :=
  actualOutputLp p (fun x => ‖f x‖ₑ)

/-- True weak (1,1) functional using the actual distribution function. -/
def actualWeakL1 {n : ℕ} (g : DVec n → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ a : {a : ℝ // 0 < a}, ENNReal.ofReal a * volume {x | ENNReal.ofReal a < g x}

def AdmissibleDirections {n : ℕ} (V : Finset (DVec n)) (N : ℕ) : Prop :=
  V.card ≤ N ∧ ∀ v ∈ V, v ≠ 0

/-- Actual expected strong and weak sharp N-cardinality theorem. The PV existence
clause is explicit, and not hidden in the totalized value of its defining limit. -/
def PaperLineTheorem : Prop :=
  ∀ n : ℕ, 3 ≤ n →
  (∀ v : DVec n, v ≠ 0 → ∀ f : DInput n, Measurable f → ∀ p : ℝ,
    1 ≤ p → p ≤ 2 → actualInputLp p f < ⊤ →
      ∀ᵐ x ∂(volume : Measure (DVec n)), ∃ h, HasActualHilbertPV v f x h) ∧
  (∀ k : DirectionalKind, ∀ p : ℝ, 1 < p → p ≤ 2 →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (∀ V : Finset (DVec n), AdmissibleDirections V N →
        ∀ f : DInput n, Measurable f → actualInputLp p f < ⊤ →
          actualOutputLp p (actualFiniteMax k V f) ≤
            ENNReal.ofReal (C * (N:ℝ)^(((n:ℝ)/p-1)/((n:ℝ)-1))) * actualInputLp p f) ∧
      (∃ V : Finset (DVec n), AdmissibleDirections V N ∧
        ∃ f : DInput n, Measurable f ∧ 0 < actualInputLp p f ∧ actualInputLp p f < ⊤ ∧
          ENNReal.ofReal (c * (N:ℝ)^(((n:ℝ)/p-1)/((n:ℝ)-1))) * actualInputLp p f ≤
            actualOutputLp p (actualFiniteMax k V f))) ∧
  (∀ k : DirectionalKind, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    (∀ V : Finset (DVec n), AdmissibleDirections V N →
      ∀ f : DInput n, Measurable f → actualInputLp 1 f < ⊤ →
        actualWeakL1 (actualFiniteMax k V f) ≤ ENNReal.ofReal (C*N) * actualInputLp 1 f) ∧
    (∃ V : Finset (DVec n), AdmissibleDirections V N ∧
      ∃ f : DInput n, Measurable f ∧ 0 < actualInputLp 1 f ∧ actualInputLp 1 f < ⊤ ∧
        ENNReal.ofReal (c*N) * actualInputLp 1 f ≤ actualWeakL1 (actualFiniteMax k V f)))

/-- The chosen principal value really is the actual limit whenever the latter exists. -/
lemma actualHilbertPV_has_limit {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n)
    (h : ∃ z, HasActualHilbertPV v f x z) : HasActualHilbertPV v f x (actualHilbertPV v f x) := by
  unfold actualHilbertPV
  rw [dif_pos h]
  exact Classical.choose_spec h

lemma actualLineAverage_measurable {n : ℕ} (v : DVec n) (r : ℝ) {f : DInput n}
    (hf : Measurable f) : Measurable (actualLineAverage v r f) := by
  have hm : Measurable (Function.uncurry (fun (x : DVec n) (t : ℝ) => ‖f (x-t • v)‖ₑ)) := by
    exact hf.enorm.comp (measurable_fst.sub (measurable_snd.smul measurable_const))
  exact measurable_const.mul hm.lintegral_prod_right

/-- Tonelli and actual translation invariance: every positive line average
preserves the L¹ mass of the absolute input exactly, at every positive radius. -/
theorem actualLineAverage_mass {n : ℕ} (v : DVec n) {r : ℝ} (hr : 0 < r)
    {f : DInput n} (hf : Measurable f) :
    ∫⁻ x, actualLineAverage v r f x = ∫⁻ x, ‖f x‖ₑ := by
  unfold actualLineAverage
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm : Measurable (Function.uncurry (fun (x : DVec n) (t : ℝ) => ‖f (x-t • v)‖ₑ)) :=
    hf.enorm.comp (measurable_fst.sub (measurable_snd.smul measurable_const))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have heq (t : ℝ) : ∫⁻ x : DVec n, ‖f (x-t • v)‖ₑ = ∫⁻ x : DVec n, ‖f x‖ₑ :=
    lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ) (t • v)
  simp_rw [heq]
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc, show r-(-r)=2*r by ring]
  rw [mul_comm, mul_assoc, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_one, one_div, ENNReal.mul_inv_cancel (by positivity) ENNReal.ofReal_ne_top,
    mul_one]

/-- Pointwise strict level sets of a finite supremum are the actual union,
hence the sharp cardinality factor N in the weak (1,1) union estimate. -/
theorem weak_finite_union_bound {n : ℕ} {ι : Type*} [Fintype ι]
    (g : ι → DVec n → ℝ≥0∞) {a : ℝ} (ha : 0 < a) (B : ℝ≥0∞)
    (h : ∀ i, ENNReal.ofReal a * volume {x | ENNReal.ofReal a < g i x} ≤ B) :
    ENNReal.ofReal a * volume {x | ENNReal.ofReal a < ⨆ i, g i x} ≤ Fintype.card ι • B := by
  classical
  have heq : {x | ENNReal.ofReal a < ⨆ i, g i x} =
      ⋃ i, {x | ENNReal.ofReal a < g i x} := by
    ext x
    simp only [Set.mem_setOf_eq, lt_iSup_iff, Set.mem_iUnion]
  rw [heq]
  calc ENNReal.ofReal a * volume (⋃ i, {x | ENNReal.ofReal a < g i x})
      ≤ ENNReal.ofReal a * ∑' i, volume {x | ENNReal.ofReal a < g i x} :=
          mul_le_mul_right (measure_iUnion_le _) _
    _ = ∑ i, ENNReal.ofReal a * volume {x | ENNReal.ofReal a < g i x} := by
      rw [← ENNReal.tsum_mul_left, tsum_fintype]
    _ ≤ ∑ _i : ι, B := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

/-- Actual frequency mask energy (square of the L² norm). -/
def spectralMass {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℂ) (s : Set X) : ℝ≥0∞ :=
  ∫⁻ x in s, ‖f x‖ₑ ^ 2 ∂μ

/-- Genuine measure-theoretic squared energy of finite overlapping spectral masks. -/
theorem spectralMass_sum_le {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) {f : X → ℂ} (hf : AEMeasurable f μ)
    (s : ι → Set X) (hs : ∀ i, MeasurableSet (s i)) (L : ℕ)
    (hcross : ∀ x, (Finset.univ.filter fun i => x ∈ s i).card ≤ L) :
    ∑ i, spectralMass μ f (s i) ≤ (L:ℝ≥0∞) * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  classical
  unfold spectralMass
  simp_rw [← lintegral_indicator (hs _)]
  rw [← lintegral_finsetSum' _ (fun i hi => (hf.enorm.pow_const 2).indicator (hs i)),
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top L)]
  apply lintegral_mono
  intro x
  have heq : (∑ i : ι, (s i).indicator (fun x => ‖f x‖ₑ ^ 2) x) =
      ((Finset.univ.filter fun i => x ∈ s i).card : ℝ≥0∞) * ‖f x‖ₑ ^ 2 := by
    simp only [Set.indicator_apply]
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul]
  change (∑ i : ι, (s i).indicator (fun x => ‖f x‖ₑ ^ 2) x) ≤ (L:ℝ≥0∞)*‖f x‖ₑ^2
  rw [heq]
  exact mul_le_mul_left (by exact_mod_cast hcross x) _


/-- Frequency support after the entire (not necessarily nested) path. -/
def spectralPathSet {X I : Type*} (P : I → Set X) : List I → Set X
  | [] => Set.univ
  | i :: is => P i ∩ spectralPathSet P is

lemma spectralPathSet_measurable {X I : Type*} [MeasurableSpace X] (P : I → Set X)
    (hP : ∀ i, MeasurableSet (P i)) (path : List I) :
    MeasurableSet (spectralPathSet P path) := by
  induction path with
  | nil => exact MeasurableSet.univ
  | cons i is ih => exact (hP i).inter ih

lemma spectralPathSet_subset {X I : Type*} (P : I → Set X) (path : List I) {i : I}
    (hi : i ∈ path) : spectralPathSet P path ⊆ P i := by
  induction path with
  | nil => simp at hi
  | cons a as ih =>
    rw [List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact Set.inter_subset_left
    · exact Set.inter_subset_right.trans (ih hi)

/-- The pointwise product of the actual spectral mask operators on the path. -/
def spectralPathAct {X I : Type*} (P : I → Set X) (f : X → ℂ) : List I → X → ℂ
  | [] => f
  | i :: is => (P i).indicator (spectralPathAct P f is)

lemma spectralPathAct_eq_indicator {X I : Type*} (P : I → Set X) (f : X → ℂ)
    (path : List I) :
    spectralPathAct P f path = (spectralPathSet P path).indicator f := by
  induction path with
  | nil => simp [spectralPathAct, spectralPathSet]
  | cons i is ih =>
    funext x
    simp only [spectralPathAct, spectralPathSet, ih, Set.indicator_apply, Set.mem_inter_iff]
    by_cases hi : x ∈ P i <;> by_cases hs : x ∈ spectralPathSet P is <;> simp [hi,hs]

/-- Actual complement residual equals the parent path set minus the child's
spectral mask, with no hidden nesting hypothesis. -/
lemma spectralResidual_eq_indicator {X I : Type*} (P : I → Set X) (f : X → ℂ)
    (path : List I) (i : I) :
    spectralPathAct P f path - (P i).indicator (spectralPathAct P f path) =
      (spectralPathSet P path \ P i).indicator f := by
  funext x
  simp only [Pi.sub_apply, spectralPathAct_eq_indicator, Set.indicator_apply, Set.mem_diff]
  by_cases hi : x ∈ P i <;> by_cases hs : x ∈ spectralPathSet P path <;> simp [hi,hs]

/-- Genuine L² mass of a masked input equals its restricted spectral integral. -/
lemma spectralMass_indicator {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℂ) {s : Set X} (hs : MeasurableSet s) :
    ∫⁻ x, ‖s.indicator f x‖ₑ ^ 2 ∂μ = spectralMass μ f s := by
  unfold spectralMass
  rw [← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s <;> simp [Set.indicator_apply,hx]

/-- Level energy estimate derived from actual path multiplication and actual
counting of crossings; the original scalar energy inequality is not assumed. -/
theorem actual_path_level_energy {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) {f : X → ℂ} (hf : AEMeasurable f μ)
    (P : I → Set X) (hP : ∀ i, MeasurableSet (P i))
    (path : I → List I) (hpath : ∀ i, i ∈ path i)
    (L : ℕ) (hcross : ∀ x, (Finset.univ.filter fun i => x ∈ P i).card ≤ L) :
    (∑ i : I, ∫⁻ x, ‖spectralPathAct P f (path i) x‖ₑ^2 ∂μ) ≤
      (L:ℝ≥0∞) * ∫⁻ x, ‖f x‖ₑ^2 ∂μ := by
  calc
    (∑ i : I, ∫⁻ x, ‖spectralPathAct P f (path i) x‖ₑ^2 ∂μ) =
      ∑ i : I, spectralMass μ f (spectralPathSet P (path i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [spectralPathAct_eq_indicator, spectralMass_indicator μ f (spectralPathSet_measurable P hP _)]
    _ ≤ ∑ i : I, spectralMass μ f (P i) :=
      Finset.sum_le_sum (fun i hi => lintegral_mono_set (spectralPathSet_subset P (path i) (hpath i)))
    _ ≤ _ := spectralMass_sum_le μ hf P hP L hcross


/-- The true residual energies on the edges leaving a level, with bounded
branching. This is paper (3.4) in genuine frequency variables. -/
theorem actual_edge_level_energy {X I J : Type*} [MeasurableSpace X] [Fintype I] [Fintype J]
    (μ : Measure X) {f : X → ℂ} (hf : AEMeasurable f μ)
    (P : I → Set X) (hP : ∀ i, MeasurableSet (P i))
    (path : I → List I) (hpath : ∀ i, i ∈ path i)
    (parent : J → I) (childMask : J → Set X)
    (hChild : ∀ j, MeasurableSet (childMask j))
    (L b : ℕ) (hcross : ∀ x, (Finset.univ.filter fun i => x ∈ P i).card ≤ L)
    (hbranch : ∀ i, (Finset.univ.filter fun j => parent j = i).card ≤ b) :
    (∑ j : J, ∫⁻ x, ‖spectralPathAct P f (path (parent j)) x -
        (childMask j).indicator (spectralPathAct P f (path (parent j))) x‖ₑ^2 ∂μ) ≤
      ((b*L : ℕ):ℝ≥0∞) * ∫⁻ x, ‖f x‖ₑ^2 ∂μ := by
  classical
  let M : I → ℝ≥0∞ := fun i => spectralMass μ f (spectralPathSet P (path i))
  have hedge (j : J) :
      (∫⁻ x, ‖spectralPathAct P f (path (parent j)) x -
        (childMask j).indicator (spectralPathAct P f (path (parent j))) x‖ₑ^2 ∂μ) ≤ M (parent j) := by
    have hEq : (fun x => spectralPathAct P f (path (parent j)) x -
        (childMask j).indicator (spectralPathAct P f (path (parent j))) x) =
      (spectralPathSet P (path (parent j)) \ childMask j).indicator f := by
      funext x
      simp only [spectralPathAct_eq_indicator, Set.indicator_apply, Set.mem_diff]
      by_cases h1 : x ∈ spectralPathSet P (path (parent j)) <;>
        by_cases h2 : x ∈ childMask j <;> simp [h1,h2]
    change (∫⁻ x, ‖(fun x => spectralPathAct P f (path (parent j)) x -
        (childMask j).indicator (spectralPathAct P f (path (parent j))) x) x‖ₑ^2 ∂μ) ≤ _
    rw [hEq,spectralMass_indicator μ f ((spectralPathSet_measurable P hP _).diff (hChild j))]
    exact lintegral_mono_set Set.diff_subset
  have hfiber : (∑ j : J, M (parent j)) =
      ∑ i : I, ((Finset.univ.filter fun j => parent j = i).card : ℝ≥0∞) * M i := by
    rw [← Finset.sum_fiberwise Finset.univ parent (fun j => M (parent j))]
    apply Finset.sum_congr rfl
    intro i hi
    calc (∑ j ∈ Finset.univ with parent j = i, M (parent j)) =
          ∑ j ∈ Finset.univ with parent j = i, M i := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [(Finset.mem_filter.mp hj).2]
      _ = _ := by simp [nsmul_eq_mul]
  have hmass : (∑ i : I, M i) ≤ (L:ℝ≥0∞) * ∫⁻ x, ‖f x‖ₑ^2 ∂μ := by
    calc (∑ i : I, M i) ≤ ∑ i : I, spectralMass μ f (P i) :=
        Finset.sum_le_sum (fun i hi => lintegral_mono_set (spectralPathSet_subset P (path i) (hpath i)))
      _ ≤ _ := spectralMass_sum_le μ hf P hP L hcross
  calc
    (∑ j : J, ∫⁻ x, ‖spectralPathAct P f (path (parent j)) x -
        (childMask j).indicator (spectralPathAct P f (path (parent j))) x‖ₑ^2 ∂μ)
      ≤ ∑ j : J, M (parent j) := Finset.sum_le_sum (fun j hj => hedge j)
    _ = _ := hfiber
    _ ≤ ∑ i : I, (b:ℝ≥0∞) * M i :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_left (by exact_mod_cast hbranch i) _)
    _ = (b:ℝ≥0∞) * ∑ i : I, M i := (Finset.mul_sum _ _ _).symm
    _ ≤ (b:ℝ≥0∞) * ((L:ℝ≥0∞) * ∫⁻ x, ‖f x‖ₑ^2 ∂μ) := mul_le_mul_right hmass _
    _ = _ := by rw [← mul_assoc, Nat.cast_mul]


/-- Real common Fourier chart, in the true Euclidean coordinate space. -/
def actualChartDirection {d : ℕ} (y : DVec d) : DVec (d+1) :=
  (WithLp.equiv 2 _).symm (Fin.cons 1 (fun j => y j))

/-- The affine evaluation is the actual dot product with the lifted direction. -/
def actualChartEval {d : ℕ} (ξ : DVec (d+1)) (y : DVec d) : ℝ :=
  ξ 0 + ∑ j : Fin d, ξ j.succ * y j

lemma actualChartEval_eq_inner {d : ℕ} (ξ : DVec (d+1)) (y : DVec d) :
    actualChartEval ξ y = inner ℝ ξ (actualChartDirection y) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  unfold actualChartEval actualChartDirection
  change _ = (Fin.cons (1 : ℝ) (fun j => y j) : Fin (d+1) → ℝ) ⬝ᵥ star ξ.ofLp
  simp [dotProduct, Fin.sum_univ_succ, mul_comm]

lemma actualChartEval_continuous_frequency {d : ℕ} (y : DVec d) :
    Continuous (fun ξ => actualChartEval ξ y) := by
  simp only [actualChartEval_eq_inner]
  fun_prop

lemma actualChartEval_continuous_point {d : ℕ} (ξ : DVec (d+1)) :
    Continuous (actualChartEval ξ) := by
  have hcoord (j : Fin d) : Continuous fun y : DVec d => y j :=
    (continuous_apply j).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous
  unfold actualChartEval
  have hsum : Continuous (fun y : DVec d => ∑ j : Fin d, ξ j.succ * y j) :=
    continuous_finsetSum _ (fun j hj => continuous_const.mul (hcoord j))
  exact continuous_const.add hsum

/-- The paper's literal strict-sign crossing mask, with actual cell interiors. -/
def actualCrossMask {d : ℕ} (C : Set (DVec d)) : Set (DVec (d+1)) :=
  {ξ | ∃ y ∈ interior C, ∃ z ∈ interior C, actualChartEval ξ y < 0 ∧ 0 < actualChartEval ξ z}

lemma actualCrossMask_open {d : ℕ} (C : Set (DVec d)) : IsOpen (actualCrossMask C) := by
  have he : actualCrossMask C =
      ⋃ y : interior C, ⋃ z : interior C,
        {ξ | actualChartEval ξ y < 0} ∩ {ξ | 0 < actualChartEval ξ z} := by
    ext ξ
    simp [actualCrossMask]
    aesop
  rw [he]
  apply isOpen_iUnion
  intro y
  apply isOpen_iUnion
  intro z
  exact (isOpen_lt (actualChartEval_continuous_frequency y.val) continuous_const).inter
    (isOpen_lt continuous_const (actualChartEval_continuous_frequency z.val))

/-- Boundary-assigned points with strictly opposite signs force a true
interior crossing, assuming only closure of the actual interior. -/
theorem actualCrossMask_of_opposite_boundary {d : ℕ} {C : Set (DVec d)} {ξ : DVec (d+1)}
    {y z : DVec d} (hy : y ∈ closure (interior C)) (hz : z ∈ closure (interior C))
    (hyneg : actualChartEval ξ y < 0) (hzpos : 0 < actualChartEval ξ z) :
    ξ ∈ actualCrossMask C := by
  let U := {q | actualChartEval ξ q < 0}
  let V := {q | 0 < actualChartEval ξ q}
  have hU : IsOpen U := isOpen_lt (actualChartEval_continuous_point ξ) continuous_const
  have hV : IsOpen V := isOpen_lt continuous_const (actualChartEval_continuous_point ξ)
  obtain ⟨a,haU,haI⟩ := mem_closure_iff.mp hy U hU hyneg
  obtain ⟨b,hbV,hbI⟩ := mem_closure_iff.mp hz V hV hzpos
  exact ⟨a,haI,b,hbI,haU,hbV⟩

def actualSignSymbol {d : ℕ} (ξ : DVec (d+1)) (y : DVec d) : ℂ :=
  -Complex.I * (if actualChartEval ξ y < 0 then -1 else if 0 < actualChartEval ξ y then 1 else 0)

/-- Exact pointwise sign-multiplier locality outside genuine crossing masks,
with the finite null-hyperplane exceptions stated explicitly. -/
theorem actualSignSymbol_eq_off_cross {d : ℕ} {C : Set (DVec d)} {ξ : DVec (d+1)}
    {y z : DVec d} (hy : y ∈ closure (interior C)) (hz : z ∈ closure (interior C))
    (hξ : ξ ∉ actualCrossMask C) (hy0 : actualChartEval ξ y ≠ 0)
    (hz0 : actualChartEval ξ z ≠ 0) :
    actualSignSymbol ξ y = actualSignSymbol ξ z := by
  unfold actualSignSymbol
  rcases lt_or_gt_of_ne hy0 with h1 | h1 <;> rcases lt_or_gt_of_ne hz0 with h2 | h2
  · simp [h1,h2]
  · exact (hξ (actualCrossMask_of_opposite_boundary hy hz h1 h2)).elim
  · exact (hξ (actualCrossMask_of_opposite_boundary hz hy h2 h1)).elim
  · simp [h1,h2,not_lt_of_ge h1.le,not_lt_of_ge h2.le]

/-- Actual radial test function, with true ball support. -/
def radialTest {n : ℕ} (δ : ℝ) : DInput n :=
  (Metric.ball (0 : DVec n) (3*δ)).indicator (fun _ => 1)

/-- Positive line lower-bound on the actual radial witness. For each x in the
annulus and each δ-close unit direction, the whole interval in the paper
lies in the test ball. -/
theorem actual_radial_positive_pointwise {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1/2)
    {x v : DVec n} (hx0 : 0 < ‖x‖) (hx1 : ‖x‖ ≤ 1/2)
    (hv : ‖v‖ = 1) (hnear : ‖v - (‖x‖)⁻¹ • x‖ ≤ δ) :
    ENNReal.ofReal δ ≤ actualLineMax v (radialTest δ) x := by
  have hbound : ∀ t ∈ Icc (‖x‖-δ) (‖x‖+δ), x-t • v ∈ Metric.ball 0 (3*δ) := by
    intro t ht
    have ht' : |t-‖x‖| ≤ δ := abs_le.mpr (by constructor <;> linarith [ht.1,ht.2])
    have hd := radial_lower_dist_le hx0 hx1 hnear ht' hv
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hsub : Icc (‖x‖-δ) (‖x‖+δ) ⊆ Icc (-1:ℝ) 1 := by
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hmass : ∫⁻ t : ℝ in Icc (‖x‖-δ) (‖x‖+δ), ‖radialTest δ (x-t • v)‖ₑ =
      ENNReal.ofReal (2*δ) := by
    calc
      (∫⁻ t : ℝ in Icc (‖x‖-δ) (‖x‖+δ), ‖radialTest δ (x-t • v)‖ₑ) =
        ∫⁻ _t : ℝ in Icc (‖x‖-δ) (‖x‖+δ), (1:ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        simp [radialTest, Set.indicator_of_mem (hbound t ht)]
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
          one_mul, show ‖x‖+δ-(‖x‖-δ)=2*δ by ring]
  have hmass' : ENNReal.ofReal (2*δ) ≤
      ∫⁻ t : ℝ in Icc (-1:ℝ) 1, ‖radialTest δ (x-t • v)‖ₑ := by
    rw [← hmass]
    exact lintegral_mono_set hsub
  have hle : ENNReal.ofReal δ ≤ actualLineAverage v 1 (radialTest δ) x := by
    unfold actualLineAverage
    calc ENNReal.ofReal δ = ENNReal.ofReal (1/(2*1)) * ENNReal.ofReal (2*δ) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring
      _ ≤ _ := by simpa using mul_le_mul_right hmass' (ENNReal.ofReal (1/(2*1)))
  exact hle.trans (le_iSup (fun r : {r : ℝ // 0<r} => actualLineAverage v r (radialTest δ) x) ⟨1,by norm_num⟩)


def actualChartFrequency {d : ℕ} (a : ℝ) (ζ : DVec d) : DVec (d+1) :=
  (WithLp.equiv 2 _).symm (Fin.cons a (fun j => ζ j))

lemma actualChartEval_frequency {d : ℕ} (a : ℝ) (ζ y : DVec d) :
    actualChartEval (actualChartFrequency a ζ) y = a + inner ℝ ζ y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [actualChartEval, actualChartFrequency, dotProduct, mul_comm]

/-- A hyperplane within half the radius of an interior ball necessarily
crosses the actual cell interior. The witnesses are explicit shifts in the
true Euclidean normal direction. -/
theorem actual_hyperplane_cross_of_distance {d : ℕ} {C : Set (DVec d)} {y ζ : DVec d}
    {a s : ℝ} (hs : 0 < s) (hζ : 0 < ‖ζ‖)
    (hball : Metric.ball y s ⊆ interior C)
    (hdist : |a + inner ℝ ζ y| / ‖ζ‖ ≤ s/2) :
    actualChartFrequency a ζ ∈ actualCrossMask C := by
  let q := (3*s/4)/‖ζ‖
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq : q*‖ζ‖ = 3*s/4 := by dsimp [q]; rw [div_mul_cancel₀ _ hζ.ne']
  have hnorm : ‖q • ζ‖ = 3*s/4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hq0,hq]
  have hminus : y-q • ζ ∈ Metric.ball y s := by
    rw [Metric.mem_ball, dist_eq_norm, show y-q • ζ-y = -(q • ζ) by abel, norm_neg, hnorm]
    linarith
  have hplus : y+q • ζ ∈ Metric.ball y s := by
    rw [Metric.mem_ball, dist_eq_norm, show y+q • ζ-y = q • ζ by abel, hnorm]
    linarith
  refine ⟨y-q • ζ,hball hminus,y+q • ζ,hball hplus,?_⟩
  rw [actualChartEval_frequency, actualChartEval_frequency]
  have habs := abs_le.mp ((div_le_iff₀ hζ).mp hdist)
  have hinner : inner ℝ ζ (q • ζ) = (3*s/4)*‖ζ‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,hq]
  rw [inner_sub_right,inner_add_right,hinner]
  constructor <;> nlinarith [mul_pos hs hζ]

/-- Coordinate norm in the old scalar module really is the Euclidean norm. -/
lemma eucNorm_eq_actual {d : ℕ} (ζ : DVec d) : eucNorm (fun i => ζ i) = ‖ζ‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold eucNorm normSq dotP
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Real.norm_eq_abs, sq_abs, pow_two]

/-- True high-cone localization to actual crossing masks, using the manuscript's
already checked coordinate high-cone inequality and actual interior ball. -/
theorem actual_highCone_cross {d : ℕ} {C : Set (DVec d)} {y ζ : DVec d}
    {a s δ : ℝ} (hy : ∀ i, |y i| ≤ 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδs : δ ≤ s) (hball : Metric.ball y s ⊆ interior C)
    (hunit : a^2+normSq (fun i => ζ i) = 1)
    (hcone : inHighCone (fun i => y i) δ (Fin.cons a (fun i => ζ i))) :
    actualChartFrequency a ζ ∈ actualCrossMask C := by
  have hζ := highCone_spatial_lower_bound hy hδ0 hδ1 hunit hcone
  rw [eucNorm_eq_actual ζ] at hζ
  have hζ0 : 0 < ‖ζ‖ := lt_of_lt_of_le (by
    have := one_le_coneR d
    positivity : 0 < 1 / (4*coneR d)) hζ
  have hd := highCone_hyperplane_dist_le hy hδs hδ0 hδ1 hunit hcone
  rw [eucNorm_eq_actual ζ] at hd
  have hdot : dotP (fun i => ζ i) (fun i => y i) = inner ℝ ζ y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotP,dotProduct,mul_comm]
  rw [hdot] at hd
  exact actual_hyperplane_cross_of_distance (lt_of_lt_of_le hδ0 hδs) hζ0 hball hd


/-- Actual Fourier bilinear duality, directly via Mathlib's Fubini theorem. -/
lemma actual_fourier_bilinear {n : ℕ} {f g : DInput n} (hf : Integrable f) (hg : Integrable g) :
    (∫ ξ, 𝓕 f ξ * g ξ) = ∫ x, f x * 𝓕 g x := by
  have he : (innerₗ (DVec n)).flip = innerₗ (DVec n) := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact real_inner_comm x y
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ (DVec n)) Real.continuous_fourierChar continuous_inner hf hg
  simpa [FourierTransform.fourier, Real.instFourierTransform,he,smul_eq_mul] using h

lemma actual_fourier_conj_inverse {n : ℕ} (g : DInput n) (x : DVec n) :
    𝓕 (fun ξ => star (g ξ)) x = star (𝓕⁻ g x) := by
  rw [Real.fourier_eq', Real.fourierInv_eq']
  change (∫ ξ, Complex.exp (↑(-2 * Real.pi * ⟪ξ,x⟫) * Complex.I) • star (g ξ)) =
    (starRingEnd ℂ) (∫ ξ, Complex.exp (↑(2 * Real.pi * ⟪ξ,x⟫) * Complex.I) • g ξ)
  rw [← integral_conj]
  congr 1
  funext ξ
  simp [smul_eq_mul, ← Complex.exp_conj, Complex.conj_I, map_ofNat]

/-- Parseval on the true Schwartz core, proved from actual Fubini and inversion. -/
theorem actual_schwartz_parseval {n : ℕ} (f : 𝓢(DVec n, ℂ)) :
    (∫ ξ, 𝓕 (⇑f) ξ * star (𝓕 (⇑f) ξ)) =
      ∫ x, f x * star (f x) := by
  let F : 𝓢(DVec n, ℂ) := SchwartzMap.fourierTransformCLM ℂ f
  have hF : Integrable (𝓕 (⇑f)) := F.integrable
  have hc : Integrable (fun x => star (𝓕 (⇑f) x)) :=
    (hF.norm).mono' (by exact (F.continuous.star).aestronglyMeasurable) (by filter_upwards; simp)
  rw [actual_fourier_bilinear f.integrable hc]
  congr 1
  funext x
  rw [actual_fourier_conj_inverse, Continuous.fourierInv_fourier_eq f.continuous f.integrable hF]

/-- The actual squared norm of Schwartz functions is integrable. -/
lemma actual_schwartz_norm_sq_integrable {n : ℕ} (f : 𝓢(DVec n, ℂ)) :
    Integrable (fun x => ‖f x‖^2) := by
  have hbd := SchwartzMap.norm_le_seminorm ℝ f
  apply (f.integrable.norm.const_mul ((SchwartzMap.seminorm ℝ 0 0) f)).mono'
    ((f.continuous.norm.pow 2).aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _)

/-- Actual Euclidean L² squared energy preservation on every Schwartz input.
This is not merely a stipulated unitary transform. -/
theorem actual_schwartz_energy {n : ℕ} (f : 𝓢(DVec n, ℂ)) :
    (∫⁻ ξ, ‖𝓕 (⇑f) ξ‖ₑ ^ 2) = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  let F : 𝓢(DVec n, ℂ) := SchwartzMap.fourierTransformCLM ℂ f
  have h1 := actual_schwartz_parseval f
  simp_rw [show ∀ z : ℂ, z * star z = ((‖z‖^2:ℝ):ℂ) by
    intro z; rw [Complex.ofReal_pow]; exact Complex.mul_conj' z] at h1
  have hr := congrArg Complex.re h1
  simp_rw [integral_complex_ofReal, Complex.ofReal_re] at hr
  have hE (g : 𝓢(DVec n, ℂ)) : (∫⁻ x, ‖g x‖ₑ ^ 2) =
      ENNReal.ofReal (∫ x, ‖g x‖^2) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg ‖g x‖)
      (actual_schwartz_norm_sq_integrable g).aestronglyMeasurable]
    have heq : (∫⁻ x, ENNReal.ofReal (‖g x‖^2)) = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
      apply lintegral_congr
      intro x
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [heq, ENNReal.ofReal_toReal]
    have hn := (hasFiniteIntegral_iff_enorm.mp (actual_schwartz_norm_sq_integrable g).2).ne
    have heq2 : (∫⁻ x, ‖(‖g x‖^2:ℝ)‖ₑ) = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
      apply lintegral_congr
      intro x
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rwa [heq2] at hn
  change (∫⁻ x, ‖F x‖ₑ ^ 2) = _
  change (∫ x, ‖F x‖^2) = _ at hr
  rw [hE F,hE f,hr]


/-- Smooth compactly supported functions, genuinely embedded in Schwartz space. -/
def actualSchwartzOfCompact {n : ℕ} (f : DInput n)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hcs : HasCompactSupport f) : 𝓢(DVec n, ℂ) where
  toFun := f
  smooth' := hf
  decay' k j := by
    let g : DVec n → ℝ := fun x => ‖x‖^k * ‖iteratedFDeriv ℝ j f x‖
    have hg : Continuous g :=
      (continuous_norm.pow k).mul ((hf.continuous_iteratedFDeriv (m := j) (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).norm)
    have hcs' : HasCompactSupport (iteratedFDeriv ℝ j f) := hcs.iteratedFDeriv j
    obtain ⟨C,hC⟩ := hcs'.isCompact.bddAbove_image hg.continuousOn
    refine ⟨max C 0,fun x => ?_⟩
    by_cases hx : x ∈ tsupport (iteratedFDeriv ℝ j f)
    · exact (hC ⟨x,hx,rfl⟩).trans (le_max_left _ _)
    · have hzero : iteratedFDeriv ℝ j f x = 0 :=
        Function.notMem_support.mp (fun hh => hx (subset_tsupport _ hh))
      simp [hzero]

abbrev ActualL2 (n : ℕ) := Lp ℂ 2 (volume : Measure (DVec n))

/-- True Schwartz approximation in L²: compact-support regularity followed by
smooth uniform approximation and a compactly supported cutoff. -/
theorem actualSchwartz_dense {n : ℕ} :
    DenseRange (fun f : 𝓢(DVec n, ℂ) => f.toLp 2 volume) := by
  rw [Metric.denseRange_iff]
  intro X ε hε
  have hε4 : 0 < ε/4 := by positivity
  obtain ⟨g,hgcs,hgdist,hgcont,hgmem⟩ := (Lp.memLp X).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤)
    (ENNReal.ofReal_ne_zero_iff.mpr hε4)
  obtain ⟨R,hR⟩ := hgcs.isCompact.isBounded.subset_closedBall (0 : DVec n)
  let R' := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hRsub : tsupport g ⊆ Metric.closedBall (0 : DVec n) R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let φ : ContDiffBump (0 : DVec n) := ⟨R',R'+1,hR',by linarith⟩
  let K := Metric.closedBall (0 : DVec n) (R'+1)
  let C : ℝ≥0∞ := (volume K) ^ (1/2:ℝ)
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ((isCompact_closedBall (0 : DVec n) (R'+1)).measure_ne_top)
  let η := ε/(4*(1+C.toReal))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨h,hhsmooth,hhnear⟩ := (hgcs.uniformContinuous_of_continuous hgcont).exists_contDiff_dist_le hη
  let h' : DInput n := fun x => φ x • h x
  have hh'smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) h' := φ.contDiff.smul hhsmooth
  have hh'cs : HasCompactSupport h' := φ.hasCompactSupport.smul_right
  let S := actualSchwartzOfCompact h' hh'smooth hh'cs
  have hS : (⇑S : DInput n) = h' := rfl
  have hbound : ∀ x, ‖h' x-g x‖ ≤ ‖K.indicator (fun _ => η) x‖ := by
    intro x
    have hfix : φ x • g x = g x := by
      by_cases hx : x ∈ Metric.closedBall (0:DVec n) R'
      · rw [φ.one_of_mem_closedBall hx,one_smul]
      · have hz : g x = 0 := Function.notMem_support.mp (fun hh => hx (hRsub (subset_tsupport _ hh)))
        simp [hz]
    have hhform : h' x-g x = φ x • (h x-g x) := by
      rw [smul_sub,hfix]
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx,Real.norm_eq_abs,abs_of_pos hη,hhform,norm_smul,
        Real.norm_eq_abs,abs_of_nonneg φ.nonneg]
      have hdiff : ‖h x-g x‖ ≤ η := by
        rw [← dist_eq_norm]
        exact (hhnear x).le
      exact (mul_le_mul_of_nonneg_right φ.le_one (norm_nonneg _)).trans (by simpa using hdiff)
    · have hx' : R'+1 ≤ dist x 0 := by
        exact le_of_lt (lt_of_not_ge (fun h => hx h))
      have hφ : φ x = 0 := φ.zero_of_le_dist hx'
      rw [Set.indicator_of_notMem hx,hhform,hφ,zero_smul,norm_zero,norm_zero]
  have hclose : eLpNorm (h' - g) 2 volume ≤ ENNReal.ofReal (ε/4) := by
    calc eLpNorm (h'-g) 2 volume ≤ eLpNorm (K.indicator (fun _ => η)) 2 volume :=
        eLpNorm_mono (hh'smooth.continuous.sub hgcont).aestronglyMeasurable hbound
      _ = ENNReal.ofReal η * C := by
        rw [eLpNorm_indicator_const (s := K) measurableSet_closedBall.nullMeasurableSet (by norm_num) (by norm_num)]
        simp [C,K,← ofReal_norm,Real.norm_eq_abs,abs_of_pos hη]
      _ ≤ ENNReal.ofReal (ε/4) := by
        rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul hη.le]
        apply ENNReal.ofReal_le_ofReal
        dsimp [η]
        have hden : 0 < 4*(1+C.toReal) := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        nlinarith [ENNReal.toReal_nonneg (a := C)]
  have hgLp : edist X (hgmem.toLp g) ≤ ENNReal.ofReal (ε/4) := by
    rw [← Lp.toLp_coeFn X (Lp.memLp X), Lp.edist_toLp_toLp]
    exact hgdist
  have hSLp : edist (S.toLp 2 volume) (hgmem.toLp g) ≤ ENNReal.ofReal (ε/4) := by
    rw [S.toLp_of_ne_zero (by norm_num : (2:ℝ≥0∞) ≠ 0), Lp.edist_toLp_toLp,hS]
    exact hclose
  refine ⟨S,?_⟩
  have hlt : edist X (S.toLp 2 volume) < ENNReal.ofReal ε := calc
    edist X (S.toLp 2 volume) ≤ edist X (hgmem.toLp g) + edist (hgmem.toLp g) (S.toLp 2 volume) :=
      edist_triangle _ _ _
    _ ≤ ENNReal.ofReal (ε/4)+ENNReal.ofReal (ε/4) := add_le_add hgLp (by simpa [edist_comm] using hSLp)
    _ < ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add hε4.le hε4.le, ENNReal.ofReal_lt_ofReal_iff hε]
      linarith
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at hlt
  exact hlt


/-- The actual Schwartz L² embedding and its range. -/
def schwartzEmbed (n : ℕ) : 𝓢(DVec n, ℂ) →L[ℂ] ActualL2 n :=
  SchwartzMap.toLpCLM ℂ ℂ 2 volume

def schwartzRange (n : ℕ) : Submodule ℂ (ActualL2 n) := LinearMap.range (schwartzEmbed n).toLinearMap

def schwartzCoreEquiv (n : ℕ) : 𝓢(DVec n, ℂ) ≃ₗ[ℂ] schwartzRange n :=
  LinearEquiv.ofInjective (schwartzEmbed n).toLinearMap (SchwartzMap.injective_toLp (p := 2) (by norm_num) volume)

lemma actual_schwartz_fourier_norm {n : ℕ} (f : 𝓢(DVec n, ℂ)) :
    ‖schwartzEmbed n (SchwartzMap.fourierTransformCLM ℂ f)‖ = ‖schwartzEmbed n f‖ := by
  change ‖(SchwartzMap.fourierTransformCLM ℂ f).toLp 2 volume‖ = ‖f.toLp 2 volume‖
  rw [SchwartzMap.norm_toLp,SchwartzMap.norm_toLp]
  rw [eLpNorm_eq_eLpNorm' (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num : (2:ℝ≥0∞) ≠ ⊤)
        (SchwartzMap.fourierTransformCLM ℂ f).continuous.aestronglyMeasurable,
      eLpNorm_eq_eLpNorm' (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num : (2:ℝ≥0∞) ≠ ⊤)
        f.continuous.aestronglyMeasurable]
  simp only [
    ENNReal.toReal_ofNat, eLpNorm']
  simpa only [← ENNReal.rpow_natCast _ (2:ℕ), Nat.cast_ofNat] using! congrArg (fun e : ℝ≥0∞ => (e ^ (1/2:ℝ)).toReal) (actual_schwartz_energy f)

def actualCoreFourier (n : ℕ) : schwartzRange n →ₗᵢ[ℂ] ActualL2 n where
  toLinearMap := (schwartzEmbed n).toLinearMap.comp
    ((SchwartzMap.fourierTransformCLM ℂ).toLinearMap.comp (schwartzCoreEquiv n).symm.toLinearMap)
  norm_map' x := by
    let f := (schwartzCoreEquiv n).symm x
    have hx : schwartzEmbed n f = (x : ActualL2 n) := by
      change (schwartzEmbed n) ((schwartzCoreEquiv n).symm x) = _
      calc schwartzEmbed n ((schwartzCoreEquiv n).symm x)
          = ↑(schwartzCoreEquiv n ((schwartzCoreEquiv n).symm x)) := rfl
        _ = _ := by rw [LinearEquiv.apply_symm_apply]
    change ‖schwartzEmbed n (SchwartzMap.fourierTransformCLM ℂ f)‖ = ‖x‖
    rw [actual_schwartz_fourier_norm, hx]
    rfl

lemma schwartzRange_dense (n : ℕ) :
    DenseRange (schwartzRange n).subtypeL := by
  have hr : Set.range (schwartzRange n).subtypeL = Set.range (schwartzEmbed n) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · rintro ⟨f,rfl⟩
      exact ⟨⟨schwartzEmbed n f,⟨f,rfl⟩⟩,rfl⟩
  change Dense (Set.range (schwartzRange n).subtypeL)
  rw [hr]
  exact actualSchwartz_dense

lemma schwartzRange_subtype_isometry (n : ℕ) :
    Isometry (schwartzRange n).subtypeL := fun _ _ => rfl

/-- The L² Fourier map is the genuine completion of the Schwartz Fourier
integral. There is no assumed unitary Fourier transform. -/
def actualFourierL2CLM (n : ℕ) : ActualL2 n →L[ℂ] ActualL2 n :=
  (actualCoreFourier n).toContinuousLinearMap.extend (schwartzRange n).subtypeL


lemma actualFourierL2CLM_eq_core (n : ℕ) (x : schwartzRange n) :
    actualFourierL2CLM n x = actualCoreFourier n x :=
  ContinuousLinearMap.extend_eq (actualCoreFourier n).toContinuousLinearMap (schwartzRange_dense n)
    (schwartzRange_subtype_isometry n).isUniformInducing x

def actualFourierL2Iso (n : ℕ) : ActualL2 n →ₗᵢ[ℂ] ActualL2 n where
  toLinearMap := (actualFourierL2CLM n).toLinearMap
  norm_map' x := by
    refine (schwartzRange_dense n).induction_on x
      (isClosed_eq ((actualFourierL2CLM n).continuous.norm) continuous_norm) ?_
    intro s
    change ‖actualFourierL2CLM n (s:ActualL2 n)‖ = ‖s‖
    rw [actualFourierL2CLM_eq_core]
    exact (actualCoreFourier n).norm_map s

lemma actualFourierL2Iso_eq_schwartz {n : ℕ} (f : 𝓢(DVec n, ℂ)) :
    actualFourierL2Iso n (schwartzEmbed n f) =
      schwartzEmbed n (SchwartzMap.fourierTransformCLM ℂ f) := by
  let x := (schwartzCoreEquiv n) f
  have hx : (x : ActualL2 n) = schwartzEmbed n f := rfl
  rw [← hx]
  change actualFourierL2CLM n x = _
  rw [actualFourierL2CLM_eq_core]
  change schwartzEmbed n (SchwartzMap.fourierTransformCLM ℂ ((schwartzCoreEquiv n).symm x)) = _
  rw [LinearEquiv.symm_apply_apply]

lemma actualFourierL2Iso_surjective (n : ℕ) : Function.Surjective (actualFourierL2Iso n) := by
  have hc : IsClosed (Set.range (actualFourierL2Iso n)) :=
    (actualFourierL2Iso n).isometry.isClosedEmbedding.isClosed_range
  have hsub : Set.range (schwartzEmbed n) ⊆ Set.range (actualFourierL2Iso n) := by
    rintro _ ⟨f,rfl⟩
    refine ⟨schwartzEmbed n ((FourierTransform.fourierCLE ℂ 𝓢(DVec n, ℂ)).symm f),?_⟩
    rw [actualFourierL2Iso_eq_schwartz]
    congr 1
    exact (FourierTransform.fourierCLE ℂ 𝓢(DVec n, ℂ)).apply_symm_apply f
  have hd : DenseRange (schwartzEmbed n) := actualSchwartz_dense
  have hclosure := closure_mono hsub
  rw [hd.closure_range, hc.closure_eq] at hclosure
  intro x
  exact hclosure (Set.mem_univ x)

/-- Full L² unitary Fourier transform, with exact Schwartz restriction. -/
def actualFourierL2 (n : ℕ) : ActualL2 n ≃ₗᵢ[ℂ] ActualL2 n :=
  LinearIsometryEquiv.ofSurjective (actualFourierL2Iso n) (actualFourierL2Iso_surjective n)

theorem actualFourierL2_on_schwartz {n : ℕ} (f : 𝓢(DVec n, ℂ)) :
    actualFourierL2 n (schwartzEmbed n f) = schwartzEmbed n (SchwartzMap.fourierTransformCLM ℂ f) :=
  actualFourierL2Iso_eq_schwartz f


/-- Actual bounded measurable frequency symbols. The norm bound is a property
of the specified function, not a postulated multiplier inequality. -/
structure ActualSymbol (n : ℕ) where
  m : DVec n → ℂ
  measurable : Measurable m
  C : ℝ
  bound : ∀ x, ‖m x‖ ≤ C

lemma ActualSymbol.C_nonneg {n : ℕ} (m : ActualSymbol n) : 0 ≤ m.C :=
  (norm_nonneg (m.m 0)).trans (m.bound 0)

lemma actualSymbol_mul_memLp {n : ℕ} (m : ActualSymbol n) (f : ActualL2 n) :
    MemLp (fun x => m.m x * f x) 2 volume :=
  (Lp.memLp f).of_le_mul
    (m.measurable.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
    (Eventually.of_forall fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (m.bound x) (norm_nonneg _))

def actualSymbolMul {n : ℕ} (m : ActualSymbol n) (f : ActualL2 n) : ActualL2 n :=
  MemLp.toLp _ (actualSymbol_mul_memLp m f)

lemma actualSymbolMul_ae {n : ℕ} (m : ActualSymbol n) (f : ActualL2 n) :
    (actualSymbolMul m f : DVec n → ℂ) =ᵐ[volume] fun x => m.m x*f x :=
  MemLp.coeFn_toLp _

/-- True bounded Fourier multiplier on the actual completed L² space. -/
def actualFourierMultiplier {n : ℕ} (m : ActualSymbol n) (f : ActualL2 n) : ActualL2 n :=
  (actualFourierL2 n).symm (actualSymbolMul m (actualFourierL2 n f))

lemma actualFourierMultiplier_freq_ae {n : ℕ} (m : ActualSymbol n) (f : ActualL2 n) :
    (actualFourierL2 n (actualFourierMultiplier m f) : DVec n → ℂ) =ᵐ[volume]
      fun x => m.m x * actualFourierL2 n f x := by
  rw [actualFourierMultiplier, LinearIsometryEquiv.apply_symm_apply]
  exact actualSymbolMul_ae _ _

/-- Actual L² contraction/bound of the bounded multiplier, derived from
Minkowski-free pointwise multiplication and the proven unitary Fourier map. -/
theorem actualFourierMultiplier_norm_le {n : ℕ} (m : ActualSymbol n) (f : ActualL2 n) :
    ‖actualFourierMultiplier m f‖ ≤ m.C * ‖f‖ := by
  unfold actualFourierMultiplier actualSymbolMul
  rw [(actualFourierL2 n).symm.norm_map, Lp.norm_toLp, ← (actualFourierL2 n).norm_map f, Lp.norm_def]
  have hbound := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (p := (2:ℝ≥0∞)) (μ := (volume : Measure (DVec n)))
    (f := fun x => m.m x * actualFourierL2 n f x)
    (g := fun x => actualFourierL2 n f x) (c := m.C)
    (actualSymbol_mul_memLp m (actualFourierL2 n f)).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (m.bound x) (norm_nonneg _))
  have hne : ENNReal.ofReal m.C * eLpNorm (actualFourierL2 n f) 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)
  have h := ENNReal.toReal_mono hne hbound
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal m.C_nonneg] using h

/-- The actual sharp spectral projection symbol. -/
def actualMaskSymbol {n : ℕ} (s : Set (DVec n)) (hs : MeasurableSet s) : ActualSymbol n where
  m := s.indicator (fun _ => 1)
  measurable := measurable_const.indicator hs
  C := 1
  bound x := by by_cases hx : x ∈ s <;> simp [Set.indicator_apply,hx]

def actualFourierProjection {n : ℕ} (s : Set (DVec n)) (hs : MeasurableSet s)
    (f : ActualL2 n) : ActualL2 n :=
  actualFourierMultiplier (actualMaskSymbol s hs) f

lemma actualFourierProjection_freq_ae {n : ℕ} (s : Set (DVec n)) (hs : MeasurableSet s)
    (f : ActualL2 n) :
    (actualFourierL2 n (actualFourierProjection s hs f) : DVec n → ℂ) =ᵐ[volume]
      s.indicator (fun x => actualFourierL2 n f x) := by
  apply (actualFourierMultiplier_freq_ae (actualMaskSymbol s hs) f).trans
  filter_upwards with x
  by_cases hx : x ∈ s <;> simp [actualMaskSymbol,Set.indicator_apply,hx]

/-- Exact locality of two actual Fourier multipliers on the complement of an
actual measurable mask. Pointwise equality off the mask is sufficient, and
an a.e. equality also suffices. -/
theorem actualMultiplier_eq_on_complement {n : ℕ} (m₁ m₂ : ActualSymbol n)
    (s : Set (DVec n)) (hs : MeasurableSet s)
    (hloc : ∀ᵐ x ∂(volume : Measure (DVec n)), x ∉ s → m₁.m x = m₂.m x)
    (f : ActualL2 n) :
    actualFourierMultiplier m₁ (actualFourierProjection sᶜ hs.compl f) =
      actualFourierMultiplier m₂ (actualFourierProjection sᶜ hs.compl f) := by
  apply (actualFourierL2 n).injective
  have h1 := actualFourierMultiplier_freq_ae m₁ (actualFourierProjection sᶜ hs.compl f)
  have h2 := actualFourierMultiplier_freq_ae m₂ (actualFourierProjection sᶜ hs.compl f)
  have hp := actualFourierProjection_freq_ae sᶜ hs.compl f
  apply Lp.ext
  filter_upwards [h1,h2,hp,hloc] with x hx1 hx2 hpx hlocx
  rw [hx1,hx2,hpx]
  by_cases hx : x ∈ s
  · simp [Set.indicator_apply,hx]
  · simp [Set.indicator_apply,hx,hlocx hx]

/-- The true Mikhlin symbol condition, on both open half-lines. Values at zero
are harmlessly normalized to zero in the actual directional symbol. -/
def ActualMikhlinCondition (n : ℕ) (A : ℝ) (m : ℝ → ℂ) : Prop :=
  Measurable m ∧ ContDiffOn ℝ n m (Ioi 0) ∧ ContDiffOn ℝ n m (Iio 0) ∧
  ∀ j : ℕ, j ≤ n → ∀ s ≠ 0, |s|^j*‖iteratedDeriv j m s‖ ≤ A

def actualMikhlinSymbol {n : ℕ} (A : ℝ) (m : ℝ → ℂ)
    (hm : ActualMikhlinCondition n A m) (v : DVec n) : ActualSymbol n where
  m ξ := if inner ℝ ξ v = 0 then 0 else m (inner ℝ ξ v)
  measurable := by
    have hi : Measurable (fun ξ : DVec n => inner ℝ ξ v) := by fun_prop
    exact measurable_const.piecewise (measurableSet_eq_fun hi measurable_const) (hm.1.comp hi)
  C := A
  bound ξ := by
    have hA := hm.2.2.2 0 (Nat.zero_le _) 1 (by norm_num)
    simp only [pow_zero, one_mul, iteratedDeriv_zero] at hA
    by_cases h : inner ℝ ξ v = 0
    · rw [if_pos h,norm_zero]
      exact (norm_nonneg _).trans hA
    · rw [if_neg h]
      simpa only [pow_zero,one_mul,iteratedDeriv_zero] using hm.2.2.2 0 (Nat.zero_le _) _ h

/-- Expected full actual L² upper estimate of paper Theorem 1.2, including
arbitrary repeated/collinear labels. The optimal lower branch is separate. -/
def PaperMikhlinUpper : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, 1 ≤ N → ∀ (v : Fin N → DVec n) (m : Fin N → ℝ → ℂ)
      (A : ℝ) (hm : ∀ i, ActualMikhlinCondition n A (m i)),
    (∀ i, v i ≠ 0) → ∀ f : ActualL2 n,
      actualOutputLp 2 (fun x => ⨆ i : Fin N,
        ‖actualFourierMultiplier (actualMikhlinSymbol A (m i) (hm i) (v i)) f x‖ₑ)
      ≤ ENNReal.ofReal (C*A*(N:ℝ)^(((n:ℝ)-2)/(2*((n:ℝ)-1)))) * ENNReal.ofReal ‖f‖


lemma actualL2_norm_sq_energy {n : ℕ} (f : ActualL2 n) :
    ENNReal.ofReal (‖f‖^2) = ∫⁻ x : DVec n, ‖f x‖ₑ^2 := by
  rw [Lp.norm_def, ← ENNReal.toReal_pow,
    ENNReal.ofReal_toReal (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top f))]
  rw [eLpNorm_eq_eLpNorm' (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num : (2:ℝ≥0∞) ≠ ⊤) (Lp.aestronglyMeasurable f)]
  simp only [eLpNorm',ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  norm_num

/-- The actual path of interacting Fourier projections on whole L². -/
def actualFourierPath {n : ℕ} {I : Type*} (P : I → Set (DVec n))
    (hP : ∀ i, MeasurableSet (P i)) (f : ActualL2 n) : List I → ActualL2 n
  | [] => f
  | i :: is => actualFourierProjection (P i) (hP i) (actualFourierPath P hP f is)

lemma actualFourierPath_freq_ae {n : ℕ} {I : Type*} (P : I → Set (DVec n))
    (hP : ∀ i, MeasurableSet (P i)) (f : ActualL2 n) (path : List I) :
    (actualFourierL2 n (actualFourierPath P hP f path) : DVec n → ℂ) =ᵐ[volume]
      spectralPathAct P (fun x => actualFourierL2 n f x) path := by
  induction path with
  | nil => rfl
  | cons i is ih =>
    exact (actualFourierProjection_freq_ae (P i) (hP i) (actualFourierPath P hP f is)).trans (by
      filter_upwards [ih] with x hx
      change (P i).indicator (fun x => actualFourierL2 n (actualFourierPath P hP f is) x) x =
        (P i).indicator (spectralPathAct P (fun x => actualFourierL2 n f x) is) x
      by_cases h : x ∈ P i <;> simp [Set.indicator_apply,h,hx])

/-- Euclidean Plancherel transports the genuine path count to physical L²
norms, not a scalar assumed energy profile. -/
theorem actual_physical_path_level_energy {n : ℕ} {I : Type*} [Fintype I]
    (P : I → Set (DVec n)) (hP : ∀ i, MeasurableSet (P i))
    (path : I → List I) (hpath : ∀ i, i ∈ path i) (f : ActualL2 n)
    (L : ℕ) (hcross : ∀ x, (Finset.univ.filter fun i => x ∈ P i).card ≤ L) :
    (∑ i : I, ‖actualFourierPath P hP f (path i)‖^2) ≤ (L:ℝ)*‖f‖^2 := by
  have hfreq := actual_path_level_energy (volume : Measure (DVec n))
    (Lp.memLp (actualFourierL2 n f)).aestronglyMeasurable.aemeasurable P hP path hpath L hcross
  have hE (i : I) : ENNReal.ofReal (‖actualFourierPath P hP f (path i)‖^2) =
      ∫⁻ x, ‖spectralPathAct P (fun x => actualFourierL2 n f x) (path i) x‖ₑ^2 := by
    rw [← (actualFourierL2 n).norm_map (actualFourierPath P hP f (path i)),actualL2_norm_sq_energy]
    apply lintegral_congr_ae
    filter_upwards [actualFourierPath_freq_ae P hP f (path i)] with x hx
    rw [hx]
  have hsum : (∑ i : I, ENNReal.ofReal (‖actualFourierPath P hP f (path i)‖^2)) ≤
      (L:ℝ≥0∞)*ENNReal.ofReal (‖f‖^2) := by
    simp_rw [hE]
    rw [← (actualFourierL2 n).norm_map f,actualL2_norm_sq_energy]
    exact hfreq
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi => sq_nonneg _),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg L)] at hsum
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum

/-- Actual physical residual energies for the bounded branching tree receiver.
This gives the real L² inequality (3.4) without a norm placeholder. -/
theorem actual_physical_edge_level_energy {n : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    (P : I → Set (DVec n)) (hP : ∀ i, MeasurableSet (P i))
    (path : I → List I) (hpath : ∀ i, i ∈ path i) (f : ActualL2 n)
    (parent : J → I) (childMask : J → Set (DVec n)) (hChild : ∀ j, MeasurableSet (childMask j))
    (L b : ℕ) (hcross : ∀ x, (Finset.univ.filter fun i => x ∈ P i).card ≤ L)
    (hbranch : ∀ i, (Finset.univ.filter fun j => parent j = i).card ≤ b) :
    (∑ j : J, ‖actualFourierPath P hP f (path (parent j)) -
      actualFourierProjection (childMask j) (hChild j) (actualFourierPath P hP f (path (parent j)))‖^2) ≤
      (b*L:ℕ) * ‖f‖^2 := by
  let g := fun j : J => actualFourierPath P hP f (path (parent j))
  let u := fun j : J => g j - actualFourierProjection (childMask j) (hChild j) (g j)
  have hfreq := actual_edge_level_energy (volume : Measure (DVec n))
    (Lp.memLp (actualFourierL2 n f)).aestronglyMeasurable.aemeasurable P hP path hpath parent childMask
      hChild L b hcross hbranch
  have ha (j : J) : (actualFourierL2 n (u j) : DVec n → ℂ) =ᵐ[volume]
      (fun x => spectralPathAct P (fun x => actualFourierL2 n f x) (path (parent j)) x -
        (childMask j).indicator (spectralPathAct P (fun x => actualFourierL2 n f x) (path (parent j))) x) := by
    unfold u
    rw [map_sub]
    have hp := actualFourierProjection_freq_ae (childMask j) (hChild j) (g j)
    have hg := actualFourierPath_freq_ae P hP f (path (parent j))
    filter_upwards [Lp.coeFn_sub (actualFourierL2 n (g j))
      (actualFourierL2 n (actualFourierProjection (childMask j) (hChild j) (g j))),hp,hg] with x hx hpx hgx
    simp only [Pi.sub_apply] at hx
    rw [hx,hpx]
    change (actualFourierL2 n (g j)) x - (childMask j).indicator (fun x => actualFourierL2 n (g j) x) x = _
    change (actualFourierL2 n (g j)) x = _ at hgx
    rw [hgx]
    by_cases hx : x ∈ childMask j <;> simp only [Set.indicator_apply,hx,if_pos,if_neg] <;> rw [hgx]
  have hE (j : J) : ENNReal.ofReal (‖u j‖^2) =
      ∫⁻ x, ‖spectralPathAct P (fun x => actualFourierL2 n f x) (path (parent j)) x -
        (childMask j).indicator (spectralPathAct P (fun x => actualFourierL2 n f x) (path (parent j))) x‖ₑ^2 := by
    rw [← (actualFourierL2 n).norm_map (u j), actualL2_norm_sq_energy]
    apply lintegral_congr_ae
    filter_upwards [ha j] with x hx
    rw [hx]
  have hsum : (∑ j : J, ENNReal.ofReal (‖u j‖^2)) ≤
      ((b*L:ℕ):ℝ≥0∞)*ENNReal.ofReal (‖f‖^2) := by
    simp_rw [hE]
    rw [← (actualFourierL2 n).norm_map f, actualL2_norm_sq_energy]
    exact hfreq
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j hj => sq_nonneg _),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg (b*L))] at hsum
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum


/-- True orthogonal spectral complement: the complement is I−P, not an
independently introduced operator. -/
theorem actualFourierProjection_complement {n : ℕ} (s : Set (DVec n)) (hs : MeasurableSet s)
    (f : ActualL2 n) :
    actualFourierProjection sᶜ hs.compl f = f - actualFourierProjection s hs f := by
  apply (actualFourierL2 n).injective
  rw [map_sub]
  apply Lp.ext
  filter_upwards [actualFourierProjection_freq_ae sᶜ hs.compl f,
    actualFourierProjection_freq_ae s hs f,
    Lp.coeFn_sub (actualFourierL2 n f) (actualFourierL2 n (actualFourierProjection s hs f))] with
    x hx1 hx2 hx3
  simp only [Pi.sub_apply] at hx3
  rw [hx1,hx3,hx2]
  by_cases hx : x ∈ s <;> simp [Set.indicator_apply,hx]

/-- All true Fourier hyperplanes normal to nonzero Euclidean directions have
Lebesgue measure zero. -/
theorem actual_inner_ne_zero_ae {n : ℕ} {v : DVec n} (hv : v ≠ 0) :
    ∀ᵐ ξ ∂(volume : Measure (DVec n)), inner ℝ ξ v ≠ 0 := by
  let B := (innerSL ℝ v).toLinearMap
  have hker : LinearMap.ker B ≠ ⊤ := by
    intro h
    have hvk : v ∈ LinearMap.ker B := h.symm ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hvk
    change inner ℝ v v = 0 at hvk
    exact hv ((inner_self_eq_zero).mp hvk)
  have hz := (volume : Measure (DVec n)).addHaar_submodule (LinearMap.ker B) hker
  rw [ae_iff]
  have heq : {ξ : DVec n | ¬inner ℝ ξ v ≠ 0} = (LinearMap.ker B : Set (DVec n)) := by
    ext ξ
    simp only [Set.mem_setOf_eq,not_ne_iff,SetLike.mem_coe,LinearMap.mem_ker]
    change inner ℝ ξ v = 0 ↔ inner ℝ v ξ = 0
    rw [real_inner_comm]
  rw [heq]
  exact hz

lemma actualChartDirection_nonzero {d : ℕ} (y : DVec d) : actualChartDirection y ≠ 0 := by
  intro h
  have hx := congrArg (fun x : DVec (d+1) => x 0) h
  simp [actualChartDirection] at hx

def actualHilbertSymbol {n : ℕ} (v : DVec n) : ActualSymbol n where
  m ξ := -Complex.I * (if inner ℝ ξ v < 0 then -1 else if 0 < inner ℝ ξ v then 1 else 0)
  C := 1
  measurable := by
    have hi : Measurable (fun ξ : DVec n => inner ℝ ξ v) := by fun_prop
    have h1 : MeasurableSet {ξ : DVec n | inner ℝ ξ v < 0} := measurableSet_lt hi measurable_const
    have h2 : MeasurableSet {ξ : DVec n | 0 < inner ℝ ξ v} := measurableSet_lt measurable_const hi
    exact measurable_const.mul (measurable_const.piecewise h1 (measurable_const.piecewise h2 measurable_const))
  bound x := by
    split_ifs <;> simp [Complex.norm_I]

/-- Actual Hilbert multiplier equality on the true complement of a cell
crossing projection; the Fourier-null exceptions are now discharged. -/
theorem actualHilbert_locality {d : ℕ} {C : Set (DVec d)} {y z : DVec d}
    (hy : y ∈ closure (interior C)) (hz : z ∈ closure (interior C))
    (f : ActualL2 (d+1)) :
    actualFourierMultiplier (actualHilbertSymbol (actualChartDirection y))
      (f - actualFourierProjection (actualCrossMask C) (actualCrossMask_open C).measurableSet f) =
    actualFourierMultiplier (actualHilbertSymbol (actualChartDirection z))
      (f - actualFourierProjection (actualCrossMask C) (actualCrossMask_open C).measurableSet f) := by
  rw [← actualFourierProjection_complement]
  apply actualMultiplier_eq_on_complement _ _ _ (actualCrossMask_open C).measurableSet
  filter_upwards [actual_inner_ne_zero_ae (actualChartDirection_nonzero y),
    actual_inner_ne_zero_ae (actualChartDirection_nonzero z)] with ξ h1 h2 hcross
  have hs := actualSignSymbol_eq_off_cross hy hz hcross
    (by simpa only [actualChartEval_eq_inner] using h1)
    (by simpa only [actualChartEval_eq_inner] using h2)
  simpa [actualSignSymbol,actualHilbertSymbol,actualChartEval_eq_inner] using hs

/-- Actual Grassmannian of k-dimensional real subspaces of R^m. -/
def ActualGrassmannian (k m : ℕ) := {W : Submodule ℝ (DVec m) // Module.finrank ℝ W = k}

/-- Orthonormal parametrization of the actual plane chosen via Mathlib's basis.
The integration is Euclidean Lebesgue on these orthonormal coordinates. -/
def actualPlaneFrame {k m : ℕ} (W : ActualGrassmannian k m) : DVec k →ₗᵢ[ℝ] DVec m :=
  W.val.subtypeₗᵢ.comp
    (((stdOrthonormalBasis ℝ W.val).reindex (finCongr W.property)).repr.symm.toLinearIsometry)

theorem actualPlaneFrame_range {k m : ℕ} (W : ActualGrassmannian k m) :
    LinearMap.range (actualPlaneFrame W).toLinearMap = W.val := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact Subtype.property _
  · intro hx
    let e := ((stdOrthonormalBasis ℝ W.val).reindex (finCongr W.property)).repr
    exact ⟨e ⟨x,hx⟩,by change ((e.symm (e ⟨x,hx⟩) : W.val) : DVec m) = x; simp⟩

/-- The paper's normalized thin disk integral in actual orthonormal coordinates.
The normalizing measure is precisely omega_k r^k. -/
def actualThinAverage {k m : ℕ} (W : ActualGrassmannian k m)
    (r : ℝ) (f : DInput m) (x : DVec m) : ℝ≥0∞ :=
  (volume (Metric.ball (0 : DVec k) r))⁻¹ *
    ∫⁻ y : DVec k in Metric.ball 0 r, ‖f (x + actualPlaneFrame W y)‖ₑ

def actualThinMax {k m : ℕ} (V : Finset (ActualGrassmannian k m))
    (S : Set ℝ) (f : DInput m) (x : DVec m) : ℝ≥0∞ :=
  ⨆ W : {W // W ∈ V}, ⨆ r : S, actualThinAverage W.val r.val f x

lemma actualThinAverage_mass {k m : ℕ} (W : ActualGrassmannian k m) {r : ℝ} (hr : 0 < r)
    {f : DInput m} (hf : Measurable f) :
    ∫⁻ x, actualThinAverage W r f x = ∫⁻ x, ‖f x‖ₑ := by
  unfold actualThinAverage
  have hballt : volume (Metric.ball (0 : DVec k) r) ≠ ⊤ :=
    ne_of_lt (measure_ball_lt_top)
  have hb0 : volume (Metric.ball (0 : DVec k) r) ≠ 0 :=
    (Metric.measure_ball_pos volume (0:DVec k) hr).ne'
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hb0)]
  have hm : Measurable (Function.uncurry
      (fun (x : DVec m) (y : DVec k) => ‖f (x + actualPlaneFrame W y)‖ₑ)) :=
    hf.enorm.comp (measurable_fst.add ((actualPlaneFrame W).continuous.measurable.comp measurable_snd))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have he (y : DVec k) : ∫⁻ x : DVec m, ‖f (x + actualPlaneFrame W y)‖ₑ = ∫⁻ x : DVec m, ‖f x‖ₑ :=
    lintegral_add_right_eq_self (fun x : DVec m => ‖f x‖ₑ) (actualPlaneFrame W y)
  simp_rw [he]
  rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
    ← mul_left_comm,ENNReal.inv_mul_cancel hb0 hballt,mul_one]

/-- Expected full true thin-plane sharp strong and weak theorem for positive
k and codimension at least two. The constants precede the arbitrary nonempty
scale set, so no hidden dependence on the scale set or a single-radius restriction. -/
def PaperThinTheorem : Prop :=
  ∀ m k : ℕ, 1 ≤ k → k+2 ≤ m →
  (∀ p : ℝ, 1 < p → p ≤ 2 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ N : ℕ, 1 ≤ N → ∀ S : Set ℝ, S.Nonempty → S ⊆ Ioi 0 →
      (∀ V : Finset (ActualGrassmannian k m), V.card ≤ N →
        ∀ f : DInput m, Measurable f → actualInputLp p f < ⊤ →
          actualOutputLp p (actualThinMax V S f) ≤
            ENNReal.ofReal (C*(N:ℝ)^(((m-k+1:ℕ)/p-1)/(m-k:ℕ))) * actualInputLp p f) ∧
      (∃ V : Finset (ActualGrassmannian k m), V.card ≤ N ∧
        ∃ f : DInput m, Measurable f ∧ 0 < actualInputLp p f ∧ actualInputLp p f < ⊤ ∧
          ENNReal.ofReal (c*(N:ℝ)^(((m-k+1:ℕ)/p-1)/(m-k:ℕ))) * actualInputLp p f ≤
            actualOutputLp p (actualThinMax V S f))) ∧
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ S : Set ℝ, S.Nonempty → S ⊆ Ioi 0 →
      (∀ V : Finset (ActualGrassmannian k m), V.card ≤ N →
        ∀ f : DInput m, Measurable f → actualInputLp 1 f < ⊤ →
          actualWeakL1 (actualThinMax V S f) ≤ ENNReal.ofReal (C*N) * actualInputLp 1 f) ∧
      (∃ V : Finset (ActualGrassmannian k m), V.card ≤ N ∧
        ∃ f : DInput m, Measurable f ∧ 0 < actualInputLp 1 f ∧ actualInputLp 1 f < ⊤ ∧
          ENNReal.ofReal (c*N) * actualInputLp 1 f ≤ actualWeakL1 (actualThinMax V S f)))


lemma actualFourierMultiplier_add {n : ℕ} (m : ActualSymbol n) (f g : ActualL2 n) :
    actualFourierMultiplier m (f+g) =
      actualFourierMultiplier m f + actualFourierMultiplier m g := by
  apply (actualFourierL2 n).injective
  rw [map_add]
  apply Lp.ext
  filter_upwards [actualFourierMultiplier_freq_ae m (f+g),
    actualFourierMultiplier_freq_ae m f, actualFourierMultiplier_freq_ae m g,
    Lp.coeFn_add (actualFourierL2 n (actualFourierMultiplier m f))
      (actualFourierL2 n (actualFourierMultiplier m g)),
    show (actualFourierL2 n (f+g) : DVec n → ℂ) =ᵐ[volume]
        (actualFourierL2 n f : DVec n → ℂ) + actualFourierL2 n g by
      rw [map_add]; exact Lp.coeFn_add _ _] with x h1 h2 h3 h4 h5
  simp only [Pi.add_apply] at h4 h5
  rw [h1,h4,h2,h3,h5,mul_add]

lemma actualFourierMultiplier_smul {n : ℕ} (m : ActualSymbol n) (c : ℂ) (f : ActualL2 n) :
    actualFourierMultiplier m (c • f) = c • actualFourierMultiplier m f := by
  apply (actualFourierL2 n).injective
  rw [map_smul]
  apply Lp.ext
  filter_upwards [actualFourierMultiplier_freq_ae m (c • f),
    actualFourierMultiplier_freq_ae m f,
    Lp.coeFn_smul c (actualFourierL2 n (actualFourierMultiplier m f)),
    show (actualFourierL2 n (c • f) : DVec n → ℂ) =ᵐ[volume] c • (actualFourierL2 n f : DVec n → ℂ) by
      rw [map_smul]; exact Lp.coeFn_smul _ _] with x h1 h2 h3 h4
  simp only [Pi.smul_apply,smul_eq_mul] at h3 h4
  rw [h1,h3,h2,h4]
  ring

def actualFourierMultiplierLM {n : ℕ} (m : ActualSymbol n) : ActualL2 n →ₗ[ℂ] ActualL2 n where
  toFun := actualFourierMultiplier m
  map_add' := actualFourierMultiplier_add m
  map_smul' := actualFourierMultiplier_smul m

def actualFourierProjectionLM {n : ℕ} (s : Set (DVec n)) (hs : MeasurableSet s) :
    ActualL2 n →ₗ[ℂ] ActualL2 n := actualFourierMultiplierLM (actualMaskSymbol s hs)

lemma actualFourierProjection_empty {n : ℕ} (f : ActualL2 n) :
    actualFourierProjection ∅ MeasurableSet.empty f = 0 := by
  apply (actualFourierL2 n).injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [actualFourierProjection_freq_ae ∅ MeasurableSet.empty f,
    Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure (DVec n)))] with x hx hzero
  rw [hx,hzero]
  simp

/-- Exact physical path telescope of genuine Fourier multipliers on all L²,
using the actual sharp spectral projections and proved complement locality.
The local pointwise symbols and equality outside masks are the real hypotheses. -/
theorem actual_physical_telescope {n : ℕ} (m : ActualSymbol n) (P : ℕ → Set (DVec n))
    (hP : ∀ j, MeasurableSet (P j)) (localSymbol : ℕ → ActualSymbol n)
    (hloc : ∀ j, ∀ᵐ ξ ∂(volume : Measure (DVec n)), ξ ∉ P (j+1) →
      m.m ξ = (localSymbol (j+1)).m ξ)
    (f : ActualL2 n) {N : ℕ} (hN : 1 ≤ N) (hleaf : P N = ∅) :
    actualFourierMultiplier m f =
      ∑ j ∈ Finset.range N, actualFourierMultiplier (localSymbol (j+1))
        (pathResidual (fun k => actualFourierProjection (P k) (hP k)) f j) := by
  let T := (actualFourierMultiplierLM m).restrictScalars ℝ
  let Q := fun j => (actualFourierProjectionLM (P j) (hP j)).restrictScalars ℝ
  let L := fun j => (actualFourierMultiplierLM (localSymbol j)).restrictScalars ℝ
  have hl : ∀ k h, T (h-Q (k+1) h) = L (k+1) (h-Q (k+1) h) := by
    intro k h
    change actualFourierMultiplier m (h-actualFourierProjection (P (k+1)) (hP (k+1)) h) =
      actualFourierMultiplier (localSymbol (k+1)) (h-actualFourierProjection (P (k+1)) (hP (k+1)) h)
    rw [← actualFourierProjection_complement]
    exact actualMultiplier_eq_on_complement m _ _ (hP (k+1)) (hloc k) h
  have he : Q N = 0 := by
    apply LinearMap.ext
    intro h
    change actualFourierProjection (P N) (hP N) h = 0
    simpa [hleaf] using actualFourierProjection_empty h
  exact exact_path_telescope T Q L f hN hl he

lemma actualThin_volume_normalizer {k : ℕ} {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball (0:DVec k) r) =
      ENNReal.ofReal (r^k) * volume (Metric.ball (0:DVec k) 1) := by
  rw [(volume : Measure (DVec k)).addHaar_ball_of_pos _ hr,finrank_euclideanSpace_fin]


/-- Sharpness part of the true paper Theorem 1.2 (normalized A=1). -/
def PaperMikhlinLower : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ c : ℝ, 0 < c ∧
    ∀ N : ℕ, 1 ≤ N →
    ∃ (v : Fin N → DVec n) (m : Fin N → ℝ → ℂ)
       (hm : ∀ i, ActualMikhlinCondition n 1 (m i)),
      (∀ i, v i ≠ 0) ∧ ∃ f : ActualL2 n, f ≠ 0 ∧
      ENNReal.ofReal (c*(N:ℝ)^(((n:ℝ)-2)/(2*((n:ℝ)-1)))) * ENNReal.ofReal ‖f‖ ≤
        actualOutputLp 2 (fun x => ⨆ i : Fin N,
          ‖actualFourierMultiplier (actualMikhlinSymbol 1 (m i) (hm i) (v i)) f x‖ₑ)

def PaperMikhlinTheorem : Prop := PaperMikhlinUpper ∧ PaperMikhlinLower

end
end R411

end

/-! ## R411.RadialHilbert -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2500000

def radialFiberSupport {n : ℕ} (δ : ℝ) (x v : DVec n) : Set ℝ :=
  {t | x-t • v ∈ Metric.ball 0 (3*δ)}
lemma radialFiberSupport_measurable {n : ℕ} (δ : ℝ) (x v : DVec n) :
    MeasurableSet (radialFiberSupport δ x v) :=
  measurable_const.sub (measurable_id.smul measurable_const) (Metric.isOpen_ball.measurableSet)
lemma radialFiberSupport_contains {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {x v : DVec n} (hx0 : 0 < ‖x‖) (hx1 : ‖x‖ ≤ 1/2)
    (hv : ‖v‖=1) (hnear : ‖v-‖x‖⁻¹ • x‖≤δ) :
    Icc (‖x‖-δ) (‖x‖+δ)⊆radialFiberSupport δ x v := by
  intro t ht
  have ht' : |t-‖x‖|≤δ := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have H := radial_lower_dist_le hx0 hx1 hnear ht' hv
  change x-t • v∈Metric.ball 0 (3*δ)
  rw [Metric.mem_ball,dist_zero_right]
  linarith

lemma radialFiberSupport_bounded {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ≤1/32)
    {x v : DVec n} (hx0 : (1/4:ℝ)≤‖x‖) (hx1 : ‖x‖≤1/2)
    (hv : ‖v‖=1) (hnear : ‖v-‖x‖⁻¹ • x‖≤δ) :
    radialFiberSupport δ x v⊆Icc (1/8:ℝ) 1 := by
  intro t ht
  have ht' : ‖x-t • v‖<3*δ := by
    simpa [radialFiberSupport,Metric.mem_ball,dist_zero_right] using ht
  have hxpos : 0<‖x‖ := by linarith
  have he : x-‖x‖ • v = -(‖x‖ • (v-‖x‖⁻¹ • x)) := by
    rw [smul_sub,smul_smul,mul_inv_cancel₀ (ne_of_gt hxpos),one_smul,neg_sub]
  have hb : ‖x-‖x‖ • v‖≤‖x‖*δ := by
    rw [he,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x)]
    exact mul_le_mul_of_nonneg_left hnear (norm_nonneg _)
  have H : |‖x‖-t|≤‖x-t • v‖+‖x-‖x‖ • v‖ := by
    have he' : (‖x‖-t) • v=(x-t • v)-(x-‖x‖ • v) := by rw [sub_smul]; abel
    rw [← show ‖(‖x‖-t) • v‖=|‖x‖-t| by rw [norm_smul,hv,mul_one,Real.norm_eq_abs],he']
    exact norm_sub_le _ _
  have hh : |‖x‖-t|<7*δ/2 := by
    have H' := mul_le_mul_of_nonneg_right hx1 hδ0.le
    linarith
  have hleft := (abs_lt.mp hh).1
  have hright := (abs_lt.mp hh).2
  exact ⟨by linarith,by linarith⟩

def radialFiberRealIntegrand {n : ℕ} (δ : ℝ) (x v : DVec n) : ℝ→ℝ :=
  (radialFiberSupport δ x v).indicator (fun t=>t⁻¹)
def radialFiberComplexIntegrand {n : ℕ} (δ : ℝ) (x v : DVec n) : ℝ→ℂ :=
  fun t=>(t:ℂ)⁻¹*radialTest δ (x-t • v)
lemma radialFiber_integrand_eq {n : ℕ} (δ : ℝ) (x v : DVec n) (t : ℝ) :
    radialFiberComplexIntegrand δ x v t=(radialFiberRealIntegrand δ x v t:ℂ) := by
  by_cases ht : t∈radialFiberSupport δ x v
  · have ht' : x-t • v∈Metric.ball 0 (3*δ) := ht
    rw [radialFiberComplexIntegrand,radialTest,indicator_of_mem ht',radialFiberRealIntegrand,indicator_of_mem ht,mul_one,Complex.ofReal_inv]
  · have ht' : x-t • v∉Metric.ball 0 (3*δ) := ht
    simp [radialFiberComplexIntegrand,radialFiberRealIntegrand,radialTest,ht,ht']
lemma radialFiberRealIntegrand_measurable {n : ℕ} (δ : ℝ) (x v : DVec n) :
    Measurable (radialFiberRealIntegrand δ x v) :=
  (measurable_id.inv).indicator (radialFiberSupport_measurable δ x v)
lemma radialFiberRealIntegrand_integrable {n : ℕ} {δ : ℝ} {x v : DVec n}
    (hS : radialFiberSupport δ x v⊆Icc (1/8:ℝ) 1) :
    Integrable (radialFiberRealIntegrand δ x v) := by
  have hB : Integrable ((Icc (1/8:ℝ) 1).indicator (fun _=>8:ℝ→ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [Real.volume_Icc]))
  apply hB.mono' (radialFiberRealIntegrand_measurable δ x v).aestronglyMeasurable
  filter_upwards with t
  by_cases ht : t∈radialFiberSupport δ x v
  · rw [radialFiberRealIntegrand,indicator_of_mem ht,indicator_of_mem (hS ht),Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (by linarith [(hS ht).1]))]
    exact (inv_le_comm₀ (by linarith [(hS ht).1]) (by norm_num : (0:ℝ)<8)).2 (by norm_num; exact (hS ht).1)
  · rw [radialFiberRealIntegrand,indicator_of_notMem ht,norm_zero]
    exact indicator_nonneg (fun _ _=>by norm_num) _
lemma radialFiberRealIntegrand_lower {n : ℕ} {δ : ℝ} {x v : DVec n}
    (hδ0 : 0<δ) (hS : radialFiberSupport δ x v⊆Icc (1/8:ℝ) 1)
    (hin : Icc (‖x‖-δ) (‖x‖+δ)⊆radialFiberSupport δ x v) :
    2*δ≤∫ t : ℝ,radialFiberRealIntegrand δ x v t := by
  let I := Icc (‖x‖-δ) (‖x‖+δ)
  have hB : Integrable (I.indicator (fun _=>1:ℝ→ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [I,Real.volume_Icc]))
  have H := integral_mono hB (radialFiberRealIntegrand_integrable hS) (show I.indicator (fun _=>1:ℝ→ℝ)≤radialFiberRealIntegrand δ x v by
    intro t
    by_cases ht : t∈I
    · rw [indicator_of_mem ht,radialFiberRealIntegrand,indicator_of_mem (hin ht)]
      have ht' := hS (hin ht)
      exact one_le_inv₀ (by linarith [ht'.1]) |>.mpr ht'.2
    · rw [indicator_of_notMem ht,radialFiberRealIntegrand]
      exact indicator_nonneg (fun y hy=>inv_nonneg.mpr (by linarith [(hS hy).1])) _)
  rw [integral_indicator measurableSet_Icc,integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith),smul_eq_mul,mul_one] at H
  linarith

/-- For every sufficiently small truncation the *actual* complex integral
is the same nonnegative real number: no cancellation or fictitious PV. -/
lemma radialFiber_trunc_constant {n : ℕ} {δ : ℝ} {x v : DVec n}
    (hS : radialFiberSupport δ x v⊆Icc (1/8:ℝ) 1) {r : ℝ} (hr : r<1/8) :
    actualHilbertTrunc v r (radialTest δ) x=
      ((Real.pi⁻¹*(∫ t : ℝ,radialFiberRealIntegrand δ x v t)):ℝ) := by
  unfold actualHilbertTrunc
  change (Real.pi:ℂ)⁻¹*(∫ t : ℝ in {t | r < |t|},radialFiberComplexIntegrand δ x v t)=_
  have hmeas : MeasurableSet {t : ℝ | r < |t|} := measurableSet_lt measurable_const measurable_abs
  rw [← integral_indicator hmeas]
  have he : ({t : ℝ | r < |t|}).indicator (radialFiberComplexIntegrand δ x v)=radialFiberComplexIntegrand δ x v := by
    funext t
    by_cases ht : t∈radialFiberSupport δ x v
    · rw [indicator_of_mem]
      change r < |t|
      exact hr.trans_le (by rw [abs_of_nonneg (by linarith [(hS ht).1])]; exact (hS ht).1)
    · have hzero : radialFiberComplexIntegrand δ x v t=0 := by
        rw [radialFiber_integrand_eq,radialFiberRealIntegrand,indicator_of_notMem ht,Complex.ofReal_zero]
      simp [Set.indicator_apply,hzero]
  rw [he]
  have H := (Complex.ofRealCLM).integral_comp_comm (radialFiberRealIntegrand_integrable hS)
  have H' : ∫ t : ℝ,radialFiberComplexIntegrand δ x v t=(∫ t : ℝ,radialFiberRealIntegrand δ x v t:ℝ) := by
    exact (integral_congr_ae (Filter.Eventually.of_forall (radialFiber_integrand_eq δ x v))).trans H
  rw [H',Complex.ofReal_mul,Complex.ofReal_inv]
lemma radialFiber_PV_eq {n : ℕ} {δ : ℝ} {x v : DVec n}
    (hS : radialFiberSupport δ x v⊆Icc (1/8:ℝ) 1) :
    actualHilbertPV v (radialTest δ) x=((Real.pi⁻¹*(∫ t : ℝ,radialFiberRealIntegrand δ x v t)):ℝ) := by
  let H : ℂ := ((Real.pi⁻¹*(∫ t : ℝ,radialFiberRealIntegrand δ x v t)):ℝ)
  have he : (fun r:ℝ=>H)=ᶠ[nhdsWithin (0:ℝ) (Ioi 0)] (fun r=>actualHilbertTrunc v r (radialTest δ) x) := by
    filter_upwards [(eventually_lt_nhds (show (0:ℝ)<1/8 by norm_num)).filter_mono nhdsWithin_le_nhds] with r hr
    exact (radialFiber_trunc_constant hS hr).symm
  have hh : HasActualHilbertPV v (radialTest δ) x H := tendsto_const_nhds.congr' he
  have hcho := actualHilbertPV_has_limit v (radialTest δ) x ⟨H,hh⟩
  exact tendsto_nhds_unique hcho hh

theorem actual_radial_Hilbert_pointwise {n : ℕ} {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ≤1/32)
    {x v : DVec n} (hx0 : (1/4:ℝ)≤‖x‖) (hx1 : ‖x‖≤1/2)
    (hv : ‖v‖=1) (hnear : ‖v-‖x‖⁻¹ • x‖≤δ) :
    ENNReal.ofReal (2*δ/Real.pi)≤actualSingleOperator .Hilbert v (radialTest δ) x ∧
    ENNReal.ofReal (2*δ/Real.pi)≤actualSingleOperator .HilbertStar v (radialTest δ) x := by
  have hS := radialFiberSupport_bounded hδ0 hδ1 hx0 hx1 hv hnear
  have hin := radialFiberSupport_contains hδ0 (by linarith : 0<‖x‖) hx1 hv hnear
  have hL := radialFiberRealIntegrand_lower hδ0 hS hin
  have hR : 2*δ/Real.pi≤Real.pi⁻¹*(∫ t : ℝ,radialFiberRealIntegrand δ x v t) := by
    rw [div_eq_mul_inv,mul_comm (2*δ)]
    exact mul_le_mul_of_nonneg_left hL (inv_nonneg.mpr Real.pi_pos.le)
  have hP : 0≤Real.pi⁻¹*(∫ t : ℝ,radialFiberRealIntegrand δ x v t) := by linarith [show 0≤2*δ/Real.pi by positivity]
  have hNorm : ENNReal.ofReal (2*δ/Real.pi)≤‖(((Real.pi⁻¹*(∫ t : ℝ,radialFiberRealIntegrand δ x v t)):ℝ):ℂ)‖ₑ := by
    rw [← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hP]
    exact ENNReal.ofReal_le_ofReal hR
  constructor
  · change _≤‖actualHilbertPV v (radialTest δ) x‖ₑ
    rw [radialFiber_PV_eq hS]
    exact hNorm
  · exact hNorm.trans (by
      change _≤⨆ r : {r : ℝ // 0<r},‖actualHilbertTrunc v r.val (radialTest δ) x‖ₑ
      have H := le_iSup (fun r : {r : ℝ // 0<r}=>‖actualHilbertTrunc v r.val (radialTest δ) x‖ₑ) ⟨1/16,by norm_num⟩
      rw [radialFiber_trunc_constant hS (by norm_num : (1/16:ℝ)<1/8)] at H
      exact H)

end
end R411

end

/-! ## R411.SphereNet -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Finset
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 3000000

lemma pow_difference_bound {a b : ℝ} (hb : 0≤b) (hba : b≤a) (ha : a≤2) (n : ℕ) :
    a^n-b^n≤(n:ℝ)*2^n*(a-b) := by
  have ha0 := hb.trans hba
  induction n with
  | zero=> simp
  | succ n ih=>
    have H := mul_le_mul_of_nonneg_left ih ha0
    have H' := pow_le_pow_left₀ hb (hba.trans ha) n
    have H'' := mul_le_mul_of_nonneg_left H' (sub_nonneg.mpr hba)
    have hbnd := mul_le_mul_of_nonneg_right ha (mul_nonneg (mul_nonneg (by positivity : (0:ℝ)≤n) (by positivity : (0:ℝ)≤2^n)) (sub_nonneg.mpr hba))
    calc
      _ = a*(a^n-b^n)+(a-b)*b^n := by rw [pow_succ,pow_succ]; ring
      _ ≤ a*((n:ℝ)*2^n*(a-b))+(a-b)*2^n := add_le_add H H''
      _ ≤ 2*((n:ℝ)*2^n*(a-b))+(a-b)*2^n := add_le_add_left hbnd _
      _ ≤ _ := by
        rw [Nat.cast_succ,pow_succ]
        nlinarith [mul_nonneg (show (0:ℝ)≤2^n by positivity) (sub_nonneg.mpr hba)]
def sphereSeparated {n : ℕ} (δ : ℝ) (V : Finset (DVec n)) : Prop :=
  (∀ v∈V,‖v‖=1) ∧ ∀ v∈V,∀ w∈V,v≠w→δ≤dist v w

lemma sphereSeparated_card_mul {n : ℕ} (hn : 1≤n) {δ : ℝ} (hδ : 0<δ) (hδ1 : δ≤1)
    {V : Finset (DVec n)} (hV : sphereSeparated δ V) :
    (V.card:ℝ)*δ^(n-1)≤(n:ℝ)*4^n := by
  let r := δ/2
  have hr : 0<r := by unfold r; positivity
  have hr1 : r≤1/2 := by unfold r; linarith
  let U : Set (DVec n) := ⋃ v∈V,Metric.ball v r
  let A : Set (DVec n) := Metric.ball 0 (1+r) \ Metric.ball 0 (1-r)
  let C := volume (Metric.ball (0:DVec n) 1)
  have hC0 : 0<C := Metric.measure_ball_pos volume _ (by norm_num)
  have hCt : C≠⊤ := ne_of_lt measure_ball_lt_top
  have hCr : 0<C.toReal := ENNReal.toReal_pos hC0.ne' hCt
  have hpair : (↑V:Set (DVec n)).PairwiseDisjoint (fun v=>Metric.ball v r) := by
    intro v hv w hw hne
    apply Metric.ball_disjoint_ball
    exact (show r+r=δ by unfold r; ring) ▸ hV.2 v hv w hw hne
  have hUA : U⊆A := by
    intro x hx
    obtain ⟨v,hv,hxv⟩ := by simpa [U,Set.mem_iUnion] using hx
    have hvn := hV.1 v hv
    have hdist : ‖x-v‖<r := by simpa [Metric.mem_ball,dist_eq_norm] using hxv
    have h1 : ‖x‖≤‖x-v‖+‖v‖ := by simpa using norm_add_le (x-v) v
    have h2 : ‖v‖-‖x‖≤‖x-v‖ := by
      rw [← norm_sub_rev]
      exact norm_sub_norm_le _ _
    exact ⟨by simpa [Metric.mem_ball,dist_zero_right] using (show ‖x‖<1+r by linarith),by
      simpa [Metric.mem_ball,dist_zero_right] using (show ¬ ‖x‖<1-r by linarith)⟩
  have hU : volume U=(V.card:ℝ≥0∞)*(ENNReal.ofReal (r^n)*C) := by
    rw [measure_biUnion_finset hpair (fun _ _=>Metric.isOpen_ball.measurableSet)]
    simp_rw [(volume:Measure (DVec n)).addHaar_ball_of_pos _ hr,finrank_euclideanSpace_fin]
    simp [C,nsmul_eq_mul]
  have hA : volume A=ENNReal.ofReal ((1+r)^n)*C-ENNReal.ofReal ((1-r)^n)*C := by
    unfold A
    rw [measure_diff (Metric.ball_subset_ball (by linarith : 1-r≤1+r)) Metric.isOpen_ball.measurableSet.nullMeasurableSet
      (ne_of_lt measure_ball_lt_top),
      (volume:Measure (DVec n)).addHaar_ball_of_pos _ (by linarith : 0<1+r),
      (volume:Measure (DVec n)).addHaar_ball_of_pos _ (by linarith : 0<1-r),finrank_euclideanSpace_fin]
  have hAfinite : volume A≠⊤ := ne_of_lt ((measure_mono (show A⊆Metric.ball 0 (1+r) from diff_subset)).trans_lt measure_ball_lt_top)
  have H := ENNReal.toReal_mono hAfinite (measure_mono hUA)
  rw [hU,hA,ENNReal.toReal_sub_of_le (by
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) (by linarith : 1-r≤1+r) _)) _) 
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCt)] at H
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (pow_nonneg hr.le _),
    ENNReal.toReal_ofReal (pow_nonneg (by linarith : 0≤1+r) _),
    ENNReal.toReal_ofReal (pow_nonneg (by linarith : 0≤1-r) _)] at H
  have H' : (V.card:ℝ)*r^n≤(1+r)^n-(1-r)^n := by
    apply (mul_le_mul_iff_left₀ hCr).mp
    nlinarith only [H]
  have hpow := pow_difference_bound (by linarith : 0≤1-r) (by linarith : 1-r≤1+r) (by linarith : 1+r≤2) n
  have H'' : (V.card:ℝ)*r^n≤(n:ℝ)*2^n*δ := H'.trans (by simpa [r] using hpow)
  have Hδ : (V.card:ℝ)*δ^n≤(n:ℝ)*4^n*δ := by
    have HH := mul_le_mul_of_nonneg_right H'' (show 0≤(2:ℝ)^n by positivity)
    unfold r at HH
    rw [div_pow,mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num : (2:ℝ)≠0))] at HH
    calc _ ≤ (n:ℝ)*2^n*δ*2^n := HH
         _ = _ := by rw [show (4:ℝ)=2*2 by norm_num,mul_pow]; ring
  have hp : δ^n=δ^(n-1)*δ := by conv_lhs => rw [← Nat.sub_add_cancel hn]; rw [pow_succ]
  rw [hp,← mul_assoc] at Hδ
  exact (mul_le_mul_iff_left₀ hδ).mp Hδ

/-- Exact finite Euclidean sphere net at the correct cardinality power,
derived by shell packing, not a supplied covering theorem. -/
theorem exists_sphere_net {n : ℕ} (hn : 1≤n) {δ : ℝ} (hδ : 0<δ) (hδ1 : δ≤1) :
    ∃ V : Finset (DVec n), sphereSeparated δ V ∧
      (V.card:ℝ)*δ^(n-1)≤(n:ℝ)*4^n ∧ ∀ x : DVec n,‖x‖=1→∃ v∈V,dist x v<δ := by
  let P := fun k : ℕ=>∃ V : Finset (DVec n),sphereSeparated δ V ∧ V.card=k
  let B := Nat.ceil ((n:ℝ)*4^n/δ^(n-1))
  have hP0 : P 0 := ⟨∅,by simp [sphereSeparated],rfl⟩
  have hPB : ∀ k,P k→k≤B := by
    intro k hk
    obtain ⟨V,hV,rfl⟩ := hk
    have H := sphereSeparated_card_mul hn hδ hδ1 hV
    have HH := (le_div_iff₀ (pow_pos hδ _)).2 H
    have Hceil : (V.card:ℝ)≤(B:ℝ) := HH.trans (Nat.le_ceil _)
    exact_mod_cast Hceil 
  let k := Nat.findGreatest P B
  obtain ⟨V,hV,hcard⟩ := Nat.findGreatest_spec (Nat.zero_le B) hP0
  refine ⟨V,hV,sphereSeparated_card_mul hn hδ hδ1 hV,?_⟩
  intro x hx
  classical
  by_contra! hf
  have hxV : x∉V := by
    intro H
    exact (not_le_of_gt hδ) (by simpa using hf x H)
  have hNew : sphereSeparated δ (insert x V) := by
    constructor
    · intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact hx
      · exact hV.1 y hy
    · intro y hy w hw hne
      rcases mem_insert.mp hy with hxy|hyV
      · subst y
        rcases mem_insert.mp hw with hwx|hwV
        · subst w; contradiction
        · exact hf w hwV
      · rcases mem_insert.mp hw with hwx|hwV
        · subst w; rw [dist_comm]; exact hf y hyV
        · exact hV.2 y hyV w hwV hne
  have hNewP : P (k+1) := ⟨insert x V,hNew,by rw [card_insert_of_notMem hxV,hcard]⟩
  exact (Nat.findGreatest_is_greatest (Nat.lt_succ_self k) (hPB _ hNewP)) hNewP

end
end R411

end

/-! ## R411.LowerNorm -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Finset
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 3000000

def radialAnnulus (n : ℕ) : Set (DVec n) := Metric.ball 0 (1/2) \ Metric.ball 0 (1/4)
def unitBallVol (n : ℕ) : ℝ := (volume (Metric.ball (0:DVec n) 1)).toReal
def radialAnnulusVol (n : ℕ) : ℝ := ((1/2:ℝ)^n-(1/4:ℝ)^n)*unitBallVol n
lemma unitBallVol_pos (n : ℕ) : 0<unitBallVol n :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0:DVec n) (by norm_num)).ne' (ne_of_lt measure_ball_lt_top)
lemma radialAnnulus_measurable (n : ℕ) : MeasurableSet (radialAnnulus n) :=
  Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
lemma radialAnnulusVol_pos {n : ℕ} (hn : 1≤n) : 0<radialAnnulusVol n := by
  unfold radialAnnulusVol
  exact mul_pos (sub_pos.mpr (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega : n≠0))) (unitBallVol_pos n)
lemma volume_radialAnnulus (n : ℕ) : volume (radialAnnulus n)=ENNReal.ofReal (radialAnnulusVol n) := by
  let C := volume (Metric.ball (0:DVec n) 1)
  have hC : C≠⊤ := ne_of_lt measure_ball_lt_top
  unfold radialAnnulus radialAnnulusVol unitBallVol
  rw [measure_diff (Metric.ball_subset_ball (by norm_num : (1/4:ℝ)≤1/2)) Metric.isOpen_ball.measurableSet.nullMeasurableSet
      (ne_of_lt measure_ball_lt_top),
    (volume:Measure (DVec n)).addHaar_ball_of_pos _ (by norm_num : (0:ℝ)<1/2),
    (volume:Measure (DVec n)).addHaar_ball_of_pos _ (by norm_num : (0:ℝ)<1/4),
    finrank_euclideanSpace_fin,ENNReal.ofReal_mul (sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num) (by norm_num) _)),
    ENNReal.ofReal_toReal hC]
  rw [ENNReal.ofReal_sub _ (pow_nonneg (by norm_num : (0:ℝ)≤1/4) n)]
  exact (ENNReal.sub_mul (fun _ _=>hC)).symm

lemma radialTest_measurable (n : ℕ) (δ : ℝ) : Measurable (radialTest (n:=n) δ) :=
  measurable_const.indicator Metric.isOpen_ball.measurableSet
lemma radialTest_inputLp {n : ℕ} {δ p : ℝ} (hδ : 0<δ) (hp : 0<p) :
    actualInputLp p (radialTest (n:=n) δ)=ENNReal.ofReal ((3*δ)^(n/p:ℝ)*(unitBallVol n)^(1/p)) := by
  have H : ∀ x : DVec n,‖radialTest δ x‖ₑ^p=(Metric.ball (0:DVec n) (3*δ)).indicator (fun _=>1: DVec n→ℝ≥0∞) x := by
    intro x
    by_cases hx : x∈Metric.ball (0:DVec n) (3*δ) <;>
      simp [radialTest,hx,ENNReal.zero_rpow_of_pos hp]
  unfold actualInputLp actualOutputLp
  simp_rw [H]
  rw [lintegral_indicator Metric.isOpen_ball.measurableSet,lintegral_const,Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter,one_mul,(volume:Measure (DVec n)).addHaar_ball_of_pos _ (by positivity : 0<3*δ),
    finrank_euclideanSpace_fin,ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  have hC := ne_of_lt (measure_ball_lt_top (μ:=(volume:Measure (DVec n))) (x:=0) (r:=1))
  rw [← ENNReal.ofReal_toReal hC,ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),← ENNReal.ofReal_mul (by positivity)]
  unfold unitBallVol
  congr 2
  rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity : 0≤3*δ)]
  congr 1
  ring
lemma radialTest_input_nonzero_finite {n : ℕ} {δ p : ℝ} (hδ : 0<δ) (hp : 0<p) :
    0<actualInputLp p (radialTest (n:=n) δ) ∧ actualInputLp p (radialTest (n:=n) δ)<⊤ := by
  rw [radialTest_inputLp hδ hp]
  exact ⟨ENNReal.ofReal_pos.mpr (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (unitBallVol_pos n) _)),
    ENNReal.ofReal_lt_top⟩
lemma actualOutput_level_strong {n : ℕ} {g : DVec n→ℝ≥0∞} {p a : ℝ} (hp : 0<p) (ha : 0<a)
    {S : Set (DVec n)} (hS : MeasurableSet S) (hlevel : ∀ x∈S,ENNReal.ofReal a≤g x) :
    ENNReal.ofReal a*(volume S)^(1/p)≤actualOutputLp p g := by
  have H : ∀ x, S.indicator (fun _=>(ENNReal.ofReal a)^p) x≤g x^p := by
    intro x
    by_cases hx : x∈S
    · rw [indicator_of_mem hx]; exact ENNReal.rpow_le_rpow (hlevel x hx) hp.le
    · rw [indicator_of_notMem hx]; positivity
  have hI := lintegral_mono (μ:=(volume:Measure (DVec n))) H
  rw [lintegral_indicator hS,lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at hI
  have H' := ENNReal.rpow_le_rpow hI (show 0≤1/p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,show p*(1/p)=1 by field_simp,
    ENNReal.rpow_one] at H'
  exact H'
lemma actualOutput_level_weak {n : ℕ} {g : DVec n→ℝ≥0∞} {a : ℝ} (ha : 0<a)
    {S : Set (DVec n)} (hlevel : ∀ x∈S,ENNReal.ofReal a≤g x) :
    ENNReal.ofReal (a/2)*volume S≤actualWeakL1 g := by
  have hset : S⊆{x | ENNReal.ofReal (a/2)<g x} := by
    intro x hx
    exact ((ENNReal.ofReal_lt_ofReal_iff ha).mpr (by linarith)).trans_le (hlevel x hx)
  exact (mul_le_mul_right (measure_mono hset) _).trans (le_iSup (fun t : {t : ℝ // 0<t}=>ENNReal.ofReal t.val*volume {x|ENNReal.ofReal t.val<g x}) ⟨a/2,by positivity⟩)
def radialAmplitude : ℝ := min 1 (2/Real.pi)
lemma radialAmplitude_pos : 0<radialAmplitude := lt_min (by norm_num) (div_pos (by norm_num) Real.pi_pos)
lemma radialNet_pointwise {n : ℕ} {δ : ℝ} (hδ : 0<δ) (hδ1 : δ≤1/32)
    {V : Finset (DVec n)} (hV : sphereSeparated δ V)
    (hcover : ∀ x : DVec n,‖x‖=1→∃ v∈V,dist x v<δ) (kind : DirectionalKind)
    {x : DVec n} (hx : x∈radialAnnulus n) :
    ENNReal.ofReal (radialAmplitude*δ)≤actualFiniteMax kind V (radialTest δ) x := by
  have hx1 : ‖x‖≤1/2 := le_of_lt (by simpa [radialAnnulus,Metric.mem_ball,dist_zero_right] using hx.1)
  have hx0 : (1/4:ℝ)≤‖x‖ := le_of_not_gt (by simpa [Metric.mem_ball,dist_zero_right] using hx.2)
  have hxpos : 0<‖x‖ := by linarith
  have hn : ‖‖x‖⁻¹ • x‖=1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (ne_of_gt hxpos)]
  obtain ⟨v,hv,hnear⟩ := hcover _ hn
  have hnear' : ‖v-‖x‖⁻¹ • x‖≤δ := by rw [← norm_sub_rev,← dist_eq_norm]; exact hnear.le
  have hvn := hV.1 v hv
  have H : ENNReal.ofReal (radialAmplitude*δ)≤actualSingleOperator kind v (radialTest δ) x := by
    cases kind with
    | positive=>
      have H := actual_radial_positive_pointwise hδ (by linarith : δ≤1/2) hxpos hx1 hvn hnear'
      exact (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hδ.le) (min_le_left _ _))).trans H
    | Hilbert=>
      have H := (actual_radial_Hilbert_pointwise hδ hδ1 hx0 hx1 hvn hnear').1
      refine (ENNReal.ofReal_le_ofReal ?_).trans H
      unfold radialAmplitude
      have H' := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (2/Real.pi)) hδ.le
      exact H'.trans_eq (by ring)
    | HilbertStar=>
      have H := (actual_radial_Hilbert_pointwise hδ hδ1 hx0 hx1 hvn hnear').2
      refine (ENNReal.ofReal_le_ofReal ?_).trans H
      unfold radialAmplitude
      have H' := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (2/Real.pi)) hδ.le
      exact H'.trans_eq (by ring)
  exact H.trans (le_iSup (fun w : {w // w∈V}=>actualSingleOperator kind w.val (radialTest δ) x) ⟨v,hv⟩)

theorem radialNet_strong_weak {n : ℕ} (hn : 1≤n) {δ : ℝ} (hδ : 0<δ) (hδ1 : δ≤1/32) :
    ∃ V : Finset (DVec n), (V.card:ℝ)*δ^(n-1)≤(n:ℝ)*4^n ∧
      (∀ v∈V,v≠0) ∧
      (∀ kind : DirectionalKind,∀ p : ℝ,0<p→
        ENNReal.ofReal (radialAmplitude*δ*(radialAnnulusVol n)^(1/p))≤actualOutputLp p (actualFiniteMax kind V (radialTest δ))) ∧
      (∀ kind : DirectionalKind,ENNReal.ofReal ((radialAmplitude*δ/2)*radialAnnulusVol n)≤actualWeakL1 (actualFiniteMax kind V (radialTest δ))) := by
  obtain ⟨V,hV,hcard,hcover⟩ := exists_sphere_net hn hδ (by linarith)
  refine ⟨V,hcard,fun v hv=>norm_ne_zero_iff.mp (by rw [hV.1 v hv]; norm_num),?_,?_⟩
  · intro kind p hp
    have H := actualOutput_level_strong hp (mul_pos radialAmplitude_pos hδ) (radialAnnulus_measurable n)
      (fun x hx=>radialNet_pointwise hδ hδ1 hV hcover kind hx)
    rw [volume_radialAnnulus,ENNReal.ofReal_rpow_of_nonneg (radialAnnulusVol_pos hn).le (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg radialAmplitude_pos.le hδ.le)] at H
    exact H
  · intro kind
    have H := actualOutput_level_weak (mul_pos radialAmplitude_pos hδ)
      (fun x hx=>radialNet_pointwise hδ hδ1 hV hcover kind hx)
    rw [volume_radialAnnulus,← ENNReal.ofReal_mul (by have := radialAmplitude_pos; positivity)] at H
    exact H

end
end R411

end

/-! ## R411.LowerAllN -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Finset
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 3000000

def lineExponent (n : ℕ) (p : ℝ) : ℝ := ((n:ℝ)/p-1)/((n:ℝ)-1)
def netConst (n : ℕ) : ℝ := (n:ℝ)*4^n
def netThreshold (n : ℕ) : ℝ := netConst n*32^(n-1)
def netDelta (n N : ℕ) : ℝ := (netConst n/N)^(1/((n:ℝ)-1))
lemma netConst_pos {n : ℕ} (hn : 1≤n) : 0<netConst n := by unfold netConst; positivity
lemma netThreshold_pos {n : ℕ} (hn : 1≤n) : 0<netThreshold n := mul_pos (netConst_pos hn) (by positivity)
lemma netDelta_pos {n N : ℕ} (hn : 2≤n) (hN : 1≤N) : 0<netDelta n N :=
  Real.rpow_pos_of_pos (div_pos (netConst_pos (by omega)) (by positivity)) _
lemma netDelta_pow {n N : ℕ} (hn : 2≤n) (hN : 1≤N) : netDelta n N^(n-1)=netConst n/N := by
  have hn' : 0<((n:ℝ)-1) := by exact_mod_cast (show (0:ℤ)<(n:ℤ)-1 by omega)
  have hNn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hbase := div_nonneg (netConst_pos (show 1≤n by omega)).le hNn.le
  unfold netDelta
  rw [← Real.rpow_natCast,← Real.rpow_mul hbase,Nat.cast_sub (by omega : 1≤n),Nat.cast_one,one_div,inv_mul_cancel₀ (ne_of_gt hn'),Real.rpow_one]
lemma netDelta_small {n N : ℕ} (hn : 2≤n) (hN : 1≤N) (hbig : netThreshold n≤N) :
    netDelta n N≤1/32 := by
  have H := netDelta_pow hn hN
  have hd := netDelta_pos hn hN
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN1 : (netConst n/N:ℝ)≤(1/32:ℝ)^(n-1) := by
    apply (div_le_iff₀ hN0).2
    have hbig' := mul_le_mul_of_nonneg_right hbig (show 0≤(1/32:ℝ)^(n-1) by positivity)
    unfold netThreshold at hbig'
    rw [one_div,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (32:ℝ)≠0)),mul_one] at hbig'
    simpa only [one_div,inv_pow,mul_comm (N:ℝ)] using hbig'
  apply le_of_not_gt
  intro hbad
  have Hlt : (1/32:ℝ)^(n-1)<netDelta n N^(n-1) := pow_lt_pow_left₀ hbad (by norm_num) (by omega)
  exact (not_lt_of_ge (H.trans_le hN1)) Hlt
lemma netDelta_scaling {n N : ℕ} (hn : 2≤n) (hN : 1≤N) (p : ℝ) :
    netDelta n N^(1-(n:ℝ)/p)=(netConst n)^(-lineExponent n p)*(N:ℝ)^(lineExponent n p) := by
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  unfold netDelta lineExponent
  rw [← Real.rpow_mul (div_nonneg (netConst_pos (by omega)).le hN0.le),
    show 1/((n:ℝ)-1)*(1-(n:ℝ)/p)=-(((n:ℝ)/p-1)/((n:ℝ)-1)) by ring,
    Real.div_rpow (netConst_pos (by omega)).le hN0.le,Real.rpow_neg hN0.le,div_inv_eq_mul]
def largeStrongConst (n : ℕ) (p : ℝ) : ℝ :=
  (radialAmplitude*(radialAnnulusVol n)^(1/p)/((3:ℝ)^(n/p:ℝ)*(unitBallVol n)^(1/p))) *
    (netConst n)^(-lineExponent n p)
lemma largeStrongConst_pos {n : ℕ} (hn : 2≤n) (p : ℝ) : 0<largeStrongConst n p := by
  unfold largeStrongConst
  exact mul_pos (div_pos (mul_pos radialAmplitude_pos (Real.rpow_pos_of_pos (radialAnnulusVol_pos (by omega)) _))
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (unitBallVol_pos _) _)))
    (Real.rpow_pos_of_pos (netConst_pos (by omega)) _)
lemma largeStrong_product {n N : ℕ} (hn : 2≤n) (hN : 1≤N) {p : ℝ} (hp : 0<p) :
    largeStrongConst n p*(N:ℝ)^(lineExponent n p)*
      ((3*netDelta n N)^(n/p:ℝ)*(unitBallVol n)^(1/p))=
         radialAmplitude*netDelta n N*(radialAnnulusVol n)^(1/p) := by
  have hd := netDelta_pos hn hN
  have hw := unitBallVol_pos n
  unfold largeStrongConst
  rw [Real.mul_rpow (by norm_num) hd.le,← mul_assoc,
    show (radialAmplitude*(radialAnnulusVol n)^(1/p)/((3:ℝ)^(n/p:ℝ)*(unitBallVol n)^(1/p))) *
      (netConst n)^(-lineExponent n p)*(N:ℝ)^(lineExponent n p) =
      (radialAmplitude*(radialAnnulusVol n)^(1/p)/((3:ℝ)^(n/p:ℝ)*(unitBallVol n)^(1/p))) *
      ((netConst n)^(-lineExponent n p)*(N:ℝ)^(lineExponent n p)) by ring,
    ← netDelta_scaling hn hN p]
  have hpow : netDelta n N^(1-(n:ℝ)/p)*netDelta n N^(n/p:ℝ)=netDelta n N := by
    rw [← Real.rpow_add hd,show 1-(n:ℝ)/p+(n:ℝ)/p=1 by ring,Real.rpow_one]
  let A := radialAmplitude*(radialAnnulusVol n)^(1/p)
  let B := (3:ℝ)^(n/p:ℝ)*(unitBallVol n)^(1/p)
  have hB : 0<B := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hw _)
  change A/B*netDelta n N^(1-(n:ℝ)/p)*((3:ℝ)^(n/p:ℝ)*netDelta n N^(n/p:ℝ))*(unitBallVol n)^(1/p)=_
  calc _ = (A/B*B)*(netDelta n N^(1-(n:ℝ)/p)*netDelta n N^(n/p:ℝ)) := by unfold B; ring
       _ = A*netDelta n N := by rw [div_mul_cancel₀ _ (ne_of_gt hB),hpow]
       _ = _ := by unfold A; ring

lemma largeStrong_lower {n N : ℕ} (hn : 2≤n) (hN : 1≤N) (hbig : netThreshold n≤N) :
    ∃ V : Finset (DVec n),AdmissibleDirections V N ∧
      ∀ kind p,0<p→
        ENNReal.ofReal (largeStrongConst n p*(N:ℝ)^(lineExponent n p))*actualInputLp p (radialTest (n:=n) (netDelta n N))≤
        actualOutputLp p (actualFiniteMax kind V (radialTest (n:=n) (netDelta n N))) := by
  have hd := netDelta_pos hn hN
  obtain ⟨V,hcard,hv,hstrong,_⟩ := radialNet_strong_weak (show 1≤n by omega) hd (netDelta_small hn hN hbig)
  have hc : V.card≤N := by
    have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    rw [netDelta_pow hn hN] at hcard
    have H := mul_le_mul_of_nonneg_right hcard hN0.le
    rw [mul_assoc,div_mul_cancel₀ _ (ne_of_gt hN0)] at H
    have Hreal : (V.card:ℝ)≤(N:ℝ) := (mul_le_mul_iff_left₀ (netConst_pos (show 1≤n by omega))).mp (by simpa [netConst,mul_comm] using! H)
    exact_mod_cast Hreal
  refine ⟨V,⟨hc,hv⟩,?_⟩
  intro kind p hp
  rw [radialTest_inputLp hd hp,← ENNReal.ofReal_mul (mul_nonneg (largeStrongConst_pos hn p).le (Real.rpow_nonneg (by positivity) _)),
    largeStrong_product hn hN hp]
  exact hstrong kind p hp
def largeWeakConst (n : ℕ) : ℝ := largeStrongConst n 1/2
lemma largeWeakConst_pos {n : ℕ} (hn : 2≤n) : 0<largeWeakConst n := div_pos (largeStrongConst_pos hn _) (by norm_num)
lemma lineExponent_one {n : ℕ} (hn : 2≤n) : lineExponent n 1=1 := by
  unfold lineExponent
  rw [div_one,div_self]
  have H : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  linarith
theorem largeWeak_lower {n N : ℕ} (hn : 2≤n) (hN : 1≤N) (hbig : netThreshold n≤N) :
    ∃ V : Finset (DVec n),AdmissibleDirections V N ∧
      ∀ kind,ENNReal.ofReal (largeWeakConst n*(N:ℝ))*actualInputLp 1 (radialTest (n:=n) (netDelta n N))≤
        actualWeakL1 (actualFiniteMax kind V (radialTest (n:=n) (netDelta n N))) := by
  have hd := netDelta_pos hn hN
  obtain ⟨V,hcard,hv,_,hweak⟩ := radialNet_strong_weak (show 1≤n by omega) hd (netDelta_small hn hN hbig)
  have hc : V.card≤N := by
    have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    rw [netDelta_pow hn hN] at hcard
    have H := mul_le_mul_of_nonneg_right hcard hN0.le
    rw [mul_assoc,div_mul_cancel₀ _ (ne_of_gt hN0)] at H
    have Hreal : (V.card:ℝ)≤(N:ℝ) := (mul_le_mul_iff_left₀ (netConst_pos (show 1≤n by omega))).mp (by simpa [netConst,mul_comm] using! H)
    exact_mod_cast Hreal
  refine ⟨V,⟨hc,hv⟩,?_⟩
  intro kind
  rw [radialTest_inputLp hd (by norm_num : (0:ℝ)<1),← ENNReal.ofReal_mul
    (mul_nonneg (largeWeakConst_pos hn).le (by positivity))]
  apply (ENNReal.ofReal_le_ofReal ?_).trans (hweak kind)
  have H := largeStrong_product hn hN (by norm_num : (0:ℝ)<1)
  simp only [lineExponent_one hn,div_one,Real.rpow_one] at H
  unfold largeWeakConst
  simp only [div_one,Real.rpow_one]
  linarith only [H]

end
end R411

end

/-! ## R411.LowerComplete -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Finset
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 3000000

def smallBallVol (n : ℕ) : ℝ := (1/1024:ℝ)^n*unitBallVol n
def smallStrongConst (n : ℕ) (p : ℝ) : ℝ :=
    (radialAmplitude/32*(smallBallVol n)^(1/p))/((3/32:ℝ)^(n/p:ℝ)*(unitBallVol n)^(1/p))
lemma smallBallVol_pos (n : ℕ) : 0< smallBallVol n :=
  mul_pos (pow_pos (by norm_num) _) (unitBallVol_pos n)
lemma smallStrongConst_pos (n : ℕ) (p : ℝ) : 0< smallStrongConst n p := by
  unfold smallStrongConst
  exact div_pos (mul_pos (div_pos radialAmplitude_pos (by norm_num)) (Real.rpow_pos_of_pos (smallBallVol_pos n) _))
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (unitBallVol_pos n) _))
lemma smallBall_volume {n : ℕ} (v : DVec n) :
    volume (Metric.ball ((3/8:ℝ) • v) (1/1024))=ENNReal.ofReal (smallBallVol n) := by
  rw [(volume:Measure (DVec n)).addHaar_ball_of_pos _ (by norm_num : (0:ℝ)<1/1024),finrank_euclideanSpace_fin,
    smallBallVol,unitBallVol,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal (ne_of_lt measure_ball_lt_top)]
lemma smallBall_near {n : ℕ} {x v : DVec n} (hv : ‖v‖=1)
    (hx : x∈Metric.ball ((3/8:ℝ) • v) (1/1024)) :
    (1/4:ℝ)≤‖x‖ ∧ ‖x‖≤1/2 ∧ ‖v-‖x‖⁻¹ • x‖≤1/32 := by
  have hdist : ‖x-(3/8:ℝ) • v‖<1/1024 := by simpa [Metric.mem_ball,dist_eq_norm] using hx
  have hvn : ‖(3/8:ℝ) • v‖=3/8 := by rw [norm_smul,hv,mul_one]; norm_num
  have H := abs_norm_sub_norm_le x ((3/8:ℝ) • v)
  rw [hvn] at H
  have Hab : |‖x‖-3/8|<1/1024 := H.trans_lt hdist
  have Hleft := (abs_lt.mp Hab).1
  have Hright := (abs_lt.mp Hab).2
  have hxpos : 0<‖x‖ := by linarith
  refine ⟨by linarith,by linarith,?_⟩
  have he : v-‖x‖⁻¹ • x=‖x‖⁻¹ • (‖x‖ • v-x) := by
    rw [smul_sub,smul_smul,inv_mul_cancel₀ (ne_of_gt hxpos),one_smul]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hxpos.le),← div_eq_inv_mul]
  apply (div_le_iff₀ hxpos).2
  have He : ‖x‖ • v-x=(‖x‖-3/8) • v+((3/8:ℝ) • v-x) := by rw [sub_smul]; abel
  rw [He]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,hv,mul_one,← norm_sub_rev]
  linarith

lemma singleton_radial_lower {n : ℕ} (hn : 1≤n) :
    ∃ V : Finset (DVec n),AdmissibleDirections V 1 ∧
      (∀ kind p,0<p→ENNReal.ofReal (smallStrongConst n p)*actualInputLp p (radialTest (n:=n) (1/32))≤
        actualOutputLp p (actualFiniteMax kind V (radialTest (1/32)))) ∧
      ∀ kind,ENNReal.ofReal (smallStrongConst n 1/2)*actualInputLp 1 (radialTest (n:=n) (1/32))≤
        actualWeakL1 (actualFiniteMax kind V (radialTest (1/32))) := by
  let v : DVec n := EuclideanSpace.single ⟨0,by omega⟩ 1
  have hv : ‖v‖=1 := by simp [v, EuclideanSpace.single]
  let V : Finset (DVec n) := {v}
  have hV : AdmissibleDirections V 1 := by
    refine ⟨by simp [V],?_⟩
    intro w hw
    obtain rfl : w=v := by simpa [V] using hw
    exact norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  let S := Metric.ball ((3/8:ℝ) • v) (1/1024)
  have hpoint : ∀ kind,∀ x∈S,ENNReal.ofReal (radialAmplitude/32)≤actualFiniteMax kind V (radialTest (1/32)) x := by
    intro kind x hx
    obtain ⟨hx0,hx1,hnear⟩ := smallBall_near hv hx
    have hxpos : 0<‖x‖ := by linarith
    have H : ENNReal.ofReal (radialAmplitude/32)≤actualSingleOperator kind v (radialTest (1/32)) x := by
      cases kind with
      | positive=>
        refine (ENNReal.ofReal_le_ofReal ?_).trans (actual_radial_positive_pointwise (by norm_num) (by norm_num) hxpos hx1 hv hnear)
        unfold radialAmplitude
        linarith [min_le_left (1:ℝ) (2/Real.pi)]
      | Hilbert=>
        refine (ENNReal.ofReal_le_ofReal ?_).trans (actual_radial_Hilbert_pointwise (by norm_num) (by norm_num) hx0 hx1 hv hnear).1
        unfold radialAmplitude
        have H := min_le_right (1:ℝ) (2/Real.pi)
        exact (div_le_div_of_nonneg_right H (by norm_num : (0:ℝ)≤32)).trans_eq (by ring)
      | HilbertStar=>
        refine (ENNReal.ofReal_le_ofReal ?_).trans (actual_radial_Hilbert_pointwise (by norm_num) (by norm_num) hx0 hx1 hv hnear).2
        unfold radialAmplitude
        have H := min_le_right (1:ℝ) (2/Real.pi)
        exact (div_le_div_of_nonneg_right H (by norm_num : (0:ℝ)≤32)).trans_eq (by ring)
    exact H.trans (le_iSup (fun w : {w // w∈V}=>actualSingleOperator kind w.val (radialTest (1/32)) x) ⟨v,by simp [V]⟩)
  refine ⟨V,hV,?_,?_⟩
  · intro kind p hp
    have H := actualOutput_level_strong hp (div_pos radialAmplitude_pos (by norm_num)) Metric.isOpen_ball.measurableSet (hpoint kind)
    rw [smallBall_volume,ENNReal.ofReal_rpow_of_nonneg (smallBallVol_pos n).le (by positivity),
      ← ENNReal.ofReal_mul (div_nonneg radialAmplitude_pos.le (by norm_num))] at H
    rw [radialTest_inputLp (by norm_num) hp,← ENNReal.ofReal_mul (smallStrongConst_pos n p).le]
    refine (ENNReal.ofReal_le_ofReal ?_).trans H
    unfold smallStrongConst
    rw [show (3:ℝ)*(1/32)=3/32 by ring,div_mul_cancel₀ _ (ne_of_gt (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (unitBallVol_pos n) _)))]
  · intro kind
    have H := actualOutput_level_weak (div_pos radialAmplitude_pos (by norm_num)) (hpoint kind)
    rw [smallBall_volume,← ENNReal.ofReal_mul (by have := radialAmplitude_pos; positivity)] at H
    rw [radialTest_inputLp (by norm_num) (by norm_num : 0<(1:ℝ)),← ENNReal.ofReal_mul (by have := smallStrongConst_pos n 1; positivity)]
    refine (ENNReal.ofReal_le_ofReal ?_).trans H
    have H' : smallStrongConst n 1*((3/32:ℝ)^(n:ℝ)*unitBallVol n)=radialAmplitude/32*smallBallVol n := by
      unfold smallStrongConst
      simp only [one_div,inv_one,Real.rpow_one,div_one]
      exact div_mul_cancel₀ _ (ne_of_gt (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (unitBallVol_pos n)))
    simp only [div_one,Real.rpow_one,one_div,inv_one,show (3:ℝ)*(32:ℝ)⁻¹=3/32 by norm_num] at *
    nlinarith only [H']

lemma lineExponent_nonneg {n : ℕ} (hn : 3≤n) {p : ℝ} (hp : 1<p) (hp2 : p≤2) :
    0≤lineExponent n p := by
  have hn' : (3:ℝ)≤n := by exact_mod_cast hn
  unfold lineExponent
  refine div_nonneg ?_ (by linarith)
  have H : 1≤(n:ℝ)/p := (le_div_iff₀ (by linarith : 0<p)).2 (by linarith)
  linarith

/-- True all-N strong lower half of the directional theorem, all three
operators, with actual witness, finite nonzero input and no net premise. -/
theorem paper_line_strong_lower :
    ∀ n : ℕ,3≤n→∀ kind : DirectionalKind,∀ p : ℝ,1<p→p≤2→
    ∃ c : ℝ,0<c ∧ ∀ N : ℕ,1≤N→
      ∃ V : Finset (DVec n),AdmissibleDirections V N ∧
        ∃ f : DInput n,Measurable f ∧ 0<actualInputLp p f ∧ actualInputLp p f<⊤ ∧
          ENNReal.ofReal (c*(N:ℝ)^(lineExponent n p))*actualInputLp p f≤
            actualOutputLp p (actualFiniteMax kind V f) := by
  intro n hn kind p hp hp2
  let e := lineExponent n p
  let c := min (largeStrongConst n p) (smallStrongConst n p/(netThreshold n)^e)
  have hc : 0<c := lt_min (largeStrongConst_pos (by omega) _) (div_pos (smallStrongConst_pos n p)
    (Real.rpow_pos_of_pos (netThreshold_pos (by omega)) _))
  refine ⟨c,hc,?_⟩
  intro N hN
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hp0 : 0<p := by linarith
  by_cases hbig : netThreshold n≤N
  · obtain ⟨V,hV,H⟩ := largeStrong_lower (by omega) hN hbig
    let δ := netDelta n N
    have hd := netDelta_pos (by omega : 2≤n) hN
    obtain ⟨hpos,hfin⟩ := radialTest_input_nonzero_finite (n:=n) hd hp0
    refine ⟨V,hV,radialTest δ,radialTest_measurable n δ,hpos,hfin,?_⟩
    exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) 
      (Real.rpow_nonneg hN0.le _))) _).trans (H kind p hp0)
  · obtain ⟨V,hV,H,_⟩ := singleton_radial_lower (show 1≤n by omega)
    obtain ⟨hpos,hfin⟩ := radialTest_input_nonzero_finite (n:=n) (by norm_num : 0<(1/32:ℝ)) hp0
    refine ⟨V,⟨hV.1.trans hN,hV.2⟩,radialTest (1/32),radialTest_measurable n _,hpos,hfin,?_⟩
    have HN : (N:ℝ)^e≤(netThreshold n)^e := Real.rpow_le_rpow hN0.le ((lt_of_not_ge hbig).le) (lineExponent_nonneg hn hp hp2)
    have Hc : c*(N:ℝ)^e≤ smallStrongConst n p := by
      exact (mul_le_mul (min_le_right _ _) HN (Real.rpow_nonneg hN0.le _) (div_nonneg
        (smallStrongConst_pos n p).le (Real.rpow_nonneg (netThreshold_pos (by omega)).le _))).trans_eq
          (div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos (netThreshold_pos (by omega)) _)))
    exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal Hc) _).trans (H kind p hp0)
theorem paper_line_weak_lower :
    ∀ n : ℕ,3≤n→∀ kind : DirectionalKind,
    ∃ c : ℝ,0<c ∧ ∀ N:ℕ,1≤N→
      ∃ V : Finset (DVec n),AdmissibleDirections V N ∧
        ∃ f : DInput n,Measurable f ∧ 0<actualInputLp 1 f ∧ actualInputLp 1 f<⊤ ∧
          ENNReal.ofReal (c*(N:ℝ))*actualInputLp 1 f≤actualWeakL1 (actualFiniteMax kind V f) := by
  intro n hn kind
  let c := min (largeWeakConst n) ((smallStrongConst n 1/2)/netThreshold n)
  have hc : 0<c := lt_min (largeWeakConst_pos (by omega)) (div_pos (div_pos (smallStrongConst_pos n 1) (by norm_num))
    (netThreshold_pos (by omega)))
  refine ⟨c,hc,?_⟩
  intro N hN
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  by_cases hbig : netThreshold n≤N
  · obtain ⟨V,hV,H⟩ := largeWeak_lower (by omega) hN hbig
    let δ := netDelta n N
    have hd := netDelta_pos (by omega : 2≤n) hN
    obtain ⟨hpos,hfin⟩ := radialTest_input_nonzero_finite (n:=n) hd (by norm_num : 0<(1:ℝ))
    refine ⟨V,hV,radialTest δ,radialTest_measurable n δ,hpos,hfin,?_⟩
    exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hN0.le)) _).trans (H kind)
  · obtain ⟨V,hV,_,H⟩ := singleton_radial_lower (show 1≤n by omega)
    obtain ⟨hpos,hfin⟩ := radialTest_input_nonzero_finite (n:=n) (by norm_num : 0<(1/32:ℝ)) (by norm_num : 0<(1:ℝ))
    refine ⟨V,⟨hV.1.trans hN,hV.2⟩,radialTest (1/32),radialTest_measurable n _,hpos,hfin,?_⟩
    have Hc : c*(N:ℝ)≤ smallStrongConst n 1/2 := by
      exact (mul_le_mul (min_le_right _ _) ((lt_of_not_ge hbig).le) hN0.le (by have := smallStrongConst_pos n 1; have := netThreshold_pos (show 1≤n by omega); positivity)).trans_eq
        (div_mul_cancel₀ _ (ne_of_gt (netThreshold_pos (by omega))))
    exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal Hc) _).trans (H kind)
end
end R411

end

/-! ## R411.FourierTranslation -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def actualTranslate {n : ℕ} (y : DVec n) : ActualL2 n→ₗᵢ[ℂ] ActualL2 n :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x=>x+y) (measurePreserving_add_right volume y)
lemma actualTranslate_ae {n : ℕ} (y : DVec n) (f : ActualL2 n) :
    (actualTranslate y f : DVec n→ℂ)=ᵐ[volume] fun x=>f (x+y) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume y)
lemma actualTranslate_norm {n : ℕ} (y : DVec n) (f : ActualL2 n) :
    ‖actualTranslate y f‖=‖f‖ := (actualTranslate y).norm_map f

def translateSchwartz {n : ℕ} (y : DVec n) (f : 𝓢(DVec n,ℂ)) : 𝓢(DVec n,ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (g:=fun x : DVec n=>x+y)
    (by
      apply Function.HasTemperateGrowth.of_fderiv (k:=1) (C:=1+‖y‖)
      · have H : fderiv ℝ (fun x : DVec n=>x+y)=fun _=>ContinuousLinearMap.id ℝ (DVec n) := by
          funext x
          exact ((hasFDerivAt_id x).add_const y).fderiv
        rw [H]
        exact Function.HasTemperateGrowth.const _
      · exact differentiable_id.add (differentiable_const _)
      · intro x
        rw [pow_one]
        exact (norm_add_le x y).trans (by nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg y)]))
    (isometry_add_right y).antilipschitz f
@[simp] lemma translateSchwartz_apply {n : ℕ} (y : DVec n) (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    translateSchwartz y f x=f (x+y) := rfl
lemma actualTranslate_schwartz {n : ℕ} (y : DVec n) (f : 𝓢(DVec n,ℂ)) :
    actualTranslate y (schwartzEmbed n f)=schwartzEmbed n (translateSchwartz y f) := by
  apply Lp.ext
  have hf : (schwartzEmbed n f : DVec n→ℂ)=ᵐ[volume] f := f.coeFn_toLp (p := 2) (by norm_num) volume
  have hfy := (measurePreserving_add_right (volume:Measure (DVec n)) y).quasiMeasurePreserving.ae hf
  filter_upwards [actualTranslate_ae y (schwartzEmbed n f),hfy,
    show (schwartzEmbed n (translateSchwartz y f) : DVec n→ℂ)=ᵐ[volume] translateSchwartz y f from
      (translateSchwartz y f).coeFn_toLp (p := 2) (by norm_num) volume] with x h1 h2 h3
  rw [h1,h2,h3,translateSchwartz_apply]

def translationPhase {n : ℕ} (y : DVec n) : ActualSymbol n where
  m ξ := Complex.exp ((2*Real.pi*inner ℝ y ξ:ℝ)*Complex.I)
  C := 1
  measurable := by fun_prop
  bound ξ := by rw [Complex.norm_exp]; simp

lemma translateFourier_integral {n : ℕ} (y : DVec n) (f : DInput n) (ξ : DVec n) :
    𝓕 (fun x=>f (x+y)) ξ=(translationPhase y).m ξ*𝓕 f ξ := by
  have H := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    (volume:Measure (DVec n)) (innerₗ (DVec n)) f y) ξ
  simpa [translationPhase,Real.fourierChar_apply,Circle.smul_def,smul_eq_mul,FourierTransform.fourier, Real.instFourierTransform] using! H

/-- Exact Fourier translation formula on the genuine completed L² space. -/
theorem actualTranslate_eq_multiplier {n : ℕ} (y : DVec n) (f : ActualL2 n) :
    actualTranslate y f=actualFourierMultiplier (translationPhase y) f := by
  have hC : Continuous (actualFourierMultiplier (translationPhase y)) :=
    ((actualFourierMultiplierLM (translationPhase y)).mkContinuous 1 (fun f=>by
      simpa [translationPhase] using! actualFourierMultiplier_norm_le (translationPhase y) f)).continuous
  refine actualSchwartz_dense.induction_on f (isClosed_eq (actualTranslate y).continuous hC) ?_
  intro u
  change actualTranslate y (schwartzEmbed n u)=actualFourierMultiplier (translationPhase y) (schwartzEmbed n u)
  apply (actualFourierL2 n).injective
  rw [actualTranslate_schwartz,actualFourierL2_on_schwartz]
  apply Lp.ext
  filter_upwards [(SchwartzMap.fourierTransformCLM ℂ (translateSchwartz y u)).coeFn_toLp (p := 2) (by norm_num) volume,
    actualFourierMultiplier_freq_ae (translationPhase y) (schwartzEmbed n u),
    show (actualFourierL2 n (schwartzEmbed n u):DVec n→ℂ)=ᵐ[volume] (SchwartzMap.fourierTransformCLM ℂ u) by
      rw [actualFourierL2_on_schwartz]; exact (SchwartzMap.fourierTransformCLM ℂ u).coeFn_toLp (p := 2) (by norm_num) volume] with ξ h1 h2 h3
  change ((SchwartzMap.fourierTransformCLM ℂ (translateSchwartz y u)).toLp 2 volume : DVec n→ℂ) ξ=_ 
  rw [h1,h2,h3]
  change 𝓕 (fun x=>u (x+y)) ξ=(translationPhase y).m ξ*𝓕 (⇑u) ξ
  exact translateFourier_integral y u ξ

end
end R411

end

/-! ## R411.FourierIntegralBridge -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

/-- The completed Euclidean Fourier map agrees with the ordinary Fourier
integral whenever the physical function and its integral transform are L². -/
theorem actualFourierL2_eq_integral {n : ℕ} {f : DInput n}
    (hf : Integrable f) (hf2 : MemLp f 2 volume)
    (hF2 : MemLp (𝓕 f) 2 volume) :
    actualFourierL2 n (hf2.toLp f)=hF2.toLp (𝓕 f) := by
  apply (actualFourierL2 n).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply ext_inner_left ℂ
  intro v
  refine actualSchwartz_dense.induction_on v
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) ?_
  intro h
  change inner ℂ (schwartzEmbed n h) (hf2.toLp f)=
    inner ℂ (schwartzEmbed n h) ((actualFourierL2 n).symm (hF2.toLp (𝓕 f)))
  rw [← (actualFourierL2 n).inner_map_map (schwartzEmbed n h)
    ((actualFourierL2 n).symm (hF2.toLp (𝓕 f))),
    LinearIsometryEquiv.apply_symm_apply,actualFourierL2_on_schwartz]
  simp only [L2.inner_def, RCLike.inner_apply]
  have hphys : (∫ x, hf2.toLp f x * star ((schwartzEmbed n h) x)) =
      ∫ x, f x * star (h x) := by
    apply integral_congr_ae
    filter_upwards [hf2.coeFn_toLp,h.coeFn_toLp (p := 2) (by norm_num) volume] with x h1 h2
    change hf2.toLp f x * star (h.toLp 2 volume x)=_
    rw [h1,h2]
  let H := SchwartzMap.fourierTransformCLM ℂ h
  have hfreq : (∫ ξ, hF2.toLp (𝓕 f) ξ * star ((schwartzEmbed n H) ξ)) =
      ∫ ξ, 𝓕 f ξ * star (𝓕 (⇑h) ξ) := by
    apply integral_congr_ae
    filter_upwards [hF2.coeFn_toLp,H.coeFn_toLp (p := 2) (by norm_num) volume] with ξ h1 h2
    change hF2.toLp (𝓕 f) ξ * star (H.toLp 2 volume ξ)=_
    rw [h1,h2]
    rfl
  change (∫ x, hf2.toLp f x * star ((schwartzEmbed n h) x)) =
      ∫ ξ, hF2.toLp (𝓕 f) ξ * star ((schwartzEmbed n H) ξ)
  rw [hphys,hfreq]
  have hH : Integrable (𝓕 (⇑h)) := H.integrable
  have hHc : Integrable (fun ξ=> star (𝓕 (⇑h) ξ)) :=
    hH.norm.mono' H.continuous.star.aestronglyMeasurable (by filter_upwards; simp)
  rw [actual_fourier_bilinear hf hHc]
  congr 1
  funext x
  rw [actual_fourier_conj_inverse, Continuous.fourierInv_fourier_eq h.continuous h.integrable hH]

end
end R411

end
