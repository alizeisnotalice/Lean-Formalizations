module

public import Mathlib
public import GridSqrt

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Classical

namespace PalomarQ21

abbrev Point (n : ℕ) := Fin n → ℝ

/-- Closed centered cube of side b. -/
def cube {n : ℕ} (x : Point n) (b : ℝ) : Set (Point n) :=
  {y | ∀ i, |y i - x i| ≤ b / 2}

def average {n : ℕ} (μ : Measure (Point n)) (x : Point n) (b : ℝ) : ℝ≥0∞ :=
  μ (cube x b) / (ENNReal.ofReal b) ^ n

def maximal {n : ℕ} (f : Point n → ℝ) (x : Point n) : ℝ≥0∞ :=
  ⨆ b : ℝ, ⨆ (_ : 0 < b),
    average ((volume : Measure (Point n)).withDensity (fun y => ENNReal.ofReal |f y|)) x b

/-- Optimal weak (1,1) constant, with a strict superlevel set. -/
def weakConstant (n : ℕ) : ℝ≥0∞ :=
  sInf {C : ℝ≥0∞ | ∀ f : Point n → ℝ, Integrable f volume →
    ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t * volume {x | ENNReal.ofReal t < maximal f x} ≤
        C * (∫⁻ y, ENNReal.ofReal |f y| ∂volume)}

def ell : ℝ := Real.log 2

def L (q : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt (2 * Real.pi))) *
    ∫ p in (0 : ℝ)..q, (1 - ell * p) / Real.sqrt (p * (1 - p))

def a (m : ℕ) : ℝ := 1 - 1 / (m : ℝ)

def P (m : ℕ) : ℝ := 2 * a m - 1 / ell

def scaleIndex (n m : ℕ) : ℕ := ⌊(n : ℝ) * P m⌋₊

def frac (n j : ℕ) : ℝ := (j : ℝ) / n

def side (n j : ℕ) : ℝ := (2 : ℝ) ^ frac n j

def level (n m : ℕ) : ℝ≥0∞ := ((m : ℝ≥0∞) ^ n)⁻¹

def site {n m : ℕ} (d : Point n) (k : Fin n → Fin m) : Point n :=
  fun i => ((k i).val : ℝ) * d i

def grid {n : ℕ} (m : ℕ) (d : Point n) : Measure (Point n) :=
  level n m • (∑ k : Fin n → Fin m, Measure.dirac (site d k))

/-- One spacing vector d for all j. The finite maximum may equal the level. -/
def gridConstant (n m : ℕ) : ℝ≥0∞ :=
  ⨆ d : Point n, ⨆ (_ : ∀ i, d i ∈ Set.Icc (1 : ℝ) ((2 : ℝ) ^ P m)),
    level n m * volume {x | ∃ j : ℕ, j ≤ scaleIndex n m ∧
      level n m ≤ average (grid m d) x (side n j)}

namespace Bridge

theorem mem_interval (y x b : ℝ) :
    |y - x| ≤ b / 2 ↔ y ∈ Set.Icc (x - b / 2) (x + b / 2) := by
  rw [abs_le, Set.mem_Icc]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem cube_eq {n : ℕ} (x : Point n) (b : ℝ) :
    cube x b = GridSqrt.cube b x := by
  ext y
  simp only [cube, Set.mem_ofPred_eq, GridSqrt.cube, Set.mem_univ_pi, mem_interval]

theorem average_eq {n : ℕ} (μ : Measure (Point n)) (x : Point n) {b : ℝ} (hb : 0 < b) :
    average μ x b = GridSqrt.measureAverage μ b x := by
  rw [average, cube_eq, GridSqrt.measureAverage, ENNReal.ofReal_pow hb.le]

theorem maximal_eq {n : ℕ} {f : Point n → ℝ} (hf : Integrable f volume) :
    maximal f = GridSqrt.maximal f := by
  funext x
  unfold maximal GridSqrt.maximal
  refine iSup_congr fun b => iSup_congr fun hb => ?_
  rw [average_eq _ _ hb, GridSqrt.measureAverage, GridSqrt.functionAverage,
    withDensity_apply _ (GridSqrt.cube_measurable b x),
    ENNReal.ofReal_div_of_pos (pow_pos hb _),
    ofReal_integral_eq_lintegral_ofReal hf.abs.restrict (ae_of_all _ fun _ => abs_nonneg _)]

theorem best_le (n : ℕ) : GridSqrt.best n ≤ weakConstant n := by
  unfold weakConstant GridSqrt.best
  refine le_sInf fun C hC => iInf₂_le C ?_
  intro f hf t ht
  have h := hC f hf t ht
  rw [maximal_eq hf,
    ← ofReal_integral_eq_lintegral_ofReal hf.abs (ae_of_all _ fun _ => abs_nonneg _)] at h
  exact h

theorem inv_nat {m : ℕ} (hm : 4 ≤ m) :
    (m : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((m : ℝ)⁻¹) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [ENNReal.ofReal_inv_of_pos hm', ENNReal.ofReal_natCast]

theorem level_eq (n : ℕ) {m : ℕ} (hm : 4 ≤ m) :
    level n m = GridSqrt.weight n m := by
  rw [level, GridSqrt.weight,
    ENNReal.ofReal_pow (inv_nonneg.mpr (Nat.cast_nonneg m)), ← inv_nat hm, ENNReal.inv_pow]

theorem grid_eq {n m : ℕ} (hm : 4 ≤ m) (d : Point n) :
    grid m d = GridSqrt.gridMeasure m d := by
  simp only [grid, level_eq n hm, Finset.smul_sum, GridSqrt.gridMeasure]
  rfl

theorem gridConstant_eq (n : ℕ) {m : ℕ} (hm : 4 ≤ m) :
    gridConstant n m = GridSqrt.gridBest n m := by
  have havg (d x : Point n) (j : ℕ) :
      average (grid m d) x (side n j) =
        GridSqrt.measureAverage (GridSqrt.gridMeasure m d) (GridSqrt.side n j) x := by
    rw [grid_eq hm]
    exact average_eq _ _ (GridSqrt.side_pos n j)
  unfold gridConstant GridSqrt.gridBest GridSqrt.gridLevel
  simp only [level_eq n hm, havg, GridSqrt.validSpacing, scaleIndex, GridSqrt.lastScale,
    P, GridSqrt.P, a, GridSqrt.a, ell, GridSqrt.ell]

end Bridge

/-- Theorem 1.1. -/
theorem centered_cube_lower_bound :
    ENNReal.ofReal (L (2 - 1 / ell)) ≤
      liminf (fun n : ℕ => weakConstant n / ENNReal.ofReal (Real.sqrt n)) atTop ∧
    28838 / 100000 < L (2 - 1 / ell) := by
  constructor
  · refine GridSqrt.paper_theorem_1_1.1.trans (GridSqrt.enn_liminf_mono ?_)
    exact Eventually.of_forall fun n => ENNReal.div_le_div_right (Bridge.best_le n) _
  · rw [show (28838 / 100000 : ℝ) = 0.28838 by norm_num]
    exact GridSqrt.paper_theorem_1_1.2

/-- Theorem 1.2. -/
theorem finite_grid_lower_bound (m : ℕ) (hm : 4 ≤ m) :
    ENNReal.ofReal (L (P m)) ≤
      liminf (fun n : ℕ => gridConstant n m / ENNReal.ofReal (Real.sqrt n)) atTop ∧
    9515 / 100000 < L (P 4) := by
  constructor
  · simp_rw [Bridge.gridConstant_eq _ hm]
    exact GridSqrt.paper_theorem_1_2.1 m hm
  · rw [show (9515 / 100000 : ℝ) = 0.09515 by norm_num]
    exact GridSqrt.paper_theorem_1_2.2

/-- One trial per coordinate consists of (S, index of grid site, unit-side noise). -/
abbrev Trial (n m : ℕ) := Fin n → ℝ × Fin m × ℝ

def logSpacingLaw (m : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * a m * ell)) • Measure.dirac (0 : ℝ) +
  ENNReal.ofReal (1 / (2 * a m)) • (volume.restrict (Set.Ioo (0 : ℝ) (P m)))

def indexLaw (m : ℕ) : Measure (Fin m) :=
  (m : ℝ≥0∞)⁻¹ • (∑ k : Fin m, Measure.dirac k)

def unitNoise : Measure ℝ := volume.restrict (Set.Icc (-(1 : ℝ) / 2) (1 / 2))

def law (n m : ℕ) : Measure (Trial n m) :=
  Measure.pi (fun _ : Fin n => (logSpacingLaw m).prod ((indexLaw m).prod unitNoise))

def spacing {n m : ℕ} (ω : Trial n m) (i : Fin n) : ℝ := (2 : ℝ) ^ (ω i).1

/-- The sampling side is always b_j, even for tests at larger sides. -/
def center {n m : ℕ} (j : ℕ) (ω : Trial n m) (i : Fin n) : ℝ :=
  ((ω i).2.1.val : ℝ) * spacing ω i + side n j * (ω i).2.2

def hits {n m : ℕ} (j : ℕ) (b : ℝ) (ω : Trial n m) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun k : Fin m =>
    |(k.val : ℝ) * spacing ω i - center j ω i| ≤ b / 2)).card

def doubles {n m : ℕ} (j : ℕ) (ω : Trial n m) : Finset (Fin n) :=
  Finset.univ.filter (fun i => hits j (side n j) ω i = 2)

def conditionEvent {n : ℕ} (m j : ℕ) (D : Finset (Fin n)) : Set (Trial n m) :=
  {ω | doubles j ω = D}

def conditionalLaw {n : ℕ} (m j : ℕ) (D : Finset (Fin n)) : Measure (Trial n m) :=
  let E := conditionEvent m j D
  ((law n m) E)⁻¹ • (law n m).restrict E

/-- Number of coordinates single at b_j and double by b_(j+h). -/
def arrivals {n m : ℕ} (j h : ℕ) (ω : Trial n m) : ℕ :=
  (Finset.univ.filter (fun i =>
    hits j (side n j) ω i = 1 ∧ hits j (side n (j + h)) ω i = 2)).card

def z (u : ℝ) : ℝ := (1 + (2 : ℝ) ^ u) / 2

def F (p u : ℝ) : ℝ := z u * (Real.log (z u) / ell) + p * (z u - 1)

def rate (p : ℝ) : ℝ := (1 + ell * p) / 2

def rho (m : ℕ) : ℝ := a m * ((2 : ℝ) ^ P m - 1) / P m

def binomialMass (r k : ℕ) (q : ℝ) : ℝ :=
  if k ≤ r then (Nat.choose r k : ℝ) * q ^ k * (1 - q) ^ (r - k) else 0

namespace Bridge

theorem index_eq {m : ℕ} (hm : 4 ≤ m) : indexLaw m = GridSqrt.siteLaw m := by
  rw [indexLaw, inv_nat hm, Finset.smul_sum, GridSqrt.siteLaw]

theorem unit_eq : unitNoise = GridSqrt.noiseLaw 1 := by
  simp [unitNoise, GridSqrt.noiseLaw]

/-- Push the uniform unit interval forward to the sampling interval of side b. -/
theorem rescale_noise {b : ℝ} (hb : 0 < b) :
    MeasurePreserving (fun x : ℝ => b * x) (GridSqrt.noiseLaw 1) (GridSqrt.noiseLaw b) := by
  have hpre : (fun x : ℝ => b * x) ⁻¹' Set.Icc (-b / 2) (b / 2) =
      Set.Icc (-(1 : ℝ) / 2) (1 / 2) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Icc]
    rw [show -b / 2 = b * (-1 / 2) by ring, show b / 2 = b * (1 / 2) by ring,
      mul_le_mul_iff_right₀ hb, mul_le_mul_iff_right₀ hb]
  have hmul : Measurable (fun x : ℝ => b * x) := measurable_const.mul measurable_id
  refine ⟨hmul, ?_⟩
  rw [← unit_eq, unitNoise, ← hpre, ← Measure.restrict_map hmul measurableSet_Icc,
    Real.map_volume_mul_left hb.ne', abs_of_pos (inv_pos.mpr hb), Measure.restrict_smul,
    GridSqrt.noiseLaw]

/-- Keep the spacing and site fixed. Only the third coordinate changes units. -/
def rescaleCoord (m : ℕ) (b : ℝ) (hb : 0 < b) :
    GridSqrt.CoordRaw m ≃ᵐ GridSqrt.CoordRaw m :=
  (MeasurableEquiv.refl ℝ).prodCongr
    ((MeasurableEquiv.refl (Fin m)).prodCongr (MeasurableEquiv.mulLeft₀ b hb.ne'))

def rescale (n m j : ℕ) : Trial n m ≃ᵐ GridSqrt.RawGrid n m :=
  MeasurableEquiv.piCongrRight (fun _ : Fin n =>
    rescaleCoord m (GridSqrt.side n j) (GridSqrt.side_pos n j))

theorem rescale_coord_preserving {m : ℕ} (hm : 4 ≤ m) {b : ℝ} (hb : 0 < b) :
    MeasurePreserving (rescaleCoord m b hb) (GridSqrt.coordLaw m 1) (GridSqrt.coordLaw m b) := by
  let _ := GridSqrt.spacing_probability hm
  let _ : IsProbabilityMeasure (GridSqrt.siteLaw m) := ⟨GridSqrt.site_mass (by omega)⟩
  let _ : IsProbabilityMeasure (GridSqrt.noiseLaw 1) := ⟨GridSqrt.noise_mass one_pos⟩
  exact (MeasurePreserving.id (GridSqrt.spacingLaw m)).prod
    ((MeasurePreserving.id (GridSqrt.siteLaw m)).prod (rescale_noise hb))

theorem rescale_preserving {m : ℕ} (hm : 4 ≤ m) (n j : ℕ) :
    MeasurePreserving (rescale n m j) (law n m) (GridSqrt.jointLaw n m j) := by
  let _ : ∀ _ : Fin n, IsProbabilityMeasure (GridSqrt.coordLaw m (GridSqrt.side n j)) :=
    fun _ => GridSqrt.coordLaw_probability hm (GridSqrt.side_pos n j)
  unfold law
  simp only [index_eq hm, unit_eq]
  exact measurePreserving_pi (α := fun _ : Fin n => GridSqrt.CoordRaw m)
    (β := fun _ : Fin n => GridSqrt.CoordRaw m)
    (fun _ => GridSqrt.coordLaw m 1) (fun _ => GridSqrt.coordLaw m (GridSqrt.side n j))
    (f := fun _ => rescaleCoord m (GridSqrt.side n j) (GridSqrt.side_pos n j))
    (fun _ => rescale_coord_preserving hm (GridSqrt.side_pos n j))

theorem eval_preserving {m : ℕ} (hm : 4 ≤ m) {n : ℕ} (j : ℕ) (i : Fin n) :
    MeasurePreserving (Function.eval i) (GridSqrt.jointLaw n m j)
      (GridSqrt.coordLaw m (GridSqrt.side n j)) := by
  exact @measurePreserving_eval (Fin n) (fun _ => GridSqrt.CoordRaw m)
    inferInstance (fun _ => inferInstance) (fun _ => GridSqrt.coordLaw m (GridSqrt.side n j))
    (fun _ => GridSqrt.coordLaw_probability hm (GridSqrt.side_pos n j)) i

theorem hits_eq {n m : ℕ} (j : ℕ) (b : ℝ) (ω : Trial n m) (i : Fin n) :
    hits j b ω i = GridSqrt.rawCapture b (rescale n m j ω i) := by
  unfold hits GridSqrt.rawCapture GridSqrt.capture GridSqrt.sites
  apply congrArg Finset.card
  apply Finset.ext
  intro k
  simp only [Finset.mem_filter, mem_interval]
  rfl

theorem condition_eq {n : ℕ} (m j : ℕ) (D : Finset (Fin n)) :
    conditionEvent m j D = rescale n m j ⁻¹' {w | GridSqrt.doubleCoords j w = D} := by
  ext ω
  simp only [conditionEvent, Set.mem_ofPred_eq, Set.mem_preimage, doubles,
    GridSqrt.doubleCoords, hits_eq]
  rfl

theorem condition_mass {n m j : ℕ} (hn : 0 < n) (hm : 4 ≤ m) (hj : j ≤ scaleIndex n m)
    (hp : 0 < frac n j) (D : Finset (Fin n)) :
    0 < (law n m) (conditionEvent m j D) ∧ (law n m) (conditionEvent m j D) < ⊤ := by
  rw [condition_eq, (rescale_preserving hm n j).measure_preimage_equiv]
  let _ : IsProbabilityMeasure (GridSqrt.jointLaw n m j) := GridSqrt.jointLaw_probability hm
  let _ : IsProbabilityMeasure (GridSqrt.conditionedLaw n m j D) :=
    GridSqrt.conditioned_grid_probability hn hm hj hp D
  refine ⟨pos_iff_ne_zero.mpr ?_, measure_lt_top _ _⟩
  intro hz
  exact IsProbabilityMeasure.ne_zero (GridSqrt.conditionedLaw n m j D)
    (ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hz)

theorem rescale_conditional {n m : ℕ} (hm : 4 ≤ m) (j : ℕ) (D : Finset (Fin n)) :
    MeasurePreserving (rescale n m j) (conditionalLaw m j D)
      (GridSqrt.conditionedLaw n m j D) := by
  have h := rescale_preserving hm n j
  refine ⟨h.measurable, ?_⟩
  simp only [conditionalLaw, GridSqrt.conditionedLaw, ProbabilityTheory.cond]
  rw [condition_eq, h.measure_preimage_equiv, Measure.map_smul _ h.measurable.aemeasurable,
    ← (rescale n m j).restrict_map, h.map_eq]

theorem transition_eq {m : ℕ} (hm : 4 ≤ m) {n : ℕ} (j : ℕ) (u : ℝ) (i : Fin n) :
    ((law n m) {ω | hits j (side n j) ω i = 1 ∧
      hits j (side n j * (2 : ℝ) ^ u) ω i = 2}).toReal =
    (GridSqrt.coordLaw m (GridSqrt.side n j)).real (GridSqrt.transitionEvent m (frac n j) u) := by
  have he : MeasurableSet (GridSqrt.transitionEvent m (frac n j) u) := by
    unfold GridSqrt.transitionEvent
    exact ((GridSqrt.rawCapture_measurable m (side n j)) (measurableSet_singleton 1)).inter
      ((GridSqrt.rawCapture_measurable m ((2 : ℝ) ^ (frac n j + u))) (measurableSet_singleton 2))
  have heq : {ω : Trial n m | hits j (side n j) ω i = 1 ∧
      hits j (side n j * (2 : ℝ) ^ u) ω i = 2} =
      rescale n m j ⁻¹' (Function.eval i ⁻¹' GridSqrt.transitionEvent m (frac n j) u) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hits_eq, GridSqrt.transitionEvent,
      Function.eval, side, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  rw [heq, (rescale_preserving hm n j).measure_preimage_equiv,
    (eval_preserving hm j i).measure_preimage he.nullMeasurableSet, Measure.real]

/-- The count of new doubles agrees with the single-to-double count simultaneously
for every later scale. Only the initial coordinate needs the support bound. -/
theorem arrivals_ae {n m j : ℕ} (hn : 0 < n) (hm : 4 ≤ m) (hj : j ≤ scaleIndex n m)
    (D : Finset (Fin n)) :
    ∀ᵐ ω ∂conditionalLaw m j D, ∀ h : ℕ,
      arrivals j h ω = GridSqrt.newCount j h (rescale n m j ω) := by
  have hs : ∀ᵐ w ∂GridSqrt.jointLaw n m j, ∀ i : Fin n,
      GridSqrt.rawCapture (GridSqrt.side n j) (w i) = 1 ∨
      GridSqrt.rawCapture (GridSqrt.side n j) (w i) = 2 := by
    refine ae_all_iff.mpr fun i => ?_
    exact (eval_preserving hm j i).quasiMeasurePreserving.ae
      (GridSqrt.raw_capture_one_or_two hm (GridSqrt.pAt_nonneg n j)
        (GridSqrt.pAt_le_P hn hm hj))
  have hcond : GridSqrt.conditionedLaw n m j D ≪ GridSqrt.jointLaw n m j :=
    ProbabilityTheory.cond_absolutelyContinuous
  have hs' := hs.filter_mono hcond.ae_le
  filter_upwards [(rescale_conditional hm j D).quasiMeasurePreserving.ae hs'] with ω hω h
  unfold arrivals GridSqrt.newCount
  apply congrArg Finset.card
  ext i
  have hside (k : ℕ) : side n k = GridSqrt.side n k := rfl
  simp only [Finset.mem_sdiff, GridSqrt.doubleCoords, Finset.mem_filter, Finset.mem_univ,
    true_and, hits_eq, hside]
  rcases hω i with h1 | h2
  · simp [h1]
  · simp [h2]

theorem event_eq {n m j : ℕ} (hn : 0 < n) (hm : 4 ≤ m) (hj : j ≤ scaleIndex n m)
    (D : Finset (Fin n)) (E : (ℕ → ℕ) → Prop) :
    ((conditionalLaw m j D) {ω | E (fun h => arrivals j h ω)}).toReal =
    (GridSqrt.conditionedLaw n m j D).real {w | E (fun h => GridSqrt.newCount j h w)} := by
  rw [Measure.real, ← (rescale_conditional hm j D).measure_preimage_equiv]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [arrivals_ae hn hm hj D] with ω hω
  exact (congrArg E (funext hω)).to_iff

theorem mean_eq {n m j : ℕ} (hn : 0 < n) (hm : 4 ≤ m) (hj : j ≤ scaleIndex n m)
    (D : Finset (Fin n)) (h : ℕ) :
    (∫ ω, (arrivals j h ω : ℝ) ∂conditionalLaw m j D) =
    (∫ w, (GridSqrt.newCount j h w : ℝ) ∂GridSqrt.conditionedLaw n m j D) := by
  rw [← (rescale_conditional hm j D).map_eq, integral_map_equiv]
  apply integral_congr_ae
  filter_upwards [arrivals_ae hn hm hj D] with ω hω
  exact congrArg (fun k : ℕ => (k : ℝ)) (hω h)

theorem binomial_eq (r k : ℕ) (q : ℝ) :
    binomialMass r k q = GridSqrt.binWeight r q k := by
  by_cases hk : k ≤ r
  · simp [binomialMass, hk, GridSqrt.binWeight]
  · simp [binomialMass, hk, GridSqrt.binWeight, Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]

end Bridge

/-- Lemma 3.1. The same quadratic remainder bound works throughout the interval. -/
theorem transition_probability (m : ℕ) (hm : 4 ≤ m)
    (l r : ℝ) (hl : 0 < l) (hlr : l ≤ r) (hr : r < P m) :
    rho m < 1 ∧
    ∃ C : ℝ, 0 < C ∧ ∀ n j : ℕ, 0 < n → j ≤ scaleIndex n m →
      frac n j ∈ Set.Icc l r →
      (∀ u : ℝ, u ∈ Set.Icc 0 (P m - frac n j) →
        (∀ i : Fin n, ((law n m) {ω | hits j (side n j) ω i = 1 ∧
          hits j (side n j * (2 : ℝ) ^ u) ω i = 2}).toReal = F (frac n j) u) ∧
        |F (frac n j) u - rate (frac n j) * u| ≤ C * u ^ 2 ∧
        F (frac n j) u ≤ a m * ((2 : ℝ) ^ u - 1) ∧
        a m * ((2 : ℝ) ^ u - 1) ≤ rho m * u) ∧
      (∀ D : Finset (Fin n), D.card = j →
        0 < (law n m) (conditionEvent m j D) ∧
        (law n m) (conditionEvent m j D) < ⊤ ∧
        ∀ h : ℕ, h ≤ scaleIndex n m - j →
          (∀ k : ℕ, ((conditionalLaw m j D) {ω | arrivals j h ω = k}).toReal =
            binomialMass (n - j) k (F (frac n j) (frac n h) / (1 - frac n j))) ∧
          (∫ ω, (arrivals j h ω : ℝ) ∂(conditionalLaw m j D)) =
            (n : ℝ) * F (frac n j) (frac n h)) := by
  refine ⟨(GridSqrt.rho_bounds hm).2, 2, by norm_num, ?_⟩
  intro n j hn hj hp
  have hp0 : 0 < frac n j := hl.trans_le hp.1
  constructor
  · intro u hu
    have hpu : frac n j + u ≤ P m := by linarith [hu.2]
    obtain ⟨hprob, hquad, hbound, hsec, _⟩ :=
      GridSqrt.paper_lemma_3_1_transition hm hp0.le hu.1 hpu
    refine ⟨?_, hquad, hbound, hsec⟩
    intro i
    exact (Bridge.transition_eq hm j u i).trans hprob
  · intro D hD
    obtain ⟨hpos, hfin⟩ := Bridge.condition_mass hn hm hj hp0 D
    refine ⟨hpos, hfin, ?_⟩
    intro h hh
    have hjh : j + h ≤ scaleIndex n m := by omega
    obtain ⟨hpmf, hmean⟩ := GridSqrt.paper_lemma_3_1_conditional hn hm hjh hp0 D hD
    refine ⟨?_, (Bridge.mean_eq hn hm hj D h).trans hmean⟩
    intro k
    rw [Bridge.binomial_eq]
    exact (Bridge.event_eq hn hm hj D (fun c => c h = k)).trans (hpmf k)

def horizon (n : ℕ) : ℕ := ⌊Real.sqrt n⌋₊

def gamma (C : ℝ) (n j : ℕ) : ℝ :=
  rate (frac n j) + C * (horizon n : ℝ) / n

/-- Lemma 3.2. Both the constant and the threshold in n are uniform in j and D. -/
theorem short_range_ballot (m : ℕ) (hm : 4 ≤ m)
    (l r : ℝ) (hl : 0 < l) (hlr : l ≤ r) (hr : r < P m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j ≤ scaleIndex n m →
      frac n j ∈ Set.Icc l r → ∀ D : Finset (Fin n), D.card = j →
      gamma C n j < 1 ∧
      1 - gamma C n j ≤ ((conditionalLaw m j D)
        {ω | ∀ h : ℕ, 1 ≤ h → h ≤ horizon n → arrivals j h ω < h}).toReal := by
  refine ⟨2, by norm_num, ?_⟩
  filter_upwards [GridSqrt.paper_lemma_3_2 hm hl hr hlr, eventually_gt_atTop (0 : ℕ)]
    with n hballot hn j hj hp D hD
  obtain ⟨hsmall, hprob⟩ := hballot j hp D hD
  have hγ : gamma 2 n j = GridSqrt.shortGamma n j (GridSqrt.halfWindow n) := by
    rw [gamma, mul_div_assoc]
    rfl
  rw [hγ]
  refine ⟨hsmall, ?_⟩
  exact hprob.trans_eq (Bridge.event_eq hn hm hj D
    (fun c => ∀ h : ℕ, 1 ≤ h → h ≤ horizon n → c h < h)).symm

/-- Lemma 3.3. Uniform little-o, with a strict lower cutoff and inclusive upper cutoff. -/
theorem long_range_tail (m : ℕ) (hm : 4 ≤ m)
    (l r : ℝ) (hl : 0 < l) (hlr : l ≤ r) (hr : r < P m) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j ≤ scaleIndex n m →
      frac n j ∈ Set.Icc l r → ∀ D : Finset (Fin n), D.card = j →
      ((conditionalLaw m j D) {ω | ∃ h : ℕ, horizon n < h ∧ h ≤ scaleIndex n m - j ∧
        h ≤ arrivals j h ω}).toReal < ε := by
  intro ε hε
  filter_upwards [GridSqrt.paper_lemma_3_3 hm ε hε, eventually_gt_atTop (0 : ℕ)]
    with n htail hn j hj hp D hD
  have hlim := htail j D (hl.trans_le hp.1) hD
  have hbound (h : ℕ) : h ≤ scaleIndex n m - j ↔ j + h ≤ scaleIndex n m := by omega
  simp only [hbound]
  exact (Bridge.event_eq hn hm hj D
    (fun c => ∃ h : ℕ, horizon n < h ∧ j + h ≤ scaleIndex n m ∧ h ≤ c h)).trans_lt hlim

end PalomarQ21

end
