module

public import Mathlib
public import R466
public import R466Transfer
public import R466.ActualCDNoEmbedding
public import R466.ActualCDHardyReceiver

/-!
# Simple interpolation in polydisc Hardy spaces

Comparison proofs for Hexagon 2612.08010v1. All integrals
and sums defining powers of norms use extended nonnegative reals.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal ComplexConjugate Classical

namespace PTZ.R466

/-- One angular coordinate, measured in turns. -/
abbrev Angle := AddCircle (1 : ℝ)

/-- Ambient complex coordinates. Only the open polydisc is used for function values. -/
abbrev Point (d : ℕ) := Fin d → ℂ

/-- Distinguished boundary in angular coordinates. -/
abbrev Boundary (d : ℕ) := Fin d → Angle

/-- Product of normalized Haar measures on the angular circles. -/
def boundaryMeasure (d : ℕ) : Measure (Boundary d) :=
  Measure.pi (fun _ : Fin d => @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)

/-- Open polydisc. -/
def polydisc (d : ℕ) : Set (Point d) := {z | ∀ j, ‖z j‖ < 1}

/-- Product planar area restricted to the polydisc, normalized in each coordinate. -/
def area (d : ℕ) : Measure (Point d) :=
  Measure.pi (fun _ : Fin d =>
    ENNReal.ofReal (1 / Real.pi) • (volume : Measure ℂ).restrict {w | ‖w‖ < 1})

variable {d : ℕ} {ι : Type*}

/-- Finite or countable distinct nodes when the index type is countable. -/
def nodes (z : ι → Point d) : Prop :=
  Function.Injective z ∧ ∀ i, z i ∈ polydisc d

/-- Boundary point at the given angle. -/
def phase (θ : Angle) : ℂ := (AddCircle.toCircle θ : ℂ)

/-- Analyticity on the polydisc. -/
def holomorphic (f : Point d → ℂ) : Prop := DifferentiableOn ℂ f (polydisc d)

/-- Separate harmonicity on each complex coordinate disc. -/
def separatelyHarmonic (f : Point d → ℂ) : Prop :=
  ∀ z ∈ polydisc d, ∀ j : Fin d,
    InnerProductSpace.HarmonicOnNhd (fun w : ℂ => f (Function.update z j w))
      {w : ℂ | ‖w‖ < 1}

/-- The s-th power of a complex modulus as an extended nonnegative real. -/
def power (s : ℝ) (w : ℂ) : ℝ≥0∞ := ENNReal.ofReal (‖w‖ ^ s)

/-- Radial Hardy norm or quasi-norm raised to s. -/
def hardy (s : ℝ) (f : Point d → ℂ) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r) (_ : r < 1),
    ∫⁻ θ, power s (f (fun j => (r : ℂ) * phase (θ j))) ∂boundaryMeasure d

/-- Interior Bergman norm or quasi-norm raised to s. -/
def bergman (s : ℝ) (f : Point d → ℂ) : ℝ≥0∞ :=
  ∫⁻ z, power s (f z) ∂area d

/-- Hardy node weight. -/
def a (z : Point d) : ℝ := ∏ j, (1 - ‖z j‖ ^ 2)

/-- Bergman node weight. -/
def b (z : Point d) : ℝ := ∏ j, (1 - ‖z j‖ ^ 2) ^ 2

/-- The actual Szegő kernel on the distinguished boundary. -/
def szego (z : Point d) (θ : Boundary d) : ℂ :=
  ∏ j, (1 - conj (z j) * phase (θ j))⁻¹

/-- Normalized trace with the indicated node weight. -/
def trace (W : Point d → ℝ) (z : ι → Point d) (p : ℝ) (f : Point d → ℂ) (i : ι) : ℂ :=
  ((W (z i) ^ (1 / p) : ℝ) : ℂ) * f (z i)

/-- Sequence norm raised to p, infinite when the data are outside ℓᵖ. -/
def sequencePower (p : ℝ) (v : ι → ℂ) : ℝ≥0∞ := ∑' i, power p (v i)

/-- Simple interpolation prescribes arbitrary ℓᵖ data without a bound on all traces. -/
def simple (M : ℝ → (Point d → ℂ) → ℝ≥0∞) (W : Point d → ℝ) (z : ι → Point d)
    (p : ℝ) : Prop :=
  ∀ v : ι → ℂ, sequencePower p v < ⊤ →
    ∃ f, holomorphic f ∧ M p f < ⊤ ∧ trace W z p f = v

/-- Uniform cost of choosing one interpolant for each datum, with no linear choice. -/
def interpolationCost (M : ℝ → (Point d → ℂ) → ℝ≥0∞) (W : Point d → ℝ)
    (z : ι → Point d) (p C : ℝ) : Prop :=
  ∀ v : ι → ℂ, sequencePower p v < ⊤ →
    ∃ f, holomorphic f ∧ M p f < ⊤ ∧ trace W z p f = v ∧
      (M p f).toReal ^ (1 / p) ≤ C * (sequencePower p v).toReal ^ (1 / p)

/-- A bounded normalized trace on the entire analytic space that is also onto. -/
def universal (M : ℝ → (Point d → ℂ) → ℝ≥0∞) (W : Point d → ℝ)
    (z : ι → Point d) (p : ℝ) : Prop :=
  simple M W z p ∧ ∃ C : ℝ, 0 < C ∧
    ∀ f, holomorphic f → M p f < ⊤ →
      sequencePower p (trace W z p f) ≤ ENNReal.ofReal (C ^ p) * M p f

/-- Atomic Carleson inequality at exponent s, with a constant on the s-th powers. -/
def embeds (P : (Point d → ℂ) → Prop) (M : ℝ → (Point d → ℂ) → ℝ≥0∞)
    (W : Point d → ℝ) (z : ι → Point d) (s C : ℝ) : Prop :=
  ∀ f, P f → M s f < ⊤ →
    (∑' i, ENNReal.ofReal (W (z i)) * power s (f (z i))) ≤ ENNReal.ofReal C * M s f

/-- An arc is either the entire circle or a positive-length proper interval modulo one.
The endpoints of the interval may independently be present or absent. -/
def arc (I : Set Angle) (l : ℝ) : Prop :=
  (I = univ ∧ l = 1) ∨
  (0 < l ∧ l < 1 ∧ ∃ t : ℝ,
    ((fun x : ℝ => (x : Angle)) '' Ioo t (t + l)) ⊆ I ∧
    I ⊆ ((fun x : ℝ => (x : Angle)) '' Icc t (t + l)))

/-- The origin belongs only to the full-circle tent. -/
def arcTent (I : Set Angle) (l : ℝ) (w : ℂ) : Prop :=
  (I = univ ∧ ‖w‖ < 1) ∨
  (∃ θ ∈ I, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 1 - r ≤ l ∧ w = (r : ℂ) * phase θ)

/-- Union over all product rectangles contained in U. -/
def tent (U : Set (Boundary d)) (w : Point d) : Prop :=
  ∃ (I : Fin d → Set Angle) (l : Fin d → ℝ),
    (∀ j, arc (I j) (l j)) ∧ (∀ θ : Boundary d, (∀ j, θ j ∈ I j) → θ ∈ U) ∧
    ∀ j, arcTent (I j) (l j) (w j)

/-- Product Carleson test on all open subsets of the distinguished boundary. -/
def openSetBound (z : ι → Point d) (C : ℝ) : Prop :=
  ∀ U : Set (Boundary d), IsOpen U →
    (∑' i, if tent U (z i) then ENNReal.ofReal (a (z i)) else 0) ≤
      ENNReal.ofReal C * boundaryMeasure d U

/-- The three embedding and packing assertions. Only the harmonic constant varies with s. -/
def hardyBounds (z : ι → Point d) (C₀ A : ℝ) (H : ℝ → ℝ) : Prop :=
  0 < C₀ ∧ 0 < A ∧ openSetBound z C₀ ∧
  (∀ s : ℝ, 0 < s → embeds holomorphic hardy a z s A) ∧
  (∀ s : ℝ, 1 < s → 0 < H s ∧ embeds separatelyHarmonic hardy a z s (H s))

/-- Uniform average over all independent signs indexed by a finite set. -/
def signMean (J : Finset ι) (g : (↥J → Bool) → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ ε : ↥J → Bool, g ε) / (2 : ℝ≥0∞) ^ J.card

/-- A Boolean sign realized in the complex numbers. -/
def sign (u : Bool) : ℂ := if u then 1 else -1

/-- Explicit localization threshold, with β equal to 1 − q/2. -/
def eta (q : ℝ) (c A₀ : ℝ≥0) : ℝ :=
  ((c : ℝ) * (A₀ : ℝ) ^ (-q / 2)) ^ (1 / (1 - q / 2))

/-- Least Hardy norm for unweighted sign data on J, free off J. -/
def signCost (z : ι → Point d) (p : ℝ) (J : Finset ι) (ε : ↥J → Bool) : ℝ≥0∞ :=
  ⨅ (f : Point d → ℂ) (_ : holomorphic f) (_ : hardy p f < ⊤)
    (_ : ∀ i : ↥J, f (z i.val) = sign (ε i)), (hardy p f) ^ (1 / p)

/-- Total Hardy weight of a finite family. -/
def mass (z : ι → Point d) (J : Finset ι) : ℝ := ∑ i ∈ J, a (z i)

/-- A positive fraction of all sign assignments have uniformly bounded relative cost. -/
def fractionTest (z : ι → Point d) (p : ℝ) : Prop :=
  ∃ τ C : ℝ, 0 < τ ∧ 0 < C ∧ ∀ J : Finset ι, J.Nonempty →
    ENNReal.ofReal τ ≤ signMean J (fun ε =>
      if signCost z p J ε ≤ ENNReal.ofReal (C * mass z J ^ (1 / p)) then 1 else 0)

/-- A uniform positive moment bound for the finite sign interpolation cost. -/
def momentTest (z : ι → Point d) (p : ℝ) : Prop :=
  ∃ t C : ℝ, 0 < t ∧ 0 < C ∧ ∀ J : Finset ι, J.Nonempty →
    signMean J (fun ε => signCost z p J ε ^ t) ≤
      ENNReal.ofReal (C ^ t * mass z J ^ (t / p))

/-- The Chalmoukis–Dayan property cited in Remark 5.2. -/
def priorExample (z : ι → Point d) : Prop :=
  nodes z ∧ (∀ t : ℝ, 1 ≤ t → t ≤ 2 → simple hardy a z t) ∧
    (∀ t : ℝ, 1 ≤ t → ¬ ∃ C : ℝ, 0 < C ∧ embeds holomorphic hardy a z t C)

/-- The torus in the source has period one, so its volume is the probability measure. -/
theorem boundary_eq_source (d : ℕ) :
    boundaryMeasure d = _root_.R466.torusMeasure d := by
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hm : (volume : Measure Angle) = @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩ := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := 1))
  unfold boundaryMeasure _root_.R466.torusMeasure
  simp only [← hm] <;> rfl

/-- The radial supremum can be taken over the subtype of positive radii below one. -/
theorem hardy_eq_source (s : ℝ) (f : Point d → ℂ) :
    hardy s f = _root_.R466.hardyPowerIntegral d s f := by
  unfold hardy _root_.R466.hardyPowerIntegral
  rw [boundary_eq_source]
  apply le_antisymm
  · refine iSup_le fun r => iSup_le fun hr => iSup_le fun hr' => ?_
    exact le_iSup_of_le (⟨r,hr,hr'⟩ : _root_.R466.HardyRadius) le_rfl
  · refine iSup_le fun r => ?_
    exact le_iSup_of_le r.val (le_iSup_of_le r.property.1 (le_iSup_of_le r.property.2 le_rfl))

/-- Restricting product planar area to the polydisc acts coordinate by coordinate. -/
theorem area_eq_source (d : ℕ) : area d = _root_.R466.bergmanDiskMeasure d := by
  have hball : Metric.ball (0 : ℂ) 1 = {w : ℂ | ‖w‖ < 1} := by
    ext w
    simp [Metric.mem_ball, dist_zero_right]
  rw [_root_.R466.bergmanDiskMeasure, _root_.R466.polydisc_eq_pi,
    _root_.R466.bergmanMeasure, Measure.restrict_pi_pi]
  simp only [area, _root_.R466.areaMeasure, Measure.restrict_smul, hball]

/-- The integral defining the Bergman power is unchanged by the area identification. -/
theorem bergman_eq_source (s : ℝ) (f : Point d → ℂ) :
    bergman s f = _root_.R466.bergmanPowerIntegral d s f := by
  rw [bergman, area_eq_source] <;> rfl

/-- Sequence membership gives finite power for any positive real exponent. -/
theorem sequence_finite {p : ℝ} (hp : 0 < p) (v : ι → ℂ)
    (hv : Memℓp v (ENNReal.ofReal p)) : sequencePower p v < ⊤ := by
  have hr : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hp.le]
    exact hp
  have h := hv.summable hr
  rw [ENNReal.toReal_ofReal hp.le] at h
  exact h.tsum_ofReal_lt_top

/-- The normalized trace raised to the exponent has the exact atomic weights. -/
theorem trace_power (W : Point d → ℝ) (z : ι → Point d) (hw : ∀ i, 0 < W (z i))
    {p : ℝ} (hp : 0 < p) (f : Point d → ℂ) :
    sequencePower p (trace W z p f) =
      ∑' i, ENNReal.ofReal (W (z i)) * power p (f (z i)) := by
  apply tsum_congr
  intro i
  rw [trace, power, power, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (hw i).le _),
    Real.mul_rpow (Real.rpow_nonneg (hw i).le _) (norm_nonneg _),
    ← Real.rpow_mul (hw i).le, one_div_mul_cancel hp.ne', Real.rpow_one,
    ENNReal.ofReal_mul (hw i).le]

/-- At the original exponent the embedding controls every trace. -/
theorem universal_of_embedding (M : ℝ → (Point d → ℂ) → ℝ≥0∞)
    (W : Point d → ℝ) (z : ι → Point d) (hw : ∀ i, 0 < W (z i)) {p C : ℝ}
    (hp : 0 < p) (hs : simple M W z p) (hC : 0 < C)
    (he : embeds holomorphic M W z p C) : universal M W z p := by
  refine ⟨hs,C ^ (1/p), Real.rpow_pos_of_pos hC _, ?_⟩
  intro f hf hfin
  rw [trace_power W z hw hp, ← Real.rpow_mul hC.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  exact he f hf hfin

/-- A positive real choice uniformly dominates a finite extended Carleson constant. -/
theorem choose_bound (A : ℝ≥0∞) (hA : A ≠ ⊤) : ∃ C : ℝ, 0 < C ∧ A ≤ ENNReal.ofReal C := by
  refine ⟨A.toReal + 1, by positivity, ?_⟩
  calc
    A = ENNReal.ofReal A.toReal := (ENNReal.ofReal_toReal hA).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- Proposition 6.1. Product area embeddings and universality at the original exponent. -/
theorem proposition_6_1 [Countable ι] (hd : 1 ≤ d) (p : ℝ) (hp : 2 < p)
    (z : ι → Point d) (hz : nodes z) (hs : simple bergman b z p) :
    (∀ s : ℝ, 0 < s → ∃ C : ℝ, 0 < C ∧ embeds holomorphic bergman b z s C) ∧
    universal bergman b z p := by
  letI : Fact (1 ≤ p) := ⟨by linarith⟩
  have hp0 : 0 < p := by linarith
  have hsi : ∀ v : ι → ℂ, Memℓp v (ENNReal.ofReal p) →
      ∃ f : Point d → ℂ, DifferentiableOn ℂ f (_root_.R466.polydisc d 1) ∧
        _root_.R466.bergmanPowerIntegral d p f ≠ ⊤ ∧
        ∀ i, v i = ((_root_.R466.bergmanWeight (z i) ^ (1 / p) : ℝ) : ℂ) * f (z i) := by
    intro v hv
    obtain ⟨f,hf,hn,he⟩ := hs v (sequence_finite hp0 v hv)
    rw [bergman_eq_source] at hn
    exact ⟨f,hf,hn.ne,fun i => (congrFun he i).symm⟩
  obtain ⟨⟨A,hA,hbound⟩,_⟩ := _root_.R466.R466_V5_proposition_6_1_classical_analytic
    hd hp z hz.2 hz.1 hsi
  obtain ⟨C,hC,hCA⟩ := choose_bound A hA
  have he : ∀ s : ℝ, 0 < s → embeds holomorphic bergman b z s C := by
    intro s hs' f hf _
    rw [bergman_eq_source]
    exact (hbound s hs' f (_root_.R466.classical_holomorphic_is_polydiscAnalytic f hf)).trans
      (mul_le_mul_of_nonneg_right hCA bot_le)
  exact ⟨fun s hs => ⟨C,hC,he s hs⟩, universal_of_embedding bergman b z
    (fun i => _root_.R466.bergmanWeight_pos _ (hz.2 i)) hp0 hs hC (he p hp0)⟩

/-- Analytic embedding and universality clauses of Theorem 1.1, with a common analytic bound. -/
theorem hardy_analytic_and_universal [Countable ι] (hd : 1 ≤ d) (p : ℝ) (hp : 2 < p)
    (z : ι → Point d) (hz : nodes z) (hs : simple hardy a z p) :
    (∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → embeds holomorphic hardy a z s C) ∧
    universal hardy a z p := by
  letI : Fact (1 ≤ p) := ⟨by linarith⟩
  have hp0 : 0 < p := by linarith
  have hsi : ∀ v : ι → ℂ, Memℓp v (ENNReal.ofReal p) →
      ∃ f : Point d → ℂ, DifferentiableOn ℂ f (_root_.R466.polydisc d 1) ∧
        _root_.R466.hardyPowerIntegral d p f ≠ ⊤ ∧
        ∀ i, v i = ((_root_.R466.hardyWeight (z i) ^ (1 / p) : ℝ) : ℂ) * f (z i) := by
    intro v hv
    obtain ⟨f,hf,hn,he⟩ := hs v (sequence_finite hp0 v hv)
    rw [hardy_eq_source] at hn
    exact ⟨f,hf,hn.ne,fun i => (congrFun he i).symm⟩
  obtain ⟨h,_⟩ := _root_.R466.R466_V5_theorem_1_1_classical_analytic hd hp z hz.2 hz.1 hsi
  obtain ⟨A,hA,hbound⟩ := h.2.1
  obtain ⟨C,hC,hCA⟩ := choose_bound A hA
  have he : ∀ s : ℝ, 0 < s → embeds holomorphic hardy a z s C := by
    intro s hs' f hf _
    rw [hardy_eq_source]
    exact (hbound s hs' f (_root_.R466.classical_holomorphic_is_polydiscAnalytic f hf)).trans
      (mul_le_mul_of_nonneg_right hCA bot_le)
  exact ⟨⟨C,hC,he⟩, universal_of_embedding hardy a z
    (fun i => _root_.R466.hardyWeight_pos _ (hz.2 i)) hp0 hs hC (he p hp0)⟩

/-- The integer-power identity holds before taking any radial supremum or sequence sum. -/
theorem power_pow (v : ℂ) (k : ℕ) (p : ℝ) : power p (v ^ k) = power ((k : ℝ) * p) v := by
  rw [power, power, _root_.R466.norm_pow_rpow]

/-- Hardy powers agree exactly under integer powers of the function. -/
theorem hardy_pow (f : Point d → ℂ) (k : ℕ) (p : ℝ) :
    hardy p (fun w => f w ^ k) = hardy ((k : ℝ) * p) f := by
  unfold hardy
  simp only [power_pow]

/-- Remark 5.2. Integer-power reduction on the cited example. -/
theorem remark_5_2 [Countable ι] (hd : 2 ≤ d) (z : ι → Point d) (hz : priorExample z)
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    simple hardy a z p ∧ ¬ (∃ C : ℝ, 0 < C ∧ embeds holomorphic hardy a z p C) := by
  obtain ⟨k,hk,hkp,hkp2⟩ := _root_.R466.subunit_integer_choice hp hp'
  constructor
  · intro v hv
    choose c hc using (fun i => IsAlgClosed.exists_pow_nat_eq (v i) hk)
    have hmem : sequencePower ((k : ℝ) * p) c < ⊤ := by
      have hid (i : ι) : power ((k : ℝ) * p) (c i) = power p (v i) := by
        rw [← power_pow, hc]
      simpa only [sequencePower, hid] using hv
    obtain ⟨g,hg,hn,he⟩ := hz.2.1 _ hkp hkp2 c hmem
    refine ⟨fun w => g w ^ k, (show DifferentiableOn ℂ g (polydisc d) from hg).pow k,
      by rw [hardy_pow]; exact hn, ?_⟩
    funext i
    rw [← hc i, ← congrFun he i]
    exact (_root_.R466.normalized_trace_power _ (hz.1.2 i) g k hk hp).symm
  · rintro ⟨C,hC,H⟩
    apply hz.2.2 _ hkp
    refine ⟨C,hC,?_⟩
    intro f hf hfinite
    have h := H (fun w => f w ^ k) ((show DifferentiableOn ℂ f (polydisc d) from hf).pow k)
      (by rw [hardy_pow]; exact hfinite)
    simpa only [hardy_pow, power_pow] using h

/-- Extend a counterexample by one zero coordinate, preserving joint holomorphicity. -/
theorem lift_negative (p : ℝ) (hp : 0 < p) (z : ι → Point d) (hz : nodes z)
    (hs : simple hardy a z p) (hn : ¬ ∃ C : ℝ, 0 < C ∧ embeds holomorphic hardy a z p C) :
    let w := fun i => _root_.R466.extendZeroNode (z i)
    nodes w ∧ simple hardy a w p ∧ ¬ ∃ C : ℝ, 0 < C ∧ embeds holomorphic hardy a w p C := by
  let w := fun i => _root_.R466.extendZeroNode (z i)
  have hw (i : ι) : a (w i) = a (z i) := _root_.R466.extendZeroNode_weight _
  have he (f : Point d → ℂ) (i : ι) : f (Fin.tail (w i)) = f (z i) := by
    rw [show w i = _root_.R466.extendZeroNode (z i) from rfl, _root_.R466.tail_extendZeroNode]
  have ht (f : Point d → ℂ) (hf : holomorphic f) :
      holomorphic (fun x : Point (d+1) => f (Fin.tail x)) ∧
      hardy p (fun x : Point (d+1) => f (Fin.tail x)) = hardy p f := by
    constructor
    · have hd : Differentiable ℂ (fun x : Point (d+1) => Fin.tail x) := by
        rw [differentiable_pi]
        intro j
        exact differentiable_apply j.succ
      exact (show DifferentiableOn ℂ f (polydisc d) from hf).comp hd.differentiableOn
        (fun x hx j => hx j.succ)
    · rw [hardy_eq_source, hardy_eq_source]
      exact _root_.R466.hardy_power_integral_tail p hp f
        (_root_.R466.classical_holomorphic_is_polydiscAnalytic f hf)
  refine ⟨⟨(_root_.R466.extendZeroNode_injective d).comp hz.1,
    fun i => _root_.R466.extendZeroNode_mem _ (hz.2 i)⟩,?_,?_⟩
  · intro v hv
    obtain ⟨f,hf,hN,hf'⟩ := hs v hv
    refine ⟨_,(ht f hf).1,by rw [(ht f hf).2]; exact hN,?_⟩
    funext i
    change ((a (w i) ^ (1 / p) : ℝ) : ℂ) * f (Fin.tail (w i)) = v i
    rw [hw i, he f i]
    exact congrFun hf' i
  · rintro ⟨C,hC,H⟩
    apply hn
    refine ⟨C,hC,?_⟩
    intro f hf hfinite
    have h := H _ (ht f hf).1 (by rw [(ht f hf).2]; exact hfinite)
    change (∑' i, ENNReal.ofReal (a (w i)) * power p (f (Fin.tail (w i)))) ≤
      ENNReal.ofReal C * hardy p (fun x : Point (d+1) => f (Fin.tail x)) at h
    simpa only [hw, he, (ht f hf).2] using h

/-- Remark 5.2. Threshold assuming the cited bidisc example. -/
private theorem threshold_from_bidisc_example {σ : Type} [Countable σ]
    (hd : 2 ≤ d) (p : ℝ) (hp : 0 < p)
    (hCD : ∃ w : σ → Point 2, priorExample w) :
    (∀ (κ : Type) [Countable κ] (w : κ → Point d), nodes w →
      simple hardy a w p → universal hardy a w p) ↔ 2 < p := by
  constructor
  · intro hu
    by_contra! hp2
    obtain ⟨w,hw⟩ := hCD
    have hbase : simple hardy a w p ∧ ¬ ∃ C : ℝ, 0 < C ∧ embeds holomorphic hardy a w p C := by
      by_cases h : p < 1
      · exact remark_5_2 (by norm_num) w hw p hp h
      · exact ⟨hw.2.1 p (le_of_not_gt h) hp2, hw.2.2 p (le_of_not_gt h)⟩
    have hex : ∃ z : σ → Point d, nodes z ∧ simple hardy a z p ∧
        ¬ ∃ C : ℝ, 0 < C ∧ embeds holomorphic hardy a z p C := by
      clear hu
      induction d, hd using Nat.le_induction with
      | base => exact ⟨w,hw.1,hbase⟩
      | succ d _ ih =>
        obtain ⟨z,hz,hs,hn⟩ := ih
        exact ⟨_,lift_negative p hp z hz hs hn⟩
    obtain ⟨z,hz,hs,hn⟩ := hex
    obtain ⟨C,hC,hb⟩ := (hu σ z hz hs).2
    apply hn
    refine ⟨C ^ p,Real.rpow_pos_of_pos hC _,?_⟩
    intro f hf hfinite
    rw [← trace_power a z (fun i => _root_.R466.hardyWeight_pos _ (hz.2 i)) hp f]
    exact hb f hf hfinite
  · intro h κ _ w hz hs
    exact (hardy_analytic_and_universal (by omega) p h w hz hs).2

/-- The finite upper bound gives the source Lᵠ condition directly on any measure space. -/
theorem finite_power_memLp {X : Type*} [MeasurableSpace X] {m : Measure X}
    {q : ℝ} (hq : 0 < q) (v : X → ℂ) (hv : Measurable v)
    (h : (∫⁻ x, power q (v x) ∂m) < ⊤) : MemLp v (ENNReal.ofReal q) m := by
  apply (integrable_norm_rpow_iff hv.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hq) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hq.le]
  refine ⟨(hv.norm.pow_const q).aestronglyMeasurable, ?_⟩
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
    (fun x => Real.rpow_nonneg (norm_nonneg (v x)) q))).mpr h

/-- Conversion of a nonnegative moment upper estimate to the real integral. -/
theorem real_moment_le {X : Type*} [MeasurableSpace X] {m : Measure X} (v : X → ℂ)
    (hv : Measurable v) {q B : ℝ} (hB : 0 ≤ B)
    (h : (∫⁻ x, power q (v x) ∂m) ≤ ENNReal.ofReal B) :
    (∫ x, ‖v x‖ ^ q ∂m) ≤ B := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (norm_nonneg (v x)) q))
    (hv.norm.pow_const q).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hB)

/-- Exact sign average, including the cardinality of the Boolean cube. -/
theorem sign_average_eq {X : Type*} [MeasurableSpace X] (m : Measure X)
    (J : Finset ι) (v : ι → X → ℂ) {q : ℝ} (hq : 0 < q)
    (hm : ∀ i, MemLp (v i) (ENNReal.ofReal q) m) :
    signMean J (fun ε => ∫⁻ x, power q (∑ i : ↥J, sign (ε i) * v i.val x) ∂m) =
    ENNReal.ofReal (_root_.R466.signAverage (fun ε : ↥J → Bool =>
      ∫ x, ‖_root_.R466.signedSynthesis (fun i : ↥J => v i.val x) ε‖ ^ q ∂m)) := by
  let g := fun (ε : ↥J → Bool) (x : X) =>
    ‖_root_.R466.signedSynthesis (fun i : ↥J => v i.val x) ε‖ ^ q
  have hgn (ε : ↥J → Bool) (x : X) : 0 ≤ g ε x := Real.rpow_nonneg (norm_nonneg _) _
  have hgi (ε : ↥J → Bool) : Integrable (g ε) m :=
    _root_.R466.signed_power_integrable m (fun i : ↥J => v i.val) hq (fun i => hm i.val) ε
  have hsg (ε : ↥J → Bool) (i : ↥J) :
      sign (ε i) = (_root_.R466.signValue ε i : ℂ) := by
    unfold sign _root_.R466.signValue
    split <;> simp
  have hcard : (Fintype.card (_root_.R466.SignFamily ↥J) : ℝ) = (2 : ℝ) ^ J.card := by
    simp [_root_.R466.SignFamily, Fintype.card_fun]
  unfold signMean _root_.R466.signAverage
  simp only [_root_.R466.SignFamily,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Nat.cast_pow,Nat.cast_ofNat]
  rw [ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun ε _ => integral_nonneg (hgn ε)),
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)]
  rw [show ENNReal.ofReal 2 = 2 by norm_num]
  congr 1
  apply Finset.sum_congr
  · ext ε
    simp
  intro ε _
  rw [ofReal_integral_eq_lintegral_ofReal (hgi ε) (Filter.Eventually.of_forall (hgn ε))]
  simp only [power, hsg, g, _root_.R466.signedSynthesis]

/-- Lemma 3.1. Localization with arbitrary receiving sets and all finite index sets. -/
theorem lemma_3_1 {X : Type*} [MeasurableSpace X] (m : Measure X)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (v : ι → X → ℂ) (hv : ∀ i, Measurable (v i))
    (R : ι → Set X) (q : ℝ) (hq : 1 < q) (hq' : q < 2) (c A₀ M₀ δ : ℝ≥0)
    (hsign : ∀ J : Finset ι,
      ENNReal.ofReal ((c : ℝ) * ∑ i ∈ J, w i) ≤
        signMean J (fun ε => ∫⁻ x, power q (∑ i : ↥J, sign (ε i) * v i.val x) ∂m))
    (hint : ∀ i, (∫⁻ x, power q (v i x) ∂m) ≤ ENNReal.ofReal ((A₀ : ℝ) * w i))
    (hmax : ∀ i x, ‖v i x‖ ^ q ≤ (M₀ : ℝ))
    (htail : ∀ i, (∫⁻ x in (R i)ᶜ, power q (v i x) ∂m) ≤ ENNReal.ofReal ((δ : ℝ) * w i))
    (hδ : (δ : ℝ) < eta q c A₀) :
    ∀ J : Finset ι, ENNReal.ofReal (∑ i ∈ J, w i) ≤
      ENNReal.ofReal ((M₀ : ℝ) / (eta q c A₀ - (δ : ℝ))) * m (⋃ i ∈ J, R i) := by
  have hq0 : 0 < q := by linarith
  have hβ : 0 < 1 / (1 - q / 2) := one_div_pos.mpr (by linarith)
  have hη : 0 < eta q c A₀ := lt_of_le_of_lt δ.property hδ
  have hc : 0 < (c : ℝ) := by
    by_contra! h
    have hz := le_antisymm h c.property
    rw [eta, hz, zero_mul, Real.zero_rpow hβ.ne'] at hη
    exact lt_irrefl _ hη
  have hA : 0 < (A₀ : ℝ) := by
    by_contra! h
    have hz := le_antisymm h A₀.property
    rw [eta, hz, Real.zero_rpow (by linarith : -q / 2 ≠ 0), mul_zero,
      Real.zero_rpow hβ.ne'] at hη
    exact lt_irrefl _ hη
  have hm (i : ι) : MemLp (v i) (ENNReal.ofReal q) m :=
    finite_power_memLp hq0 _ (hv i) ((hint i).trans_lt ENNReal.ofReal_lt_top)
  intro J
  rcases J.eq_empty_or_nonempty with he | hJ
  · simp [he]
  obtain ⟨j,hj⟩ := hJ
  letI : Nonempty ↥J := ⟨⟨j,hj⟩⟩
  let V := fun i : ↥J => v i.val
  let W := fun i : ↥J => w i.val
  have heq : (∑ i ∈ J, w i) = ∑ i : ↥J, W i :=
    Finset.sum_subtype J (fun _ => Iff.rfl) w
  have hsg := hsign J
  rw [heq, sign_average_eq m J v hq0 hm] at hsg
  have hsum : 0 < (c : ℝ) * ∑ i : ↥J, W i :=
    mul_pos hc (Finset.sum_pos (fun i _ => hw i.val) Finset.univ_nonempty)
  have hs : (c : ℝ) * (∑ i : ↥J, W i) ≤ _root_.R466.signAverage (fun ε =>
      ∫ x, ‖_root_.R466.signedSynthesis (fun i : ↥J => V i x) ε‖ ^ q ∂m) :=
    (ENNReal.ofReal_le_ofReal_iff'.mp hsg).resolve_right hsum.not_ge
  have hM : 0 < (M₀ : ℝ) := by
    by_contra! h
    have hzero (i : ↥J) (x : X) : V i x = 0 := by
      have h0 := le_antisymm ((hmax i.val x).trans h) (Real.rpow_nonneg (norm_nonneg _) _)
      exact norm_eq_zero.mp ((Real.rpow_eq_zero_iff_of_nonneg (norm_nonneg _)).mp h0).1
    have hnonpos : (c : ℝ) * (∑ i : ↥J, W i) ≤ 0 := by
      simpa only [_root_.R466.signAverage, _root_.R466.signedSynthesis, hzero,
        mul_zero, Finset.sum_const_zero, norm_zero, Real.zero_rpow hq0.ne',
        integral_zero, zero_div] using hs
    exact hsum.not_ge hnonpos
  let U := ⋃ i ∈ J, R i
  let S := toMeasurable m U
  have ht (i : ↥J) : Sᶜ ⊆ (R i.val)ᶜ := by
    intro x hx hxR
    apply hx
    apply subset_toMeasurable m U
    exact mem_iUnion.mpr ⟨i.val, mem_iUnion.mpr ⟨i.property, hxR⟩⟩
  have hpack := _root_.R466.actual_random_sign_localization m V hq hq' hc hA hM
    (fun i => hv i.val) (fun i => hm i.val) W (fun i => hw i.val)
    (fun _ => S) (fun _ => measurableSet_toMeasurable m U)
    (fun i => real_moment_le _ (hv i.val) (mul_nonneg hA.le (hw i.val).le) (hint i.val))
    (fun i => hmax i.val)
    (fun i => real_moment_le _ (hv i.val) (mul_nonneg δ.property (hw i.val).le)
      ((lintegral_mono_set (ht i)).trans (htail i.val))) hs hδ
  rw [heq]
  rw [iUnion_const, show m S = m U from measure_toMeasurable U] at hpack
  exact hpack


set_option maxHeartbeats 1800000

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

universe u

/-- Subdivide the product rectangle by choosing one metric arc around each node angle. -/
theorem tent_inclusion {U : Set (Boundary d)} {z : Point d} (hz : z ∈ polydisc d)
    (ht : tent U z) : z ∈ _root_.R466.actualTentSet U := by
  obtain ⟨I, l, ha, hU, hw⟩ := ht
  have h (j : Fin d) : ∃ J : _root_.R466.CircleArc, J.carrier ⊆ I j ∧
      (J.carrier = univ ∨ (z j ≠ 0 ∧ volume.real J.carrier < 1 ∧
        ∃ θ : Angle, z j = (↑‖z j‖ : ℂ) * phase θ ∧ θ ∈ J.carrier ∧
          1 - ‖z j‖ ≤ volume.real J.carrier)) := by
    by_cases hf : I j = univ
    · exact ⟨_root_.R466.fullCircleArc, hf.symm.subset, Or.inl rfl⟩
    obtain ⟨hl, hl', t, hi, ho⟩ := (ha j).resolve_left (fun hh => hf hh.1)
    obtain ⟨θ, hθ, r, hr, _, hr', he⟩ := (hw j).resolve_left (fun hh => hf hh.1)
    obtain ⟨J, hJ, hθJ, hm⟩ := proper_arc (I j) (l j) t hl hl' hi ho θ hθ
    have hn : ‖z j‖ = r := by
      rw [he, norm_mul, phase, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr]
    exact ⟨J, hJ, Or.inr ⟨norm_pos_iff.mp (hn.symm ▸ hr), hm.trans_lt hl', θ,
      by rw [hn]; exact he, hθJ, by rw [hn, hm]; exact hr'⟩⟩
  choose J hJ he using h
  refine ⟨hz, J, ?_, he⟩
  intro θ hθ
  exact hU θ (fun j => hJ j (hθ j (mem_univ _)))

/-- Local Laplace harmonicity gives the separate disk mean-value hypotheses. -/
theorem harmonic_transfer (f : Point d → ℂ) (hf : separatelyHarmonic f) :
    _root_.R466.SeparateDiskHarmonic f := by
  intro z hz j
  have h := hf z hz j
  exact ⟨h.continuousOn.mono (fun w hw => by
    change ‖w‖ < 1
    simpa only [Metric.mem_ball, dist_zero_right] using hw),
    disk_mean (h.comp_CLM Complex.reCLM), disk_mean (h.comp_CLM Complex.imCLM)⟩

/-- Convert receiver packing to all three bounds while preserving uniformity in the nodes. -/
theorem bounds_from_packing (d N : ℕ) (P : ℝ≥0∞) (hP : P ≠ ⊤) :
    ∃ C₀ A H, ∀ (κ : Type u) [Countable κ] (w : κ → Point d), nodes w →
      Packed w N P → hardyBounds w C₀ A H := by
  obtain ⟨K, B, D, hK, hB, hD, h⟩ := packing_bounds.{u} d N P hP
  obtain ⟨C₀, hC₀, hk⟩ := choose_bound K hK
  obtain ⟨A, hA, hb⟩ := choose_bound B hB
  refine ⟨C₀, A, fun s => (D s).toReal + 1, ?_⟩
  intro κ _ w hw hp
  obtain ⟨ho, ha, hh⟩ := h κ w hw.2 hp
  refine ⟨hC₀, hA, ?_, ?_, ?_⟩
  · intro U hU
    rw [boundary_eq_source]
    refine le_trans ?_ ((ho U hU).trans (mul_le_mul_of_nonneg_right hk bot_le))
    rw [_root_.R466.hardy_atomic_measure_apply]
    apply ENNReal.tsum_le_tsum
    intro i
    split
    · rw [if_pos (tent_inclusion (hw.2 i) ‹_›)] <;> exact le_rfl
    · exact bot_le
  · intro s hs f hf _
    rw [hardy_eq_source]
    exact (ha s hs f (_root_.R466.classical_holomorphic_is_polydiscAnalytic f hf)).trans
      (mul_le_mul_of_nonneg_right hb bot_le)
  · intro s hs
    refine ⟨by positivity, ?_⟩
    intro f hf hfin
    rw [hardy_eq_source] at hfin ⊢
    refine (hh s hs f (harmonic_transfer f hf) hfin.ne).trans
      (mul_le_mul_of_nonneg_right ?_ bot_le)
    calc
      _ = ENNReal.ofReal (D s).toReal := (ENNReal.ofReal_toReal (hD s hs)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- Bounded choice in the function model gives the same constant on the Banach realization. -/
theorem cost_transfer {p C : ℝ} [Fact (1 ≤ p)] (hp : 0 < p) (z : ι → Point d)
    (hz : nodes z) (hc : interpolationCost hardy a z p C) (v : _root_.R466.TraceLp ι p) :
    ∃ f : _root_.R466.HardySpace d p, (∀ i, v i = _root_.R466.traceCoordinate (z i) f) ∧
      ‖f‖ ≤ C * ‖v‖ := by
  obtain ⟨g, hg, hn, he, hb⟩ := hc v.val (sequence_finite hp v.val v.property)
  rw [hardy_eq_source] at hn hb
  obtain ⟨f, hf, hnorm⟩ := representative_norm hp (g := g)
    ⟨_root_.R466.classical_holomorphic_is_polydiscAnalytic g hg, hn.ne⟩
  refine ⟨f, ?_, ?_⟩
  · intro i
    rw [_root_.R466.traceCoordinate, hf _ (hz.2 i)]
    exact (congrFun he i).symm
  · have hr := congrArg ENNReal.toReal hnorm
    rw [ENNReal.toReal_ofReal (norm_nonneg _), ← ENNReal.toReal_rpow] at hr
    rw [hr, data_norm hp v]
    exact hb

/-- The same bound conversely controls the holomorphic interpolants on the open polydisc. -/
theorem cost_of_source {p C : ℝ} [Fact (1 ≤ p)] (hp : 0 < p) (z : ι → Point d)
    (hc : ∀ v : _root_.R466.TraceLp ι p, ∃ f : _root_.R466.HardySpace d p,
      (∀ i, v i = _root_.R466.traceCoordinate (z i) f) ∧ ‖f‖ ≤ C * ‖v‖) :
    interpolationCost hardy a z p C := by
  intro v hv
  have hm : Memℓp v (ENNReal.ofReal p) := by
    apply memℓp_gen
    simpa only [sequencePower, power, ENNReal.toReal_ofReal hp.le,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using
        (ENNReal.summable_toReal (f := fun i => power p (v i)) hv.ne)
  let b' : _root_.R466.TraceLp ι p := ⟨v, hm⟩
  obtain ⟨f, he, hb⟩ := hc b'
  refine ⟨f.val, analytic_joint _ f.property.1, ?_, funext (fun i => (he i).symm), ?_⟩
  · rw [hardy_eq_source]
    exact (_root_.R466.hardyPowerIntegral_le_norm_power f.val hp).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg hp.le f.property.2.1)
  · rw [_root_.R466.hardyNorm_def, radial_norm_eq _ hp, ← ENNReal.toReal_rpow,
      data_norm hp b'] at hb
    rw [hardy_eq_source]
    exact hb

/-- Lemma 2.1. The same constant controls interpolation and lower synthesis. -/
theorem lemma_2_1 [Countable ι] (hd : 1 ≤ d) (p : ℝ) (hp : 1 < p)
    (z : ι → Point d) (hz : nodes z) (hs : simple hardy a z p) :
    ∃ C : ℝ, 0 < C ∧ interpolationCost hardy a z p C ∧
      ∀ (J : Finset ι) (c : ι → ℂ),
        let q := p / (p - 1)
        C⁻¹ * (∑ i ∈ J, ‖c i‖ ^ q) ^ (1 / q) ≤
          (∫⁻ θ, power q (∑ i ∈ J, c i * ((a (z i) ^ (1 / p) : ℝ) : ℂ) *
            szego (z i) θ) ∂boundaryMeasure d).toReal ^ (1 / q) := by
  letI : Fact (1 ≤ p) := ⟨hp.le⟩
  have hp0 : 0 < p := by linarith
  have hsi : _root_.R466.SimplyInterpolating (p := p) z := by
    apply (_root_.R466.actual_SI_iff_raw_SI z hz.2).mpr
    intro v hv
    obtain ⟨g, hg, hn, he⟩ := hs v (sequence_finite hp0 v hv)
    rw [hardy_eq_source] at hn
    exact ⟨g, ⟨_root_.R466.classical_holomorphic_is_polydiscAnalytic g hg, hn.ne⟩,
      fun i => (congrFun he i).symm⟩
  obtain ⟨C, hC, hc⟩ := _root_.R466.simple_interpolation_uniform_cost z hz.2 hsi
  refine ⟨C, hC, cost_of_source hp0 z hc, ?_⟩
  intro J c
  let q := p / (p - 1)
  have hd' : 0 < p - 1 := by linarith
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    unfold q
    field_simp [hp0.ne', hd'.ne'] <;> ring
  have hq : 0 < q := div_pos hp0 hd'
  have h := _root_.R466.uniform_cost_synthesis_lower hpq z hz.2 C hC hc J (fun i => c i.val)
  rw [synthesis_integral _ (fun i : ↥J => hz.2 i.val) p q hq] at h
  have hs₁ : (∑ i : ↥J, ‖c i.val‖ ^ q) = ∑ i ∈ J, ‖c i‖ ^ q :=
    Finset.sum_attach J (fun i => ‖c i‖ ^ q)
  have hs₂ (θ : Boundary d) :
      _root_.R466.finiteSzegoSynthesis p (fun i : ↥J => z i.val) (fun i => c i.val) θ =
        ∑ i ∈ J, c i * ((a (z i) ^ (1 / p) : ℝ) : ℂ) * szego (z i) θ :=
    Finset.sum_attach J (fun i => c i * ((a (z i) ^ (1 / p) : ℝ) : ℂ) * szego (z i) θ)
  rw [boundary_eq_source]
  simpa only [hs₁, hs₂, power, q] using h

/-- Theorem 1.1. Simple interpolation implies the full open-set and embedding bounds
and universal interpolation. The second clause makes the constant dependence explicit. -/
theorem theorem_1_1 [Countable ι] (hd : 1 ≤ d) (p : ℝ) (hp : 2 < p)
    (z : ι → Point d) (hz : nodes z) (hs : simple hardy a z p) :
    ((∃ C₀ A H, hardyBounds z C₀ A H) ∧ universal hardy a z p) ∧
    (∀ C : ℝ, 0 < C → ∃ C₀ A H, ∀ (κ : Type) [Countable κ] (w : κ → Point d),
      nodes w → interpolationCost hardy a w p C → hardyBounds w C₀ A H) := by
  letI : Fact (1 ≤ p) := ⟨by linarith⟩
  have hp0 : 0 < p := by linarith
  constructor
  · refine ⟨?_, (hardy_analytic_and_universal hd p hp z hz hs).2⟩
    have hsi : _root_.R466.SimplyInterpolating (p := p) z := by
      apply (_root_.R466.actual_SI_iff_raw_SI z hz.2).mpr
      intro v hv
      obtain ⟨g, hg, hn, he⟩ := hs v (sequence_finite hp0 v hv)
      rw [hardy_eq_source] at hn
      exact ⟨g, ⟨_root_.R466.classical_holomorphic_is_polydiscAnalytic g hg, hn.ne⟩,
        fun i => (congrFun he i).symm⟩
    choose θ hθ using (fun i j => _root_.R466.circle_angle_exists (z i j))
    obtain ⟨N, P, _, hpack⟩ :=
      _root_.R466.hardySI_receiver_packing hd hp z hz.2 hsi θ hθ
    obtain ⟨C₀, A, H, he⟩ := bounds_from_packing d N (ENNReal.ofReal P) ENNReal.ofReal_ne_top
    exact ⟨C₀, A, H, he ι z hz ⟨θ, hθ, hpack⟩⟩
  · intro C hC
    obtain ⟨N, P, hP, hpack⟩ := uniform_pack hd hp C hC
    obtain ⟨C₀, A, H, he⟩ := bounds_from_packing.{0} d N P hP
    refine ⟨C₀, A, H, ?_⟩
    intro κ _ w hw hcost
    exact he κ w hw (hpack κ w hw.2 (cost_transfer hp0 w hw hcost))

/-- Every admissible sign interpolant produces a Banach representative at the same cost. -/
theorem sign_cost_le {p : ℝ} [Fact (1 ≤ p)] (hp : 0 < p)
    (z : ι → Point d) (hz : nodes z) (J : Finset ι) (ε : ↥J → Bool) :
    ENNReal.ofReal (_root_.R466.signedCost (p := p) (fun i : ↥J => z i.val) ε) ≤
      signCost z p J ε := by
  refine le_iInf fun g => le_iInf fun hg => le_iInf fun hn => le_iInf fun he => ?_
  rw [hardy_eq_source] at hn ⊢
  obtain ⟨f, hf, hr⟩ := representative_norm hp (g := g)
    ⟨_root_.R466.classical_holomorphic_is_polydiscAnalytic g hg, hn.ne⟩
  rw [← hr]
  apply ENNReal.ofReal_le_ofReal
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    exact norm_nonneg _
  · refine ⟨f, ?_, rfl⟩
    intro i
    rw [hf _ (hz.2 i.val), he i]
    unfold sign _root_.R466.signValue
    split <;> simp

/-- The Boolean cube has exactly two choices per element of the finite set. -/
theorem sign_mean_real (J : Finset ι) (g : (↥J → Bool) → ℝ) (hg : ∀ ε, 0 ≤ g ε) :
    ENNReal.ofReal (_root_.R466.signAverage g) = signMean J (fun ε => ENNReal.ofReal (g ε)) := by
  have hc : (Fintype.card (_root_.R466.SignFamily ↥J) : ℝ) = (2 : ℝ) ^ J.card := by
    simp [_root_.R466.SignFamily, Fintype.card_fun]
  unfold signMean _root_.R466.signAverage
  simp only [_root_.R466.SignFamily,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Nat.cast_pow,Nat.cast_ofNat]
  rw [ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun ε _ => hg ε),
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2), show ENNReal.ofReal 2 = 2 by norm_num]
  congr 1
  apply Finset.sum_congr
  · ext ε
    simp
  · intro ε hε
    rfl

/-- Monotonicity of the extended average, including infinite sign costs. -/
theorem sign_mean_mono (J : Finset ι) {f g : (↥J → Bool) → ℝ≥0∞}
    (h : ∀ ε, f ε ≤ g ε) : signMean J f ≤ signMean J g := by
  unfold signMean
  exact ENNReal.div_le_div_right (Finset.sum_le_sum (fun ε _ => h ε)) _

/-- A fraction bound transfers by inclusion of the sets of good signs. -/
theorem fraction_transfer {p : ℝ} [Fact (1 ≤ p)] (hp : 0 < p)
    (z : ι → Point d) (hz : nodes z) (ht : fractionTest z p) :
    _root_.R466.FiniteSignFractionCondition (p := p) z := by
  obtain ⟨τ, C, hτ, hC, ht⟩ := ht
  refine ⟨C, τ, hC, hτ, ?_⟩
  intro J hJ
  let B := C * mass z J ^ (1 / p)
  have hm : (∑ i : ↥J, _root_.R466.hardyWeight (z i.val)) = mass z J :=
    Finset.sum_attach J (fun i => a (z i))
  have hm0 : 0 ≤ mass z J := Finset.sum_nonneg
    (fun i _ => (_root_.R466.hardyWeight_pos _ (hz.2 i)).le)
  have hb : 0 ≤ B := mul_nonneg hC.le (Real.rpow_nonneg hm0 _)
  let g := fun ε : ↥J → Bool =>
    if _root_.R466.signedCost (p := p) (fun i : ↥J => z i.val) ε ≤ B then (1 : ℝ) else 0
  have hg : ∀ ε, 0 ≤ g ε := by intro ε; unfold g; split <;> norm_num
  have hgn : 0 ≤ _root_.R466.signAverage g := by
    unfold _root_.R466.signAverage
    exact div_nonneg (Finset.sum_nonneg (fun ε _ => hg ε)) (by positivity)
  rw [hm]
  apply (ENNReal.ofReal_le_ofReal_iff hgn).mp
  rw [sign_mean_real J g hg]
  refine (ht J hJ).trans (sign_mean_mono J ?_)
  intro ε
  split
  · rename_i hsign
    have hgood := (ENNReal.ofReal_le_ofReal_iff hb).mp
      ((sign_cost_le hp z hz J ε).trans hsign)
    simp [g, hgood]
  · exact bot_le

/-- A moment bound transfers by monotonicity for every strictly positive real moment. -/
theorem moment_transfer (hd : 1 ≤ d) {p : ℝ} [Fact (1 ≤ p)] (hp : 0 < p)
    (z : ι → Point d) (hz : nodes z) (ht : momentTest z p) :
    _root_.R466.FiniteSignMomentCondition (p := p) z := by
  obtain ⟨t, C, ht, hC, h⟩ := ht
  refine ⟨C, t, hC, ht, ?_⟩
  intro J hJ
  let w := fun i : ↥J => z i.val
  let S := _root_.R466.signedCost (p := p) w
  have hs : ∀ ε, 0 ≤ S ε := _root_.R466.signedCost_nonneg hd w
    (fun i => hz.2 i.val) (fun _ _ he => Subtype.ext (hz.1 he))
  have hm : (∑ i : ↥J, _root_.R466.hardyWeight (z i.val)) = mass z J :=
    Finset.sum_attach J (fun i => a (z i))
  have hm0 : 0 ≤ mass z J := Finset.sum_nonneg
    (fun i _ => (_root_.R466.hardyWeight_pos _ (hz.2 i)).le)
  rw [hm]
  apply (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg hm0 _))).mp
  rw [sign_mean_real J (fun ε => S ε ^ t) (fun ε => Real.rpow_nonneg (hs ε) _)]
  refine (sign_mean_mono J ?_).trans (h J hJ)
  intro ε
  rw [← ENNReal.ofReal_rpow_of_nonneg (hs ε) ht.le]
  exact ENNReal.rpow_le_rpow (sign_cost_le hp z hz J ε) ht.le

/-- Proposition 5.1. Either test suffices for the geometric and embedding conclusions. -/
theorem proposition_5_1 [Countable ι] (hd : 1 ≤ d) (p : ℝ) (hp : 2 < p)
    (z : ι → Point d) (hz : nodes z) (ht : fractionTest z p ∨ momentTest z p) :
    ∃ C₀ A H, hardyBounds z C₀ A H := by
  letI : Fact (1 ≤ p) := ⟨by linarith⟩
  have hp0 : 0 < p := by linarith
  choose θ hθ using (fun i j => _root_.R466.circle_angle_exists (z i j))
  obtain ⟨N, P, _, hpack⟩ := _root_.R466.hardy_receiver_packing_from_finite_tests
    hd hp z hz.2 hz.1 θ hθ (ht.imp (fraction_transfer hp0 z hz) (moment_transfer hd hp0 z hz))
  obtain ⟨C₀, A, H, he⟩ := bounds_from_packing d N (ENNReal.ofReal P) ENNReal.ofReal_ne_top
  exact ⟨C₀, A, H, he ι z hz ⟨θ, hθ, hpack⟩⟩

theorem actual_cd_priorExample :
    ∃w : _root_.R466.CD.QuiltIndex → Point 2, priorExample w := by
  obtain ⟨k,hk,hSmall⟩:=_root_.R466.CD.chooseEvalPower
  have hL:2≤2*k:=by omega
  let w:=_root_.R466.CD.selectedQuilt (2*k) hL
  have hw:∀i,w i∈polydisc 2:=_root_.R466.CD.selectedQuilt_disk _ hL
  refine ⟨w,⟨_root_.R466.CD.selectedQuilt_injective _ hL,hw⟩,?_,?_⟩
  · intro p hp hp2
    letI : Fact (1≤p):=⟨hp⟩
    have hp0:0<p:=by linarith
    have hk':1≤2*k-1:=by omega
    have he:2*k-1+1=2*k:=by omega
    have hR:∀ i (J:Finset _root_.R466.CD.QuiltIndex),
        (∑j∈J,@ite ℝ (i=j) (Classical.propDecidable (i=j)) 0 (_root_.R466.CD.evalAbs (2*k-1+1) p (w i) (w j)))≤1/2:=by
      intro i J
      simpa only [he,eq_comm] using (_root_.R466.CD.selectedQuilt_eval_matrix k hk hL hSmall hp hp2 i J).1
    have hCol:∀j (I:Finset _root_.R466.CD.QuiltIndex),
        (∑i∈I,@ite ℝ (i=j) (Classical.propDecidable (i=j)) 0 (_root_.R466.CD.evalAbs (2*k-1+1) p (w i) (w j)))≤1/2:=by
      intro j I
      simpa only [he] using (_root_.R466.CD.selectedQuilt_eval_matrix k hk hL hSmall hp hp2 j I).2
    have hSI:=_root_.R466.CD.cd_actual_simple_receiver (2*k-1) hk' hp2 w hw
      (Δ:=65537) (δ:=1/2) (by norm_num) (by norm_num) (by norm_num)
      (_root_.R466.CD.selectedQuilt_globalGram _ hL) hR hCol
    intro v hv
    have hm : Memℓp v (ENNReal.ofReal p) := by
      apply memℓp_gen
      simpa only [sequencePower, power, ENNReal.toReal_ofReal hp0.le,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using
          (ENNReal.summable_toReal (f := fun i => power p (v i)) hv.ne)
    obtain ⟨g,hg,he⟩:=_root_.R466.actual_SI_implies_raw_SI w hSI v hm
    refine ⟨g,analytic_joint _ hg.1,?_,?_⟩
    · rw [hardy_eq_source]
      exact lt_top_iff_ne_top.mpr hg.2
    · funext i
      exact (he i).symm
  · intro p hp
    rintro ⟨C,hC,hEmb⟩
    apply _root_.R466.CD.selectedQuilt_no_embedding (2*k) hL (by linarith : 0<p) hC
    intro f hf hfin
    have hHardy : hardy p f = _root_.R466.CD.cdHardyPower p f := rfl
    have hWeight : ∀i,a (w i) = _root_.R466.CD.cdWeight (w i) := fun i=>rfl
    have hFinite : hardy p f<⊤ := by rw [hHardy]; exact hfin
    have hh := hEmb f hf.differentiableOn hFinite
    simpa only [hHardy,hWeight,power] using hh

/-- Remark 5.2. Actual unconditional threshold for all d≥2, p>0. -/
theorem remark_5_2_threshold (hd : 2 ≤ d) (p : ℝ) (hp : 0 < p) :
    (∀ (κ : Type) [Countable κ] (w : κ → Point d), nodes w →
      simple hardy a w p → universal hardy a w p) ↔ 2 < p := by
  exact threshold_from_bidisc_example hd p hp actual_cd_priorExample

end PTZ.R466
