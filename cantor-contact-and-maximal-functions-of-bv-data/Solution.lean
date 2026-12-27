module

public import Mathlib
public import R136Step
public import R136Normalization
public import R136.BVActualW11
public import R136.BVLipschitzCutoff

public import R136.DensityEndpoint

public import R136.EndpointBridge



@[expose] public section

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology ContDiff Classical

namespace PTZ.R136

/-- Euclidean space with its usual Lebesgue measure. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Finite-dimensional vector measures used for distributional derivatives. -/
abbrev Derivative (d : ℕ) := VectorMeasure (Space d) (Space d)

variable {d : ℕ}

/-- A finite distributional derivative of a locally integrable real function. -/
def HasDerivative (u : Space d → ℝ) (D : Derivative d) : Prop :=
  LocallyIntegrable u volume ∧ D.variation univ < ⊤ ∧
    ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ᵛ x, φ x ∂•D) = -(∫ x, u x • gradient φ x)

/-- A global BV input together with its derivative. -/
def BV (u : Space d → ℝ) (D : Derivative d) : Prop :=
  Integrable u volume ∧ HasDerivative u D

/-- A measurable Lebesgue-null carrier of the singular part of a derivative.
The restriction to the complement is absolutely continuous. -/
def SingularCarrier (D : Derivative d) (Z : Set (Space d)) : Prop :=
  MeasurableSet Z ∧ volume Z = 0 ∧ D.variation.restrict Zᶜ ≪ volume

/-- Vanishing relative density of a set at a point. -/
def DensityZero (A : Set (Space d)) (x : Space d) : Prop :=
  Tendsto (fun r : ℝ => volume.real (A ∩ ball x r) / volume.real (ball x r)) (𝓝[>] 0) (𝓝 0)

/-- Approximate convergence to a finite value. -/
def ApproxValue (u : Space d → ℝ) (x : Space d) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → DensityZero {y | ε < |u y - a|} x

/-- Approximate upper limit of a nonnegative function, allowing infinity. -/
def upper (g : Space d → ℝ) (x : Space d) : ℝ≥0∞ :=
  ⨅ (t : ℝ) (_ : 0 ≤ t) (_ : DensityZero {y | t < g y} x), ENNReal.ofReal t

/-- At approximate continuity points the upper limit equals the precise value of g ≥ 0. -/
def precise (g : Space d → ℝ) (x : Space d) : ℝ := (upper g x).toReal

/-- Approximate trace on the half-space pointing in direction e. -/
def Trace (u : Space d → ℝ) (x e : Space d) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    DensityZero {y | 0 < inner ℝ (y - x) e ∧ ε < |u y - a|} x

/-- The oriented approximate jump condition, with the higher trace in direction e. -/
def JumpNormal (u : Space d → ℝ) (x e : Space d) : Prop :=
  ‖e‖ = 1 ∧ ∃ a b : ℝ, a < b ∧ Trace u x (-e) a ∧ Trace u x e b

/-- The approximate jump set of a real function. -/
def jumpSet (u : Space d → ℝ) : Set (Space d) := {x | ∃ e, JumpNormal u x e}

/-- The diffuse variation is total variation off the approximate jump set. -/
def diffuse (g : Space d → ℝ) (D : Derivative d) : Measure (Space d) :=
  D.variation.restrict (jumpSet g)ᶜ

/-- Cantor variation is the singular variation off the approximate jump set. -/
def cantor (u : Space d → ℝ) (D : Derivative d) (Z : Set (Space d)) : Measure (Space d) :=
  D.variation.restrict (Z ∩ (jumpSet u)ᶜ)

/-- Single-scale average supremum for the nonnegative input g. -/
def scaleMax (α : ℝ) (g : Space d → ℝ) (x : Space d) (s : ℝ) : ℝ≥0∞ :=
  ⨆ (z : Space d) (_ : ‖z - x‖ ≤ α * s),
    ENNReal.ofReal (⨍ y in ball z s, g y)

/-- The full aperture maximal function applied to u. -/
def maximal (α : ℝ) (u : Space d → ℝ) (x : Space d) : ℝ≥0∞ :=
  ⨆ (s : ℝ) (_ : 0 < s), scaleMax α (fun y => |u y|) x s

/-- Real representative of the maximal function at points of finiteness. -/
def output (α : ℝ) (u : Space d → ℝ) (x : Space d) : ℝ := (maximal α u x).toReal

/-- The signed quotient in Theorem 1.1 on the dyadic sequence. -/
def quotient (α : ℝ) (g : Space d → ℝ) (D : Derivative d) (x : Space d) (k : ℕ) : EReal :=
  let s : ℝ := ((2 : ℝ) ^ k)⁻¹
  let denom := s ^ (1 - (d : ℤ)) * D.variation.real (ball x (4 * s))
  (((scaleMax α g x s).toReal - precise g x) / denom : ℝ)

/-- Hausdorff measure normalized to agree with Euclidean volume on k-planes.
Mathlib uses sums of diameter to the power k without the ball factor. -/
def normalizedHausdorff (k : ℕ) : Measure (Space d) :=
  let a := (k : ℝ) / 2
  ENNReal.ofReal (Real.pi ^ a / (Real.Gamma (a + 1) * 2 ^ k)) •
    (Measure.hausdorffMeasure (k : ℝ) : Measure (Space d))

/-- The restriction of normalized codimension-one measure to the jump set of g. -/
def surface (g : Space d → ℝ) : Measure (Space d) :=
  (normalizedHausdorff (d := d) (d - 1)).restrict (jumpSet g)

/-- The oriented jump density, formed with the pointwise maximal value. -/
def jumpDensity (α : ℝ) (u : Space d → ℝ) (ν : Space d → Space d) (x : Space d) : Space d :=
  max (precise (fun y => |u y|) x - output α u x) 0 • ν x

/-- Equality of the singular derivative with the stated jump measure on all Borel sets. -/
def SingularFormula (α : ℝ) (u : Space d → ℝ) : Prop :=
  let g := fun y => |u y|
  (∀ᵐ x ∂volume, maximal α u x < ⊤) ∧
  (∀ᵐ x ∂(surface g), maximal α u x < ⊤ ∧ upper g x < ⊤) ∧
  ∃ (D : Derivative d) (Z : Set (Space d)) (ν : Space d → Space d),
    HasDerivative (output α u) D ∧ SingularCarrier D Z ∧
    (∀ x ∈ jumpSet g, JumpNormal g x (ν x)) ∧
    Integrable (jumpDensity α u ν) (surface g) ∧
    ∀ S : Set (Space d), MeasurableSet S →
      D (S ∩ Z) = ∫ x in S, jumpDensity α u ν x ∂(surface g)

/-- Local Sobolev regularity with a globally integrable weak gradient and the indicated bound. -/
def SobolevEstimate (α C : ℝ) (u : Space d → ℝ) (Du : Derivative d) : Prop :=
  (∀ᵐ x ∂volume, maximal α u x < ⊤) ∧ LocallyIntegrable (output α u) volume ∧
    ∃ H : Space d → Space d, Integrable H volume ∧
      (∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, φ x • H x) = -(∫ x, output α u x • gradient φ x)) ∧
      eLpNorm H 1 volume ≤ ENNReal.ofReal C * Du.variation univ

set_option maxHeartbeats 2400000

/-- Convert a polar gradient into the vector measure of its density. -/
def polarMeasure {u : Space d → ℝ} (G : R136.PolarGradient univ u) : Derivative d :=
  G.mass.withDensityᵥ G.polar

/-- The unit polar field makes this conversion isometric on every measurable set. -/
lemma polar_variation {u : Space d → ℝ} (G : R136.PolarGradient univ u) :
    (polarMeasure G).variation = G.mass := by
  rw [polarMeasure, Measure.variation_withDensityᵥ (R136.polarGradient_integrable G)]
  have he : (fun x => ‖G.polar x‖ₑ) =ᵐ[G.mass] (1 : Space d → ℝ≥0∞) := by
    filter_upwards [G.polar_unit] with x hx
    rw [← ofReal_norm,hx]
    simp
  rw [withDensity_congr_ae he,withDensity_one]

/-- Integrating a simple scalar function against the polar measure amounts to
integrating its product with the unit polar field against the mass. -/
lemma polar_simple {u : Space d → ℝ} (G : R136.PolarGradient univ u)
    (s : SimpleFunc (Space d) ℝ) :
    (∫ᵛ x, s x ∂•(polarMeasure G)) = ∫ x, s x • G.polar x ∂G.mass := by
  letI : IsFiniteMeasure G.mass := ⟨G.finite⟩
  letI : IsFiniteMeasure (polarMeasure G).variation := by rw [polar_variation]; infer_instance
  have hi (a : SimpleFunc (Space d) ℝ) : Integrable (fun x => a x • G.polar x) G.mass := by
    apply (a.integrable_of_isFiniteMeasure (μ := G.mass)).norm.mono'
      (a.measurable.aestronglyMeasurable.smul G.polar_measurable.aestronglyMeasurable)
    filter_upwards [G.polar_unit] with x hx
    simp [norm_smul,hx]
  induction s using SimpleFunc.induction with
  | @const c A hs =>
    have he : (⇑(SimpleFunc.piecewise A hs (SimpleFunc.const (Space d) c)
        (SimpleFunc.const (Space d) (0:ℝ)))) = A.indicator (fun _ => c) := by
      funext x
      by_cases hx : x ∈ A <;> simp [SimpleFunc.piecewise_apply,hx]
    simp_rw [he]
    have hx : (fun x => A.indicator (fun _ => c) x • G.polar x) =
        A.indicator (fun x => c • G.polar x) := by
      funext x
      by_cases h : x ∈ A <;> simp [h]
    rw [VectorMeasure.integral_indicator_const c hs,hx,integral_indicator hs,integral_smul]
    change c • G.mass.withDensityᵥ G.polar A = _
    rw [withDensityᵥ_apply (R136.polarGradient_integrable G) hs]
  | @add a b _ ha hb =>
    change (∫ᵛ x, a x + b x ∂•(polarMeasure G)) = ∫ x, (a x + b x) • G.polar x ∂G.mass
    simp_rw [add_smul]
    rw [VectorMeasure.integral_fun_add a.integrable_of_isFiniteMeasure
      b.integrable_of_isFiniteMeasure,integral_add (hi a) (hi b),ha,hb]

/-- Passage from simple functions to a compactly supported continuous test using
the same integrable bound for both integrals. -/
lemma polar_integral {u : Space d → ℝ} (G : R136.PolarGradient univ u)
    {φ : Space d → ℝ} (hc : Continuous φ) (hk : HasCompactSupport φ) :
    (∫ᵛ x, φ x ∂•(polarMeasure G)) = ∫ x, φ x • G.polar x ∂G.mass := by
  letI : IsFiniteMeasure G.mass := ⟨G.finite⟩
  let s := SimpleFunc.approxOn φ hc.measurable univ 0 (mem_univ (0 : ℝ))
  let b := fun x => ‖φ x‖ + ‖φ x‖
  have ht (x : Space d) : Tendsto (fun n => s n x) atTop (𝓝 (φ x)) :=
    SimpleFunc.tendsto_approxOn hc.measurable (mem_univ (0 : ℝ)) (x := x) (by simp)
  have hb (n : ℕ) (x : Space d) : ‖s n x‖ ≤ b x :=
    SimpleFunc.norm_approxOn_zero_le hc.measurable (mem_univ (0 : ℝ)) x n
  have hi : Integrable φ G.mass := hc.integrable_of_hasCompactSupport hk
  have hbi : Integrable b G.mass := hi.norm.add hi.norm
  have hl : Tendsto (fun n => ∫ᵛ x, s n x ∂•(polarMeasure G)) atTop
      (𝓝 (∫ᵛ x, φ x ∂•(polarMeasure G))) := by
    apply VectorMeasure.tendsto_integral_of_dominated_convergence b
    · exact fun n => (s n).measurable.aestronglyMeasurable
    · rw [polar_variation]
      exact hbi
    · exact fun n => Eventually.of_forall (hb n)
    · exact Eventually.of_forall ht
  have hr : Tendsto (fun n => ∫ x, s n x • G.polar x ∂G.mass) atTop
      (𝓝 (∫ x, φ x • G.polar x ∂G.mass)) := by
    refine tendsto_integral_of_dominated_convergence b (fun n =>
      (s n).measurable.aestronglyMeasurable.smul G.polar_measurable.aestronglyMeasurable) hbi ?_ ?_
    · intro n
      filter_upwards [G.polar_unit] with x hx
      simpa only [norm_smul,hx,mul_one] using hb n x
    · exact Eventually.of_forall fun x => (ht x).smul tendsto_const_nhds
  simp_rw [polar_simple G] at hl
  exact tendsto_nhds_unique hl hr

/-- Evaluate a vector-valued Bochner integral of scalar multiples against a fixed vector. -/
lemma test_inner (a : Space d → ℝ) (b : Space d → Space d)
    (hi : Integrable (fun x => a x • b x) volume) (v : Space d) :
    inner ℝ (∫ x, a x • b x) v = ∫ x, a x * inner ℝ (b x) v := by
  let L : Space d →L[ℝ] ℝ := innerSL ℝ v
  rw [real_inner_comm]
  change L (∫ x, a x • b x) = _
  rw [← L.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul,smul_eq_mul]
  change a x * inner ℝ v (b x) = a x * inner ℝ (b x) v
  rw [real_inner_comm v (b x)]

/-- The pairing of a locally integrable scalar and the gradient of a test is integrable. -/
lemma test_integrable {u φ : Space d → ℝ} (hu : LocallyIntegrable u volume)
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Integrable (fun x => u x • gradient φ x) volume := by
  have h1 : ContDiff ℝ 1 φ := hc.of_le (by norm_num)
  apply hu.integrable_smul_right_of_hasCompactSupport
    ((InnerProductSpace.toDual ℝ (Space d)).symm.continuous.comp
      (h1.continuous_fderiv (by norm_num)))
  apply (hk.fderiv ℝ).mono
  intro x hx
  change gradient φ x ≠ 0 at hx
  change fderiv ℝ φ x ≠ 0
  intro h
  exact hx (by rw [gradient,h,map_zero])

/-- Scalar integration by parts for the polar gradient yields the frozen vector identity. -/
lemma polar_derivative {u : Space d → ℝ} (hu : LocallyIntegrable u volume)
    (G : R136.PolarGradient univ u) : HasDerivative u (polarMeasure G) := by
  refine ⟨hu,by rw [polar_variation]; exact G.finite,?_⟩
  intro φ hc hk
  rw [polar_integral G hc.continuous hk]
  apply ext_inner_right ℝ
  intro v
  rw [inner_neg_left,test_inner u (gradient φ) (test_integrable hu hc hk)]
  simp_rw [R136.bv_gradient_inner]
  rw [G.ibp φ hc hk (subset_univ _) v]
  let L : Space d →L[ℝ] ℝ := innerSL ℝ v
  rw [real_inner_comm]
  change L (∫ x, φ x • G.polar x ∂G.mass) = _
  rw [← L.integral_comp_comm (R136.polarGradient_mul_test_integrable G φ hc.continuous hk)]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul,smul_eq_mul]
  change φ x * inner ℝ v (G.polar x) = φ x * inner ℝ (G.polar x) v
  rw [real_inner_comm v (G.polar x)]

/-- A polar gradient of an integrable function provides a BV derivative. -/
lemma polar_bv {u : Space d → ℝ} (hu : Integrable u volume) (G : R136.PolarGradient univ u) :
    BV u (polarMeasure G) := ⟨hu,polar_derivative hu.locallyIntegrable G⟩

/-- Identify the frozen maximal output with the positive integral model for every x. -/
lemma maximal_eq {u : Space d → ℝ} (hu : Integrable u volume) (α : ℝ) :
    maximal α u = R136.posMax α (fun y => ENNReal.ofReal |u y|) := by
  funext x
  have avg (c : Space d) (r : ℝ) :
      ENNReal.ofReal (⨍ y in ball c r, |u y|) =
        R136.posBallAvg (fun y => ENNReal.ofReal |u y|) c r :=
    ofReal_setAverage hu.abs.integrableOn (Eventually.of_forall fun _ => abs_nonneg _)
  apply le_antisymm
  · refine iSup_le fun r => iSup_le fun hr => iSup_le fun c => iSup_le fun h => ?_
    rw [avg]
    exact R136.posAvg_le_max hr (by rwa [dist_eq_norm])
  · unfold R136.posMax R136.posApertureAvg
    refine iSup_le fun r => iSup_le fun c => ?_
    split_ifs with h
    · rw [← avg]
      exact le_iSup_of_le r <| le_iSup_of_le h.1 <| le_iSup_of_le c <|
        le_iSup_of_le (show ‖c - x‖ ≤ α * r by rw [← dist_eq_norm]; exact h.2) le_rfl
    · exact bot_le

/-- The real representative is obtained by applying the same truncation on both sides. -/
lemma output_eq {u : Space d → ℝ} (hu : Integrable u volume) (α : ℝ) :
    output α u = R136.actualMaxReal α (fun y => |u y|) := by
  funext x
  rw [output,maximal_eq hu]
  rfl

/-- Necessity in Theorem 1.2. For apertures below one there is a single nonnegative
BV input on which no bound can hold, irrespective of the proposed constant. -/
theorem subunit_failure (hd : 2 ≤ d) (α : ℝ) (hα : 0 < α) (ha : α < 1) :
    ∃ (u : Space d → ℝ) (D : Derivative d), BV u D ∧
      (∀ x, 0 ≤ u x) ∧ ∀ C : ℝ, ¬ SobolevEstimate α C u D := by
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨g,⟨hi,⟨G⟩⟩,hn,hbad⟩ :=
      R136.actual_aperture_lt_one_counterexample (n := n) hα ha
    refine ⟨g,polarMeasure G,polar_bv hi G,hn,?_⟩
    rintro C ⟨_,hl,H,hH,hW,_⟩
    have he := output_eq hi α
    rw [show (fun x => |g x|) = g from funext fun x => abs_of_nonneg (hn x)] at he
    rw [he] at hl hW
    apply hbad
    refine ⟨hl,H,hH,?_⟩
    intro φ hc hk v
    have ht := congrArg (fun z => inner ℝ z v) (hW φ hc hk)
    rw [inner_neg_left,test_inner φ H
      (hH.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hc.continuous hk),
      test_inner _ (gradient φ) (test_integrable hl hc hk)] at ht
    simpa only [R136.bv_gradient_inner] using ht.symm

/-- The all-input Sobolev estimate forces aperture at least one. -/
theorem threshold_necessary (hd : 2 ≤ d) (α : ℝ) (hα : 0 < α) :
    (∃ C : ℝ, 0 < C ∧ ∀ (u : Space d → ℝ) (Du : Derivative d),
       BV u Du → SobolevEstimate α C u Du) → 1 ≤ α := by
  rintro ⟨C,_,H⟩
  by_contra! ha
  obtain ⟨u,D,hu,_,hbad⟩ := subunit_failure hd α hα ha
  exact hbad C (H u D hu)

/-- Reconstruct a polar derivative with controlled total mass directly from the
frozen distributional identity, by bounding each coordinate test. -/
lemma polar_of_derivative {u : Space d → ℝ} {D : Derivative d} (hD : HasDerivative u D) :
    ∃ G : R136.PolarGradient univ u,
      G.mass univ ≤ ENNReal.ofReal ((d : ℝ) * 3) * D.variation univ := by
  unfold HasDerivative at hD
  letI : IsFiniteMeasure D.variation := ⟨hD.2.1⟩
  have ht (i : Fin d) (φ : R136.BVTestSpace d) (B : ℝ) (hB : 0 ≤ B)
      (hb : ∀ x, |φ.val x| ≤ B) :
      ‖R136.BVTestAction u hD.1 (EuclideanSpace.single i 1) φ‖ ≤ D.variation.real univ * B := by
    let e : Space d := EuclideanSpace.single i 1
    have he : ‖e‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i
    have hh := congrArg (fun z => inner ℝ z e) (hD.2.2 φ.val φ.2.1 φ.2.2)
    rw [inner_neg_left,test_inner u (gradient φ.val) (test_integrable hD.1 φ.2.1 φ.2.2)] at hh
    simp_rw [R136.bv_gradient_inner] at hh
    change ‖-(∫ x, u x * fderiv ℝ φ.val x e)‖ ≤ _
    rw [← hh]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [he,mul_one]
    have hφ : ∀ᵐ x ∂D.variation, ‖φ.val x‖ ≤ B :=
      Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x
    let L : ℝ →L[ℝ] Space d →L[ℝ] Space d := ContinuousLinearMap.lsmul ℝ ℝ
    refine (VectorMeasure.norm_integral_le_of_norm_le_const (μ := D) (B := L) hφ).trans ?_
    rw [mul_comm (D.variation.real univ)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hB (show ‖L‖ ≤ 1 from ContinuousLinearMap.opNorm_lsmul_le))
      ENNReal.toReal_nonneg
  obtain ⟨G,hG⟩ := R136.actualGradient_of_sup_actions u hD.1
    (fun _ => D.variation.real univ) (fun _ => ENNReal.toReal_nonneg) ht
  refine ⟨G,hG.trans_eq ?_⟩
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),measureReal_def,
    ENNReal.ofReal_toReal hD.2.1.ne,ENNReal.ofReal_mul (Nat.cast_nonneg d),
    ENNReal.ofReal_natCast,mul_assoc]

/-- Sufficiency and necessity of the exact threshold with the frozen variation measure. -/
theorem threshold_iff (hd : 2 ≤ d) (α : ℝ) (hα : 0 < α) :
    (∃ C : ℝ, 0 < C ∧ ∀ (u : Space d → ℝ) (Du : Derivative d),
       BV u Du → SobolevEstimate α C u Du) ↔ 1 ≤ α := by
  refine ⟨threshold_necessary hd α hα,?_⟩
  intro h1
  cases d with
  | zero => omega
  | succ n =>
    letI : Nonempty (Fin (n+1)) := ⟨0⟩
    obtain ⟨C,hC,hall⟩ := (R136.actual_R136_theorem_1_2_threshold (n := n)
      (by omega) α hα).mpr h1
    refine ⟨C * (((n+1 : ℕ) : ℝ) * 3),by positivity,?_⟩
    intro u Du hu
    obtain ⟨G,hG⟩ := polar_of_derivative hu.2
    obtain ⟨hl,H,hH,hb,ht⟩ := hall u hu.1 G
    have hmax : ∀ᵐ x ∂volume, maximal α u x < ⊤ := by
      filter_upwards [R136.posMax_nonnegative_ae_finite hα.le hu.1.abs
        (fun _ => abs_nonneg _)] with x hx
      apply lt_of_le_of_lt _ (lt_top_iff_ne_top.mpr hx)
      refine iSup_le fun r => iSup_le fun hr => iSup_le fun c => iSup_le fun hc => ?_
      rw [ofReal_setAverage hu.1.abs.integrableOn (Eventually.of_forall fun _ => abs_nonneg _)]
      exact R136.posAvg_le_max hr (by rwa [dist_eq_norm])
    unfold SobolevEstimate
    rw [output_eq hu.1]
    refine ⟨hmax,hl,H,hH,?_,?_⟩
    · intro φ hc hk
      apply ext_inner_right ℝ
      intro v
      rw [inner_neg_left,test_inner φ H
        (hH.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hc.continuous hk),
        test_inner _ (gradient φ) (test_integrable hl hc hk)]
      simpa only [R136.bv_gradient_inner] using (ht φ hc hk v).symm
    · rw [eLpNorm_one_eq_lintegral_eNorm hH.1,← ofReal_integral_norm_eq_lintegral_eNorm hH]
      apply (ENNReal.ofReal_le_ofReal hb).trans
      rw [ENNReal.ofReal_mul hC.le,ENNReal.ofReal_toReal G.finite.ne,ENNReal.ofReal_mul hC.le,
        mul_assoc]
      exact mul_le_mul_right hG _

/-- Smooth cutoffs exhaust an open set pointwise. The resulting integral limits
identify the derivative on the open sets generating the Borel sigma algebra. -/
lemma derivative_unique {u : Space d → ℝ} {D E : Derivative d}
    (hD : HasDerivative u D) (hE : HasDerivative u E) : D = E := by
  have hOp (U : Set (Space d)) (hU : IsOpen U) : D U = E U := by
    letI : LocallyCompactSpace U := hU.locallyCompactSpace
    obtain ⟨K,hK,hUn⟩ := isSigmaCompact_iff_sigmaCompactSpace.mpr
      (inferInstance : SigmaCompactSpace U)
    let L := fun n => ⋃ i ∈ Finset.range n, K i
    have hL (n) : IsCompact (L n) := (Finset.range n).isCompact_biUnion fun i _ => hK i
    have hsub (n) : L n ⊆ U := by
      rw [← hUn]
      exact iUnion₂_subset fun i _ => subset_iUnion K i
    choose φ hc hk hs hb he using fun n => R136.compact_smooth_cutoff (hL n) hU (hsub n)
    have ht (x : Space d) : Tendsto (fun n => φ n x) atTop
        (𝓝 (U.indicator (fun _ => (1:ℝ)) x)) := by
      apply tendsto_const_nhds.congr'
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx]
        rw [← hUn] at hx
        obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        filter_upwards [eventually_gt_atTop i] with n hn
        exact (he n x (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hn,hi⟩)).symm
      · rw [Set.indicator_of_notMem hx]
        exact Eventually.of_forall fun n =>
          (image_eq_zero_of_notMem_tsupport (fun h => hx (hs n h))).symm
    have hlim (F : Derivative d) (hfin : F.variation univ < ⊤) :
        Tendsto (fun n => ∫ᵛ x, φ n x ∂•F) atTop (𝓝 (F U)) := by
      letI : IsFiniteMeasure F.variation := ⟨hfin⟩
      have heq : (∫ᵛ x, U.indicator (fun _ => (1:ℝ)) x ∂•F) = F U := by
        rw [VectorMeasure.integral_indicator_const _ hU.measurableSet]
        exact one_smul ℝ _
      rw [← heq]
      apply VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      · exact fun n => (hc n).continuous.aestronglyMeasurable
      · exact integrable_const _
      · intro n
        filter_upwards with x
        rw [Real.norm_eq_abs,abs_of_nonneg (hb n x).1]
        exact (hb n x).2
      · exact Eventually.of_forall ht
    exact tendsto_nhds_unique ((hlim D hD.2.1).congr fun n =>
      (hD.2.2 _ (hc n) (hk n)).trans (hE.2.2 _ (hc n) (hk n)).symm) (hlim E hE.2.1)
  exact VectorMeasure.ext_of_generateFrom {U | IsOpen U} hOp (BorelSpace.measurable_eq (X := Space d))
    isPiSystem_isOpen (hOp _ isOpen_univ)

/-- A single Borel null set realizes the singular part by restriction. -/
lemma singular_carrier (D : Derivative d) (hD : D.variation univ < ⊤) :
    ∃ Z, SingularCarrier D Z ∧ D.variation.singularPart volume = D.variation.restrict Z := by
  letI : IsFiniteMeasure D.variation := ⟨hD⟩
  obtain ⟨S,hSm,hS,hV⟩ := D.variation.mutuallySingular_singularPart volume
  refine ⟨Sᶜ,⟨hSm.compl,hV,?_⟩,Measure.singularPart_eq_restrict (by simpa using hS) hV⟩
  rw [compl_compl,← Measure.rnDeriv_add_singularPart D.variation volume,
    Measure.restrict_add,Measure.restrict_eq_zero.mpr hS,add_zero]
  exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
    (withDensity_absolutelyContinuous _ _)

/-- Relative density zero is unchanged by expressing the two volumes in ENNReal. -/
lemma density_iff {A : Set (Space d)} {x : Space d} :
    DensityZero A x ↔ Tendsto (fun r => volume (A ∩ ball x r) / volume (ball x r))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  constructor
  · intro h
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
    rw [ENNReal.ofReal_zero] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hn := (measure_ball_pos volume x (show 0 < r from hr)).ne'
    have hf : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
    have ha : volume (A ∩ ball x r) ≠ ⊤ :=
      ne_top_of_le_ne_top hf (measure_mono inter_subset_right)
    simp only [Function.comp_apply,measureReal_def,← ENNReal.toReal_div,
      ENNReal.ofReal_toReal (ENNReal.div_ne_top ha hn)]
  · intro h
    have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
    simpa only [DensityZero,measureReal_def,Function.comp_def,Function.comp_apply,ENNReal.toReal_div,
      ENNReal.toReal_zero] using ht

/-- Chebyshev's inequality converts a two-sided mean approximation into vanishing
relative density for any exceptional subset, including non-Borel subsets. -/
lemma step_density {u : Space d → ℝ} (hu : LocallyIntegrable u volume)
    {x e : Space d} {a b ε : ℝ} (hε : 0 < ε)
    (ht : Tendsto (fun r => R136.posBallAvg (R136.stepError u a b x e) x r)
      (𝓝[>] (0:ℝ)) (𝓝 0)) {A : Set (Space d)}
    (ha : ∀ y ∈ A, ε ≤ |u y - (if y ∈ R136.highHalf x e then b else a)|) :
    DensityZero A x := by
  let v := hu.aestronglyMeasurable.mk u
  have hm : Measurable v := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : u =ᵐ[volume] v := hu.aestronglyMeasurable.ae_eq_mk
  have hv : Tendsto (fun r => R136.posBallAvg (R136.stepError v a b x e) x r)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine ht.congr fun r => ?_
    unfold R136.posBallAvg
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae he] with y hy
    simp only [R136.stepError,hy]
  apply density_iff.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (R136.stepTail_tends_zero hm x e a b hε hv) (fun _ => zero_le)
  intro r
  apply ENNReal.div_le_div_right
  apply measure_mono_ae
  filter_upwards [he] with y hy
  intro h
  exact ⟨h.2,by rw [← hy]; exact ha y h.1⟩

/-- Both open half-space traces follow from the same two-sided model. -/
lemma step_traces {u : Space d → ℝ} (hu : LocallyIntegrable u volume)
    {x e : Space d} {a b : ℝ}
    (ht : Tendsto (fun r => R136.posBallAvg (R136.stepError u a b x e) x r)
      (𝓝[>] (0:ℝ)) (𝓝 0)) : Trace u x (-e) a ∧ Trace u x e b := by
  constructor
  · intro ε hε
    apply step_density hu hε ht
    rintro y ⟨hy,hh⟩
    rw [inner_neg_right,neg_pos] at hy
    rw [if_neg (show y ∉ R136.highHalf x e from not_lt.mpr hy.le)]
    exact hh.le
  · intro ε hε
    apply step_density hu hε ht
    rintro y ⟨hy,hh⟩
    rw [if_pos (show y ∈ R136.highHalf x e from hy)]
    exact hh.le

/-- Equal trace values give the frozen approximate value. -/
lemma approx_of_strong {u : Space d → ℝ} (hu : LocallyIntegrable u volume)
    {x : Space d} {a : ℝ} (h : R136.strongApproxValue u x a) : ApproxValue u x a := by
  intro ε hε
  apply step_density hu (a := a) (b := a) (e := 0) hε
  · have heq : R136.stepError u a a x 0 = (fun z=>ENNReal.ofReal |u z-a|) := by
      funext z; simp only [R136.stepError,ite_self]
    rw [heq]
    exact h
  · intro y hy
    rw [ite_self]
    exact le_of_lt hy

/-- The complement of the trace-defined jump set carries only strong continuity points,
up to a null set for the polar mass. No measurability of that complement is needed. -/
lemma off_jump_strong [Nonempty (Fin d)] (hd : 1 ≤ d) {u : Space d → ℝ}
    (hu : Integrable u volume) (G : R136.PolarGradient univ u) :
    ∀ᵐ x ∂G.mass.restrict (jumpSet u)ᶜ, x ∈ R136.strongContinuityLocus u := by
  apply (ae_restrict_iff (p := fun x => x ∈ R136.strongContinuityLocus u)
    (R136.strongContinuityLocus_measurable hu)).mpr
  filter_upwards [signed_step_variation hd hu.locallyIntegrable G] with x hx
  intro hnj
  obtain ⟨a,b,e,he,ht⟩ := hx
  obtain ⟨ha,hb⟩ := step_traces hu.locallyIntegrable ht
  rcases lt_trichotomy a b with h|h|h
  · exact (hnj ⟨e,he,a,b,h,ha,hb⟩).elim
  · subst b
    refine ⟨a,?_⟩
    have heq : R136.stepError u a a x e = (fun z=>ENNReal.ofReal |u z-a|) := by
      funext z; simp only [R136.stepError,ite_self]
    rw [heq] at ht
    exact ht
  · exact (hnj ⟨-e,by rw [norm_neg,he],b,a,h,by simpa using hb,ha⟩).elim

/-- Superlevel indicators detect the same vanishing densities as the frozen definition. -/
lemma superlevel_iff {g : Space d → ℝ} (hg : LocallyIntegrable g volume)
    (x : Space d) (t : ℝ) :
    R136.strongApproxValue (R136.superlevelIndicator g t) x 0 ↔ DensityZero {y | t < g y} x := by
  let v := hg.aestronglyMeasurable.mk g
  have hm : Measurable v := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : g =ᵐ[volume] v := hg.aestronglyMeasurable.ae_eq_mk
  have hi : R136.superlevelIndicator g t =ᵐ[volume] R136.superlevelIndicator v t :=
    he.fun_comp (fun y : ℝ => if t < y then 1 else 0)
  rw [show R136.strongApproxValue (R136.superlevelIndicator g t) x 0 ↔
      R136.strongApproxValue (R136.superlevelIndicator v t) x 0 from
      ⟨R136.strongApproxValue_ae_congr hi,R136.strongApproxValue_ae_congr hi.symm⟩,density_iff]
  let A := {y | t < v y}
  have ha : MeasurableSet A := measurableSet_lt measurable_const hm
  have hf : (fun y => ENNReal.ofReal |R136.superlevelIndicator v t y - 0|) =
      (fun y => ENNReal.ofReal (R136.setIndicator A y)) := by
    funext y
    by_cases h : t < v y <;> simp [R136.superlevelIndicator,R136.setIndicator,A,h]
  have hv (r : ℝ) : volume (ball x r ∩ A) = volume ({y | t < g y} ∩ ball x r) := by
    rw [inter_comm]
    apply measure_congr
    filter_upwards [he] with y hy
    simp only [mem_inter_iff,A,mem_setOf_eq,hy]
  unfold R136.strongApproxValue
  simp_rw [hf,R136.indicator_posAvg_density ha,hv]

/-- Conversion of finite nonnegative upper representatives, also valid at jumps. -/
lemma upper_eq {g : Space d → ℝ} (hg : LocallyIntegrable g volume)
    {x : Space d} {L : ℝ} (hL : 0 ≤ L) (hx : R136.actualApproxUpperRep g x = (L:EReal)) :
    upper g x = ENNReal.ofReal L := by
  have low (t : ℝ) (ht : R136.strongApproxValue (R136.superlevelIndicator g t) x 0) : L ≤ t := by
    apply EReal.coe_le_coe_iff.mp
    rw [← hx,R136.actualApproxUpperRep]
    exact sInf_le ⟨t,rfl,ht⟩
  apply le_antisymm
  · by_contra! h
    obtain ⟨a,ha,hb⟩ := exists_between h
    have hat : a ≠ ⊤ := ne_top_of_lt hb
    have hLa : L < a.toReal := by
      apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hL).mp
      rwa [ENNReal.ofReal_toReal hat]
    have hs : R136.actualApproxUpperRep g x < (a.toReal:EReal) := by
      rw [hx,EReal.coe_lt_coe_iff]
      exact hLa
    unfold R136.actualApproxUpperRep at hs
    obtain ⟨_,⟨t,rfl,ht⟩,ht'⟩ := sInf_lt_iff.mp hs
    apply (not_le_of_gt hb)
    refine iInf_le_of_le t (iInf_le_of_le (hL.trans (low t ht))
      (iInf_le_of_le ((superlevel_iff hg x t).mp ht) ?_))
    exact (ENNReal.ofReal_le_ofReal (EReal.coe_lt_coe_iff.mp ht').le).trans_eq
      (ENNReal.ofReal_toReal hat)
  · exact le_iInf fun t => le_iInf fun _ => le_iInf fun ht =>
      ENNReal.ofReal_le_ofReal (low t ((superlevel_iff hg x t).mpr ht))

/-- Compactness gives an admissible center attaining the single-scale supremum. -/
lemma scale_eq [Nonempty (Fin d)] {g : Space d → ℝ} (hg : Integrable g volume)
    (hn : ∀ y, 0 ≤ g y) {α s : ℝ} (hα : 0 < α) (hs : 0 < s) (x : Space d) :
    (scaleMax α g x s).toReal = R136.apertureAvg α g s x := by
  have avg (z : Space d) : ENNReal.ofReal (⨍ y in ball z s, g y) =
      ENNReal.ofReal (R136.ballAvg g z s) := by
    rw [← R136.posBallAvg_real hg hn z hs]
    exact ofReal_setAverage hg.integrableOn (Eventually.of_forall hn)
  obtain ⟨v,hv,hval⟩ := (isCompact_closedBall (0:Space d) (α*s)).exists_sSup_image_eq
    ⟨0,by simp [mem_closedBall,dist_zero_right,mul_nonneg hα.le hs.le]⟩
    (show ContinuousOn (fun v : Space d => R136.ballAvg g (x+v) s) _ from
      ((R136.ballAvg_continuous hg hs).comp (continuous_const.add continuous_id)).continuousOn)
  have hz : ‖x + v - x‖ ≤ α*s := by
    rw [add_sub_cancel_left]
    simpa [mem_closedBall,dist_zero_right] using hv
  have hval' : R136.apertureAvg α g s x = R136.ballAvg g (x+v) s := by
    rw [R136.apertureAvg_eq_offset_image,hval]
  have hp : 0 ≤ R136.apertureAvg α g s x := by
    rw [hval',R136.ballAvg]
    exact div_nonneg (integral_nonneg hn) ENNReal.toReal_nonneg
  suffices he : scaleMax α g x s = ENNReal.ofReal (R136.apertureAvg α g s x) by
    rw [he,ENNReal.toReal_ofReal hp]
  apply le_antisymm
  · refine iSup_le fun z => iSup_le fun h => ?_
    rw [avg]
    exact ENNReal.ofReal_le_ofReal (R136.ballAvg_le_apertureAvg hg α hs x z (by
      rwa [dist_eq_norm]))
  · rw [hval',← avg]
    exact le_iSup_of_le (x+v) (le_iSup_of_le hz le_rfl)

/-- The two dyadic normalizations coincide on each ball, including the line case. -/
lemma quotient_eq [Nonempty (Fin d)] {g : Space d → ℝ} (hg : Integrable g volume)
    (hn : ∀ y, 0 ≤ g y) {α : ℝ} (hα : 0 < α) (G : R136.PolarGradient univ g)
    (x : Space d) (hx : precise g x = R136.actualPreciseRep g x) :
    quotient α g (polarMeasure G) x = fun k : ℕ =>
      (((R136.apertureAvg α g (R136.dyadicRadius k) x - R136.actualPreciseRep g x) /
      ((R136.dyadicRadius k / R136.dyadicRadius k ^ d) *
      (G.mass (ball x (4 * R136.dyadicRadius k))).toReal) : ℝ) : EReal) := by
  funext k
  have hs := R136.dyadicRadius_pos k
  have he : ((2:ℝ)^k)⁻¹ = R136.dyadicRadius k := (inv_pow _ _).symm
  unfold quotient
  dsimp only
  rw [he,scale_eq hg hn hα hs,hx,polar_variation,measureReal_def,
    zpow_sub₀ hs.ne',zpow_one,zpow_natCast]

/-- Theorem 1.1. A uniform positive dyadic limsup holds on the diffuse part
of D|u|. Strict detachment holds almost everywhere for the Cantor variation of u. -/
theorem theorem_1_1 (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ (u : Space d → ℝ) (Du : Derivative d), BV u Du →
      let g := fun y => |u y|
      (∃ Dg : Derivative d, BV g Dg ∧
        ∀ᵐ x ∂(diffuse g Dg), ApproxValue g x (precise g x) ∧
          (∀ s : ℝ, 0 < s → 0 < Dg.variation (ball x (4 * s))) ∧
          (c : EReal) ≤ limsup (quotient α g Dg x) atTop) ∧
      ∃ Z, SingularCarrier Du Z ∧ ∀ᵐ x ∂(cantor u Du Z), upper g x < maximal α u x := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨c,hc,H⟩ := R136.actual_strongContinuity_detachment_limsup (d := d) α hα
  refine ⟨c,hc,?_⟩
  intro u Du hu
  let g := fun y => |u y|
  have hg : Integrable g volume := hu.1.abs
  have hn : ∀ y, 0 ≤ g y := fun _ => abs_nonneg _
  obtain ⟨G,_⟩ := polar_of_derivative hu.2
  have hD := derivative_unique hu.2 (polar_bv hu.1 G).2
  obtain ⟨P,_⟩ := R136.actualBV_absolute_polar hu.2.1 G
  constructor
  · letI : IsFiniteMeasure P.mass := ⟨P.finite⟩
    refine ⟨polarMeasure P,polar_bv hg P,?_⟩
    unfold diffuse
    rw [polar_variation]
    have h := ae_imp_of_ae_restrict (H g hg P)
    filter_upwards [off_jump_strong hd hg P,ae_restrict_of_ae h,
      ae_restrict_of_ae (R136.ae_all_ball_mass_pos P.mass)] with x hx hlim hpos
    have hs : R136.strongApproxValue g x (R136.actualPreciseRep g x) := by
      rwa [R136.strongContinuityLocus_canonical hg] at hx
    have hp := R136.preciseRep_nonneg_on_strongLocus hg hn hx
    have he : precise g x = R136.actualPreciseRep g x := by
      rw [precise,upper_eq hg.locallyIntegrable hp
        (R136.actualApproxUpper_eq_strong hg.locallyIntegrable hs),ENNReal.toReal_ofReal hp]
    refine ⟨he.symm ▸ approx_of_strong hg.locallyIntegrable hs,
      fun s hs => hpos (4*s) (by positivity),?_⟩
    rw [quotient_eq hg hn hα P x he]
    exact hlim hx
  · obtain ⟨Z,hZ,_⟩ := singular_carrier Du hu.2.2.1
    refine ⟨Z,hZ,?_⟩
    rw [cantor,hD,polar_variation,maximal_eq hu.1]
    apply ae_mono (Measure.restrict_mono inter_subset_right (le_refl _))
    have h := ae_imp_of_ae_restrict (R136.absolute_strongLocus_strict_contact α hα hu.1 G)
    filter_upwards [off_jump_strong hd hu.1 G,ae_restrict_of_ae h] with x hx hdet
    have hs : R136.strongApproxValue u x (R136.actualPreciseRep u x) := by
      rwa [R136.strongContinuityLocus_canonical hu.1] at hx
    rw [upper_eq hg.locallyIntegrable (abs_nonneg _)
      (R136.actualApproxUpper_eq_strong hg.locallyIntegrable (R136.strongApproxValue_abs hs))]
    exact hdet hx

open MeasureTheory.Measure

/-- A full approximate value is the only possible trace on any open half-space.
An interior subball of fixed relative radius prevents two distinct values. -/
lemma trace_unique [Nonempty (Fin d)] {g : Space d → ℝ} {x e : Space d} {a b : ℝ}
    (he : ‖e‖ = 1) (ha : ApproxValue g x a) (hb : Trace g x e b) : a = b := by
  by_contra h
  let δ := |a-b| / 3
  have hp : 0 < |a-b| := abs_pos.mpr (sub_ne_zero.mpr h)
  have hδ : 0 < δ := by unfold δ; positivity
  let A := {y | δ < |g y - a|}
  let B := {y | 0 < inner ℝ (y-x) e ∧ δ < |g y - b|}
  have ht : Tendsto (fun r => volume (A ∩ ball x r) / volume (ball x r) +
      volume (B ∩ ball x r) / volume (ball x r)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [add_zero] using
      (density_iff.mp (ha δ hδ)).add (density_iff.mp (hb δ hδ))
  have hle : ENNReal.ofReal ((1/4:ℝ)^d) ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [← R136.subball_volume_ratio x (x+(r/2)•e) hr,← ENNReal.add_div]
    apply ENNReal.div_le_div_right
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro y hy
    obtain ⟨hy',hh⟩ := R136.high_subball x e he hr hy
    by_cases hya : δ < |g y - a|
    · exact Or.inl ⟨hya,hy'⟩
    refine Or.inr ⟨⟨hh,?_⟩,hy'⟩
    have htri := abs_sub_le a (g y) b
    rw [abs_sub_comm a (g y)] at htri
    unfold δ at *
    linarith
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (by positivity))) hle

/-- A mean model whose two values differ gives the same oriented density traces
for every input representative equal almost everywhere. -/
lemma jump_transfer {g v : Space d → ℝ} (hg : LocallyIntegrable g volume)
    (heq : g =ᵐ[volume] v) {x e : Space d} {a b : ℝ} (he : ‖e‖ = 1) (hab : a < b)
    (h : Tendsto (fun r => R136.posBallAvg (R136.stepError v a b x e) x r)
      (𝓝[>] (0:ℝ)) (𝓝 0)) : JumpNormal g x e := by
  refine ⟨he,a,b,hab,step_traces hg ?_⟩
  refine h.congr fun r => ?_
  unfold R136.posBallAvg
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae heq] with y hy
  simp only [R136.stepError,hy]

/-- The trace-based set agrees almost everywhere with the measurable core. -/
lemma jump_core {n : ℕ} (hn : 1 ≤ n) {g v : Space (n+1) → ℝ}
    (hg : LocallyIntegrable g volume) (heq : g =ᵐ[volume] v)
    (hm : Measurable v) (hN : ∀ y, 0 ≤ v y) (G : R136.PolarGradient univ v) :
    jumpSet g =ᵐ[R136.surfaceMeasure n] R136.actualJumpCore v := by
  letI : Nonempty (Fin (n+1)) := ⟨0⟩
  have h := R136.actualJumpSet_eq_continuity_complement_ae hn hm (hg.congr heq) hN G
  filter_upwards [(R136.surfaceMeasure_ac_hausdorff n).ae_le h] with x hx
  refine ⟨?_,?_⟩
  · rintro ⟨e,he,a,b,hab,ha,hb⟩ ⟨p,hp⟩
    have H := approx_of_strong hg (R136.strongApproxValue_ae_congr heq.symm hp)
    exact hab.ne ((trace_unique (by rw [norm_neg,he]) H ha).symm.trans (trace_unique he H hb))
  · intro hJ
    have hx' : x ∈ R136.actualJumpSet v := hx.mpr hJ
    obtain ⟨a,b,e,he,hab,ht⟩ := hx'
    exact ⟨e,jump_transfer hg heq he hab ht⟩

/-- The source and target restrictions agree on the actual trace-defined set. -/
lemma surface_eq {n : ℕ} (hn : 1 ≤ n) (g : Space (n+1) → ℝ) :
    surface g = (R136.surfaceMeasure n).restrict (jumpSet g) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  simp only [surface,normalizedHausdorff,Nat.add_sub_cancel,R136.surfaceMeasure,
    surface_factor_eq]

/-- The exact singular formula for every positive aperture, including the
orientation of the two traces and the integral identity on all Borel sets. -/
theorem singular_formula {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (hα : 0 < α)
    (u : Space (n+1) → ℝ) (Du : Derivative (n+1)) (hu : BV u Du) :
    SingularFormula α u := by
  unfold SingularFormula
  dsimp only
  rw [surface_eq hn]
  letI : Nonempty (Fin (n+1)) := ⟨0⟩
  let g := fun y => |u y|
  have hg : Integrable g volume := hu.1.abs
  let v := fun y => |hu.1.1.mk u y|
  have hm : Measurable v := hu.1.1.stronglyMeasurable_mk.measurable.abs
  have he : g =ᵐ[volume] v := hu.1.1.ae_eq_mk.fun_comp abs
  have hi := hg.congr he
  have hN : ∀ y, 0 ≤ v y := fun _ => abs_nonneg _
  obtain ⟨P,_⟩ := polar_of_derivative hu.2
  obtain ⟨Q,_⟩ := R136.actualBV_absolute_polar hu.2.1 P
  let G := R136.polarGradient_ae_congr Q he
  obtain ⟨_,_,H⟩ := R136.actual_R136_positive_aperture_global_BV hn α hα
  obtain ⟨hl,K,_⟩ := H v hi G hN
  have hM : maximal α u = R136.posMax α (fun y => ENNReal.ofReal (v y)) :=
    (maximal_eq hu.1 α).trans (R136.posMax_ae_congr_all (he.fun_comp ENNReal.ofReal) α)
  have hU : output α u = R136.actualMaxReal α v := by
    funext x
    exact congrArg ENNReal.toReal (congrFun hM x)
  have hD : HasDerivative (output α u) (polarMeasure K) := by rw [hU]; exact polar_derivative hl K
  obtain ⟨Z,hZ,hZ'⟩ := singular_carrier _ hD.2.1
  rw [polar_variation] at hZ'
  obtain ⟨hmF,hF⟩ := singular_height hn hα hi hN G hl K
  let J := R136.actualJumpCore v
  let μ := R136.surfaceMeasure n
  let σ := μ.restrict (jumpSet g)
  have hJ : MeasurableSet J := (R136.strongContinuityLocus_local_measurable hi.locallyIntegrable).compl
  have hσ : σ = μ.restrict J := Measure.restrict_congr_set
    (jump_core hn hg.locallyIntegrable he hm hN G)
  let ν := fun x => if JumpNormal g x (G.polar x) then G.polar x else
    if h : x ∈ jumpSet g then Classical.choose h else 0
  have hν (x) (hx : x ∈ jumpSet g) : JumpNormal g x (ν x) := by
    unfold ν
    split
    · assumption
    · exact Classical.choose_spec (show ∃ e, JumpNormal g x e from hx)
  have hmodel := jump_model hn hα hm hi hN G hl K
  have hpoint : ∀ᵐ x ∂σ, (maximal α u x < ⊤ ∧ upper g x < ⊤) ∧
      (jumpHeight K x).toReal • K.polar x = jumpDensity α u ν x := by
    rw [hσ]
    filter_upwards [ae_restrict_mem hJ,ae_restrict_of_ae hmodel] with x hx h
    obtain ⟨a,b,hb,hab,hnorm,ht,hup,hval⟩ := h.2.2.2 hx
    have hn' := jump_transfer hg.locallyIntegrable he hnorm hab ht
    have hv : ν x = G.polar x := if_pos hn'
    have hup' := upper_eq hg.locallyIntegrable hb
      ((congrFun (R136.actualApproxUpperRep_ae_eq he) x).trans hup)
    refine ⟨⟨by rw [hM]; exact h.1,by rw [hup']; exact ENNReal.ofReal_lt_top⟩,?_⟩
    rw [jumpDensity,precise,hup',ENNReal.toReal_ofReal hb,hU,hv]
    exact hval
  have hf : ∀ᵐ x ∂μ, jumpHeight K x < ⊤ := hmodel.mono fun _ h => h.2.1
  have hmass : K.mass.restrict Z = σ.withDensity (jumpHeight K) := by
    rw [← hZ',hF,hσ,← withDensity_indicator hJ]
    apply withDensity_congr_ae
    filter_upwards [hmodel] with x hx
    by_cases h : x ∈ J
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h,hx.2.2.1 h]
  have hiK : Integrable K.polar (σ.withDensity (jumpHeight K)) := by
    rw [← hmass]
    exact (R136.polarGradient_integrable K).restrict
  have hfσ : ∀ᵐ x ∂σ, jumpHeight K x < ⊤ := ae_restrict_of_ae hf
  have heq : (fun x => (jumpHeight K x).toReal • K.polar x) =ᵐ[σ] jumpDensity α u ν :=
    hpoint.mono fun _ h => h.2
  have hint : Integrable (jumpDensity α u ν) σ :=
    ((integrable_withDensity_iff_integrable_smul' hmF hfσ).mp hiK).congr heq
  refine ⟨?_,hpoint.mono (fun _ h => h.1),polarMeasure K,Z,ν,hD,hZ,hν,hint,?_⟩
  · rw [hM]
    exact (R136.posMax_nonnegative_ae_finite hα.le hi hN).mono fun _ h => lt_top_iff_ne_top.mpr h
  · intro S hS
    rw [polarMeasure,withDensityᵥ_apply (R136.polarGradient_integrable K) (hS.inter hZ.1),
      ← Measure.restrict_restrict hS,hmass,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hmF (ae_restrict_of_ae hfσ) K.polar hS]
    exact integral_congr_ae (ae_restrict_of_ae heq)

/-- Theorem 1.2. The exact singular derivative formula holds at every positive aperture.
The uniform BV-to-Sobolev estimate holds precisely at apertures at least one. -/
theorem theorem_1_2 (hd : 2 ≤ d) (α : ℝ) (hα : 0 < α) :
    (∀ (u : Space d → ℝ) (Du : Derivative d), BV u Du → SingularFormula α u) ∧
    ((∃ C : ℝ, 0 < C ∧ ∀ (u : Space d → ℝ) (Du : Derivative d),
       BV u Du → SobolevEstimate α C u Du) ↔ 1 ≤ α) := by
  refine ⟨?_,threshold_iff hd α hα⟩
  cases d with
  | zero => omega
  | succ n =>
    intro u Du hu
    have hn : 1 ≤ n := by omega
    exact singular_formula hn α hα u Du hu

end PTZ.R136
