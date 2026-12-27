module

public import Mathlib
public import R136.EndpointBridge
public import R136.BVLipschitzCutoff
public import R136.BVActualW11
public import R136.BVStepDensityUpgrade
public import R136.ActualWeakType
public import R136.DensityEndpoint

/-!
# Strong two-sided models for signed inputs

The nonnegative structure theorem in the source covers dimensions at least two.
Translations before taking absolute values recover signed inputs. In dimension
one the primitive of the polar measure yields the two one-sided values directly.
-/

@[expose] public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Metric Set Filter R136
open scoped ENNReal Topology Classical ContDiff

namespace PTZ.R136

set_option maxHeartbeats 2400000

variable {d : ℕ}

/-- The two traces are allowed to appear in either order. -/
def HasStep (u : BVSpace d → ℝ) (x : BVSpace d) : Prop :=
  ∃ (a b : ℝ) (e : BVSpace d), ‖e‖ = 1 ∧
    Tendsto (fun r : ℝ => posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0)

/-- Changing the function on a volume-null set leaves the model unchanged at every center. -/
lemma step_congr {u v : BVSpace d → ℝ} (h : u =ᵐ[volume] v) {x : BVSpace d}
    (hu : HasStep u x) : HasStep v x := by
  obtain ⟨a,b,e,he,ht⟩ := hu
  refine ⟨a,b,e,he,ht.congr (fun r => ?_)⟩
  unfold posBallAvg
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae h] with y hy
  simp only [stepError,hy]

/-- Translating beyond both absolute trace values bounds the sign-folding error. -/
lemma folded_error (s t a m : ℝ) (ht : t ≤ m) :
    |s - (a - m)| ≤ abs (|s - (-m)| - a) + (abs (|s| - t) + abs (|s| - t)) := by
  rcases le_total 0 (s - (-m)) with h|h
  · rw [abs_of_nonneg h,show s - (a - m) = s - -m - a by ring]
    exact le_add_of_nonneg_right (add_nonneg (abs_nonneg _) (abs_nonneg _))
  · rw [abs_of_nonpos h]
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self (-(s - -m) - a), neg_le_abs (-(s - -m) - a),
      le_abs_self (|s| - t), neg_le_abs s, abs_nonneg (|s| - t)]

/-- Combine the translated model with the tail control given by the unshifted one. -/
lemma recover_signed_step {u : BVSpace d → ℝ} (hm : Measurable u) {x : BVSpace d}
    (h : ∀ m : ℕ, HasStep (fun y => |u y - (-(m:ℝ))|) x) : HasStep u x := by
  have h0 : HasStep (fun y => |u y|) x := by simpa using h 0
  obtain ⟨a,b,e,_,ht⟩ := h0
  obtain ⟨m,hm'⟩ := exists_nat_gt (max a b)
  obtain ⟨c,f,v,hv,hs⟩ := h m
  let A := stepError (fun y => |u y|) a b x e
  let B := stepError (fun y => |u y - (-(m:ℝ))|) c f x v
  have hA : Measurable A := stepError_measurable hm.abs _ _ _ _
  have hB : Measurable B := stepError_measurable (hm.sub measurable_const).abs _ _ _ _
  have hb : Tendsto (fun r => posBallAvg B x r + (posBallAvg A x r + posBallAvg A x r))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa only [add_zero] using hs.add (ht.add ht)
  refine ⟨c-m,f-m,v,hv,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => zero_le) ?_⟩
  intro r
  change posBallAvg (stepError u (c - m) (f - m) x v) x r ≤ posBallAvg B x r + (posBallAvg A x r + posBallAvg A x r)
  rw [← posAvg_add hA.aemeasurable, ← posAvg_add hB.aemeasurable]
  unfold posBallAvg
  apply ENNReal.div_le_div_right
  apply lintegral_mono
  intro y
  dsimp only [A,B,stepError]
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
    ← ENNReal.ofReal_add (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  have hle : (if y ∈ highHalf x e then b else a) ≤ (m:ℝ) := by
    split <;> exact le_trans (by first | exact le_max_right a b | exact le_max_left a b) hm'.le
  by_cases hy : y ∈ highHalf x v
  · simp only [if_pos hy]
    exact folded_error _ _ _ _ hle
  · simp only [if_neg hy]
    exact folded_error _ _ _ _ hle

/-- The countable family of shifted absolute values has simultaneous strong models
at almost every point for codimension-one Hausdorff measure. -/
theorem signed_step_higher {n : ℕ} (hn : 1 ≤ n) {u : BVSpace (n+1) → ℝ}
    (hu : LocallyIntegrable u volume) (G : PolarGradient univ u) :
    ∀ᵐ x ∂μH[(n:ℝ)], HasStep u x := by
  let w := hu.aestronglyMeasurable.mk u
  have hm : Measurable w := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : u =ᵐ[volume] w := hu.aestronglyMeasurable.ae_eq_mk
  have hw := hu.congr he
  let F := polarGradient_ae_congr G he
  have h (m : ℕ) : ∀ᵐ x ∂μH[(n:ℝ)], HasStep (fun y => |w y - (-(m:ℝ))|) x := by
    have hl := datum_sub_const_locallyIntegrable hw (-(m:ℝ))
    obtain ⟨H,_⟩ := actualBV_absolute_polar hl (subtractConstantPolar hw F (-(m:ℝ)))
    have hi : LocallyIntegrable (fun y => |w y - (-(m:ℝ))|) volume := by
      simpa only [Real.norm_eq_abs] using locallyIntegrableOn_univ.mp (hl.locallyIntegrableOn univ).norm
    filter_upwards [actualBV_nonnegative_local_step_ae hn (hm.sub measurable_const).abs hi
      (fun _ => abs_nonneg _) H] with x hx
    obtain ⟨a,b,e,he,_,ht⟩ := hx
    exact ⟨a,b,e,he,ht⟩
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact step_congr he.symm (recover_signed_step hm hx)

section Line

/-- A choice of positive direction on the Euclidean line. -/
def axis : BVSpace 1 := EuclideanSpace.basisFun (Fin 1) ℝ 0

/-- The chosen axis is a unit vector. -/
lemma axis_norm : ‖axis‖ = 1 := (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.1 0

/-- Every vector on the line is its scalar projection times the chosen direction. -/
lemma axis_expand (v : BVSpace 1) : inner ℝ v axis • axis = v := by
  let B := EuclideanSpace.basisFun (Fin 1) ℝ
  have h := B.sum_repr v
  rw [Fin.sum_univ_one, B.repr_apply_apply, real_inner_comm] at h
  exact h

/-- The normal flux identity on the line has a zero-dimensional transverse integral. -/
lemma line_flux (y : BVSpace 1) {φ : BVSpace 1 → ℝ} (hc : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (v : BVSpace 1) :
    -(∫ z, stepReal 0 1 axis (z-y) * fderiv ℝ φ z v) = inner ℝ axis v * φ y := by
  let B := EuclideanSpace.basisFun (Fin 1) ℝ
  have hc' : ContDiff ℝ ∞ (fun z => φ (z+y)) := hc.comp (contDiff_id.add contDiff_const)
  have hk' : HasCompactSupport (fun z => φ (z+y)) := hk.comp_homeomorph (Homeomorph.addRight y)
  have h := halfspaceFlux_vector (n := 0) B 0 0 1 hc' hk' v
  have hzero : lineChart B 0 (0, (0 : Fin 0 → ℝ)) = 0 := by
    apply B.repr.injective
    ext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    rw [map_zero]
    change _ = (0:ℝ)
    rw [B.repr_apply_apply,real_inner_comm,lineChart_inner_same]
  rw [← integral_add_right_eq_self (μ := (volume : Measure (BVSpace 1)))
    (fun z => stepReal 0 1 axis (z-y) * fderiv ℝ φ z v) y]
  rw [Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ),integral_dirac,hzero] at h
  simpa only [axis,B,add_sub_cancel_right,fderiv_comp_add_right,zero_add,sub_zero,one_mul] using h

variable {u : BVSpace 1 → ℝ} (G : PolarGradient univ u)

/-- The scalar density producing the signed derivative on the oriented line. -/
def lineWeight (y : BVSpace 1) : ℝ := inner ℝ (G.polar y) axis

/-- The density is integrable against the polar mass. -/
lemma lineWeight_integrable : Integrable (lineWeight G) G.mass := by
  have hm : Measurable (lineWeight G) := G.polar_measurable.inner measurable_const
  apply (polarGradient_integrable G).norm.mono' hm.aestronglyMeasurable
  filter_upwards with y
  change ‖inner ℝ (G.polar y) axis‖≤‖G.polar y‖
  simpa only [axis_norm,mul_one] using norm_inner_le_norm (𝕜 := ℝ) (G.polar y) axis

/-- The contribution of an individual derivative location to the primitive. -/
def impulse (z y : BVSpace 1) : ℝ := stepReal 0 1 axis (z-y) * lineWeight G y

/-- Joint measurability of the half-line kernel. -/
lemma impulse_measurable : Measurable (Function.uncurry (impulse G)) := by
  have hm : Measurable (stepReal 0 1 axis) :=
    measurable_const.ite (measurableSet_highHalf _ _) measurable_const
  have hw : Measurable (lineWeight G) := G.polar_measurable.inner measurable_const
  exact (hm.comp (measurable_fst.sub measurable_snd)).mul (hw.comp measurable_snd)

/-- The contribution is bounded by the absolute density. -/
lemma impulse_bound (z y : BVSpace 1) : ‖impulse G z y‖ ≤ ‖lineWeight G y‖ := by
  unfold impulse stepReal
  split <;> simp

/-- Integrability of every slice in the derivative variable. -/
lemma impulse_integrable (z : BVSpace 1) : Integrable (impulse G z) G.mass :=
  (lineWeight_integrable G).mono
    (((impulse_measurable G).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (Eventually.of_forall (impulse_bound G z))

/-- A primitive built by integrating right half-lines. -/
def primitive (z : BVSpace 1) : ℝ := ∫ y, impulse G z y ∂G.mass

/-- The primitive is bounded and locally integrable. -/
lemma primitive_local : LocallyIntegrable (primitive G) volume := by
  letI : IsFiniteMeasure G.mass := ⟨G.finite⟩
  let C := ∫ y, ‖lineWeight G y‖ ∂G.mass
  apply (locallyIntegrable_const C).mono
  · exact (impulse_measurable G).stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  filter_upwards with z
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono (impulse_integrable G z).norm (lineWeight_integrable G).norm
      (impulse_bound G z)).trans (le_abs_self C))

/-- Fubini and the translated flux identity recover the distributional derivative. -/
lemma primitive_ibp {φ : BVSpace 1 → ℝ} (hc : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (v : BVSpace 1) :
    ∫ z, primitive G z * fderiv ℝ φ z v = ∫ z, u z * fderiv ℝ φ z v := by
  letI : IsFiniteMeasure G.mass := ⟨G.finite⟩
  let F := fun z => fderiv ℝ φ z v
  have hF : Continuous F := (hc.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hi : Integrable F volume := hF.integrable_of_hasCompactSupport (hk.fderiv_apply ℝ v)
  have h : Integrable (Function.uncurry (fun z y => impulse G z y * F z))
      (volume.prod G.mass) := by
    apply (hi.norm.mul_prod (lineWeight_integrable G).norm).mono'
      ((impulse_measurable G).mul (hF.measurable.comp measurable_fst)).aestronglyMeasurable
    filter_upwards with p
    change ‖impulse G p.1 p.2 * F p.1‖ ≤ _
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (impulse_bound G _ _) (norm_nonneg _)
  apply neg_injective
  rw [G.ibp φ hc hk (subset_univ _) v]
  change -(∫ z, (∫ y, impulse G z y ∂G.mass) * F z) = _
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap h, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  have hp : lineWeight G y * inner ℝ axis v = inner ℝ (G.polar y) v := by
    rw [lineWeight,← real_inner_smul_left,axis_expand]
  simp only [impulse,F,mul_right_comm (stepReal _ _ _ _) (lineWeight G y),integral_mul_const]
  have hflux := line_flux y hc hk v
  linear_combination lineWeight G y * hflux + φ y * hp

/-- Removing the possible atom at the center leaves a continuous primitive there. -/
lemma primitive_split (x : BVSpace 1) :
    ∃ (f : BVSpace 1 → ℝ) (a : ℝ), ContinuousAt f x ∧
      ∀ z, primitive G z = f z + (if z ∈ highHalf x axis then a else 0) := by
  letI : IsFiniteMeasure G.mass := ⟨G.finite⟩
  let V := fun z y => if y = x then (0:ℝ) else impulse G z y
  let W := fun y => if y = x then lineWeight G y else 0
  have hm (z : BVSpace 1) : Measurable (V z) := by
    have hstep : Measurable (stepReal 0 1 axis) :=
      measurable_const.ite (measurableSet_highHalf _ _) measurable_const
    have hw0 : Measurable (lineWeight G) := G.polar_measurable.inner measurable_const
    have hsub : Measurable (fun y : BVSpace 1 => z-y) := measurable_id.const_sub z
    have hstepz : Measurable (fun y : BVSpace 1 => stepReal 0 1 axis (z-y)) := hstep.comp hsub
    have hImp : Measurable (impulse G z) := by
      unfold impulse
      exact hstepz.fun_mul hw0
    exact measurable_const.ite (measurableSet_singleton x) hImp
  have hb (z y) : ‖V z y‖ ≤ ‖lineWeight G y‖ := by
    unfold V
    split
    · simp
    · exact impulse_bound G _ _
  have hi (z) : Integrable (V z) G.mass :=
    (lineWeight_integrable G).mono (hm z).aestronglyMeasurable (Eventually.of_forall (hb z))
  have hw : Integrable W G.mass := by
    have hw' : Measurable (lineWeight G) := G.polar_measurable.inner measurable_const
    apply (lineWeight_integrable G).mono
      (hw'.ite (measurableSet_singleton x) measurable_const).aestronglyMeasurable
    filter_upwards with y
    change ‖if y=x then lineWeight G y else 0‖≤‖lineWeight G y‖
    split <;> simp
  refine ⟨fun z => ∫ y, V z y ∂G.mass, ∫ y, W y ∂G.mass, ?_, ?_⟩
  · apply continuousAt_of_dominated (F := V)
      (Eventually.of_forall fun z => (hm z).aestronglyMeasurable)
      (Eventually.of_forall fun z => Eventually.of_forall (hb z)) (lineWeight_integrable G).norm
    filter_upwards with y
    by_cases hy : y = x
    · simpa [V,hy] using (continuousAt_const (x := x) (y := (0:ℝ)))
    have hn : inner ℝ (x - y) axis ≠ 0 := by
      intro h
      have he := axis_expand (x - y)
      rw [h,zero_smul] at he
      exact hy (sub_eq_zero.mp he.symm).symm
    have hc : Continuous (fun z => inner ℝ (z - y) axis) :=
      (continuous_id.sub continuous_const).inner continuous_const
    rcases lt_or_gt_of_ne hn with hn'|hn'
    · refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(hc.continuousAt (x := x)).eventually (gt_mem_nhds hn')] with z hz
      simp [V,hy,impulse,stepReal,highHalf,not_lt.mpr hz.le]
    · refine (continuousAt_const (y := lineWeight G y)).congr_of_eventuallyEq ?_
      filter_upwards [(hc.continuousAt (x := x)).eventually (lt_mem_nhds hn')] with z hz
      simp [V,hy,impulse,stepReal,highHalf,hz]
  · intro z
    by_cases hz : z ∈ highHalf x axis
    · rw [if_pos hz, ← integral_add (hi z) hw]
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y = x
      · subst y
        change 0 < inner ℝ (z-x) axis at hz
        simp [V,W,impulse,stepReal,highHalf,hz]
      · simp [V,W,hy]
    · rw [if_neg hz, add_zero]
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y = x
      · subst y
        have h : ¬ 0 < inner ℝ (z-x) axis := hz
        simp [V,impulse,stepReal,highHalf,h]
      · simp [V,hy]

include G in
/-- The local constant in the primitive representation shifts both values by the same amount. -/
theorem signed_step_line (hu : LocallyIntegrable u volume) (x : BVSpace 1) : HasStep u x := by
  have hzero : zeroDistributionOn (ball x 1) (fun y => u y - primitive G y) := by
    intro φ hc hk _ v
    simp_rw [sub_mul]
    rw [integral_sub (local_test_product_integrable hu φ (hc.of_le (by norm_num)) hk v)
      (local_test_product_integrable (primitive_local G) φ (hc.of_le (by norm_num)) hk v),
      primitive_ibp G hc hk, sub_self]
  obtain ⟨c,hc⟩ := zeroDistribution_const_ball (hu.sub (primitive_local G)) x zero_lt_one hzero
  obtain ⟨f,a,hf,he⟩ := primitive_split G x
  refine ⟨f x + c,f x + c + a,axis,axis_norm,(strongApproxValue_continuous hf).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with r hr
  unfold posBallAvg
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_mono (Measure.restrict_mono (ball_subset_ball hr.2.le) (le_refl _)) hc]
    with y hy
  change u y - primitive G y = c at hy
  rw [he] at hy
  dsimp only [stepError]
  congr 2
  split_ifs at hy ⊢ <;> linarith

end Line

/-- A strong two-valued model exists almost everywhere for variation, in every positive dimension. -/
theorem signed_step_variation (hd : 1 ≤ d) {u : BVSpace d → ℝ}
    (hu : LocallyIntegrable u volume) (G : PolarGradient univ u) :
    ∀ᵐ x ∂G.mass, HasStep u x := by
  cases d with
  | zero => omega
  | succ n =>
    by_cases hn : 1 ≤ n
    · exact (actualBV_mass_ac_hausdorff hu G).ae_le (signed_step_higher hn hu G)
    have : n = 0 := by omega
    subst n
    exact Eventually.of_forall (signed_step_line G hu)

/-- The measurable density hidden in the jump formula is the output jump
height, set to zero off the output jump core. -/
def jumpHeight {n : ℕ} {U : BVSpace (n+1) → ℝ} (K : PolarGradient univ U) :=
  (actualJumpCore U).indicator (BVJumpHeight K.mass)

/-- The calibrated surface measure and this measurable height recover singular variation. -/
lemma singular_height {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {v : BVSpace (n+1) → ℝ} (hi : Integrable v volume) (hN : ∀ y, 0 ≤ v y)
    (G : PolarGradient univ v) (hl : LocallyIntegrable (actualMaxReal α v) volume)
    (K : PolarGradient univ (actualMaxReal α v)) :
    Measurable (jumpHeight K) ∧
    K.mass.singularPart volume = (surfaceMeasure n).withDensity (jumpHeight K) := by
  letI : Nonempty (Fin (n+1)) := ⟨0⟩
  have hm := actualMaxReal_measurable hα.le v
  have hU : ∀ x, 0 ≤ actualMaxReal α v x := fun _ => ENNReal.toReal_nonneg
  have hJ : MeasurableSet (actualJumpCore (actualMaxReal α v)) :=
    (strongContinuityLocus_local_measurable hl).compl
  refine ⟨(BVJumpHeight_measurable _).indicator hJ,?_⟩
  rw [actualSingular_mass_of_noCantor hn hm hl hU K (actual_maximal_no_Cantor hα hi hN G hl K),
    actual_jump_measure_exact hn hm hl hU K,jumpHeight,withDensity_indicator hJ]

/-- On the input jump core the polar vector is the high-side normal, and
the output polar vector agrees with it whenever the jump height is positive. -/
lemma jump_model {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {v : BVSpace (n+1) → ℝ} (hm : Measurable v)
    (hi : Integrable v volume) (hN : ∀ y, 0 ≤ v y)
    (G : PolarGradient univ v) (hl : LocallyIntegrable (actualMaxReal α v) volume)
    (K : PolarGradient univ (actualMaxReal α v)) :
    ∀ᵐ x ∂surfaceMeasure n,
      posMax α (fun y => ENNReal.ofReal (v y)) x < ⊤ ∧
      jumpHeight K x < ⊤ ∧
      (x ∉ actualJumpCore v → jumpHeight K x = 0) ∧
      (x ∈ actualJumpCore v → ∃ a b : ℝ, 0 ≤ b ∧ a < b ∧ ‖G.polar x‖ = 1 ∧
        Tendsto (fun r => posBallAvg (stepError v a b x (G.polar x)) x r)
          (𝓝[>] (0:ℝ)) (𝓝 0) ∧ actualApproxUpperRep v x = (b:EReal) ∧
        (jumpHeight K x).toReal • K.polar x = max (b - actualMaxReal α v x) 0 • G.polar x) := by
  letI : Nonempty (Fin (n+1)) := ⟨0⟩
  have hS := surfaceMeasure_ac_hausdorff n
  filter_upwards [hS.ae_le (actualBV_nonnegative_step_ae hn hm hi hN G),
    hS.ae_le (actualBV_jump_polar_density_hausdorff_ae hn hm hi.locallyIntegrable G),
    actualMax_jump_ae hn hα hm hi hN G hl K] with x hstep hpol hJ
  obtain ⟨a,b,e,he,hab,hE⟩ := hstep
  have ha := step_trace_nonneg hm hN x e he hab hE
  have hb := ha.trans hab
  have hf := step_model_finite_value hα.le ha hab hm hi hN x e hE
  have hup := actualApproxUpper_eq_step_upper hm x e he hab hE
  have hF : jumpHeight K x = (actualJumpCore v).indicator
      (fun y => ENNReal.ofReal (max ((actualApproxUpperRep v y).toReal - actualMaxReal α v y) 0)) x :=
    hJ.1
  have hz (hx : x ∉ actualJumpCore v) : jumpHeight K x = 0 :=
    hF.trans (Set.indicator_of_notMem hx _)
  refine ⟨lt_top_iff_ne_top.mpr hf,?_,hz,?_⟩
  · rw [hF]
    by_cases hx : x ∈ actualJumpCore v
    · rw [Set.indicator_of_mem hx]
      exact ENNReal.ofReal_lt_top
    · rw [Set.indicator_of_notMem hx]
      exact ENNReal.zero_lt_top
  intro hx
  have hab' : a < b := hab.lt_of_ne (by
    intro h
    subst b
    apply hx
    refine ⟨a,?_⟩
    have heq : stepError v a a x e = (fun z=>ENNReal.ofReal |v z-a|) := by
      funext z; simp only [stepError,ite_self]
    rw [heq] at hE
    exact hE)
  have hp := (hpol a b e he hab' hE).1
  refine ⟨a,b,hb,hab',by rw [hp,he],by rw [hp]; exact hE,hup,?_⟩
  · have hor : (jumpHeight K x).toReal • K.polar x =
        (jumpHeight K x).toReal • G.polar x := by
      by_cases h : x ∈ actualJumpCore (actualMaxReal α v)
      · rw [hJ.2 h]
      · simp [jumpHeight,h]
    rw [hor,hF,Set.indicator_of_mem hx,hup,EReal.toReal_coe,
      ENNReal.toReal_ofReal (le_max_right _ _)]

end PTZ.R136
