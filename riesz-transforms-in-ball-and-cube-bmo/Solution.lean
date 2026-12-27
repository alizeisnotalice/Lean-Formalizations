module

public import Mathlib
public import R248.ActualFullNorm

public import R248.ActualPaperMain

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace PTZ.R248

/-- The physical space with its Euclidean metric and Lebesgue measure. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The range of the full Riesz vector, with Euclidean length. -/
abbrev Target (𝕜 : Type) [RCLike 𝕜] (d : ℕ) := EuclideanSpace 𝕜 (Fin d)

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜]

/-- The two bases consist of all open Euclidean balls or all open parallel cubes. -/
inductive BasisKind where
  /-- All open Euclidean balls. -/
  | balls
  /-- All open cubes parallel to the coordinate axes. -/
  | cubes

/-- A member of the given basis of radius or half side length r. -/
def region (b : BasisKind) (z : Space d) (r : ℝ) : Set (Space d) :=
  match b with
  | .balls => ball z r
  | .cubes => {x | ∀ j : Fin d, |x j - z j| < r}

/-- The centered BMO seminorm with the probability measure on each set. -/
def bmo {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : BasisKind) (p : ℕ) (g : Space d → E) : ℝ≥0∞ :=
  ⨆ (z : Space d) (r : ℝ) (_ : 0 < r),
    let μ : Measure (Space d) := volume.restrict (region b z r)
    eLpNorm (fun x => g x - average μ g) p ((μ univ)⁻¹ • μ)

/-- The constant multiplying the vector kernel in dimension d. -/
def coeff (d : ℕ) : ℝ :=
  Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)

/-- Coordinate j of the normalized principal value kernel. -/
def kernel (j : Fin d) (x : Space d) : ℝ := coeff d * x j / ‖x‖ ^ (d + 1)

/-- A truncation on bounded inputs with the value of the far kernel at the origin
subtracted to fix a representative modulo constants. -/
def truncation (f : Space d → 𝕜) (x : Space d) (ε : ℝ) : Target 𝕜 d :=
  WithLp.toLp 2 fun j : Fin d =>
    ∫ y : Space d,
      ((if ε < ‖x - y‖ then kernel j (x - y) else 0) -
       (if 1 < ‖y‖ then kernel j (-y) else 0)) • f y

/-- A locally integrable representative of the principal value on the whole space. -/
def IsRiesz (f : Space d → 𝕜) (g : Space d → Target 𝕜 d) : Prop :=
  LocallyIntegrable g volume ∧
    ∀ᵐ x ∂volume, Tendsto (truncation f x) (𝓝[>] 0) (𝓝 (g x))

/-- The closed unit ball of scalar L-infinity, using almost everywhere bounds. -/
def UnitInput (f : Space d → 𝕜) : Prop :=
  AEStronglyMeasurable f volume ∧ ∀ᵐ x ∂volume, ‖f x‖ ≤ 1

/-- Auxiliary supremum over inputs and representatives for the fixed output projection. -/
def representativeSup {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : BasisKind) (p : ℕ) (P : Target 𝕜 d → E) : ℝ≥0∞ :=
  ⨆ (f : Space d → 𝕜) (_ : UnitInput f) (g : Space d → Target 𝕜 d) (_ : IsRiesz f g),
    bmo b p (P ∘ g)

set_option maxHeartbeats 2400000

/-- The kernel in the frozen truncation is the real coordinate of the complex one. -/
lemma kernel_cast (j : Fin d) (x : Space d) :
    (kernel j x : ℂ) = R248.Actual.classicalKernel j x := rfl

/-- The physical cutoff keeps each coordinate kernel uniformly bounded. -/
lemma cutoff_bound (j : Fin d) (x : Space d) {ε : ℝ} (hε : 0 < ε) :
    ‖if ε < ‖x‖ then kernel j x else 0‖ ≤ coeff d / ε ^ d := by
  have hc : 0 < coeff d := R248.Actual.rieszConstant_pos d
  split_ifs with h
  · have hh := R248.Actual.classicalKernel_norm_bound j x (norm_pos_iff.mp (hε.trans h))
    rw [← kernel_cast,Complex.norm_real] at hh
    exact hh.trans (div_le_div_of_nonneg_left hc.le (by positivity)
      (pow_le_pow_left₀ hε.le h.le d))
  · rw [norm_zero]
    positivity

/-- Absolute convergence of each compensated truncation for the entire L∞ unit ball.
The near part has a uniform cutoff bound. The far part uses the integrable kernel difference. -/
theorem truncation_integrable (hd : 1 ≤ d) {f : Space d → 𝕜} (hf : UnitInput f)
    (x : Space d) (j : Fin d) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun y : Space d =>
      ((if ε < ‖x - y‖ then kernel j (x - y) else 0) -
       (if 1 < ‖y‖ then kernel j (-y) else 0)) • f y) volume := by
  let R := max 1 (2 * (‖x‖ + ε))
  have hR : 1 ≤ R := le_max_left _ _
  have hx : 2 * (‖x‖ + ε) ≤ R := le_max_right _ _
  let K := fun y : Space d =>
    (if ε < ‖x - y‖ then kernel j (x - y) else 0) -
    (if 1 < ‖y‖ then kernel j (-y) else 0)
  have hk : Measurable (kernel j) :=
    (measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).measurable).div
      (continuous_norm.measurable.pow_const (d+1))
  have hm : Measurable K := by
    unfold K
    apply Measurable.sub
    · exact Measurable.ite (measurableSet_lt measurable_const
        (measurable_const.sub measurable_id).norm)
        (hk.comp (measurable_const.sub measurable_id)) measurable_const
    · exact Measurable.ite (measurableSet_lt measurable_const measurable_norm)
        (hk.comp measurable_id.neg) measurable_const
  have hmeas := hm.aestronglyMeasurable.smul hf.1
  have hnear : IntegrableOn (fun y => K y • f y) (R248.Actual.cutoffRegion R) volume := by
    letI : IsFiniteMeasure (volume.restrict (R248.Actual.cutoffRegion (d := d) R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact R248.Actual.cutoffRegion_finite R⟩
    apply (integrable_const (coeff d / ε ^ d + coeff d / (1 : ℝ) ^ d)).mono' hmeas.restrict
    filter_upwards [ae_restrict_of_ae hf.2] with y hy
    change ‖K y • f y‖≤_
    rw [norm_smul]
    apply (mul_le_of_le_one_right (norm_nonneg _) hy).trans
    unfold K
    apply (norm_sub_le _ _).trans
    apply add_le_add (cutoff_bound j (x-y) hε)
    simpa only [norm_neg] using cutoff_bound j (-y) (ε := 1) zero_lt_one
  have hfar : IntegrableOn (fun y => K y • f y) (R248.Actual.outerRegion R) volume := by
    have ht := R248.Actual.tail_integrable hd j hR (f := fun _ => (1 : ℂ))
      measurable_const (fun _ => by simp) x (by linarith)
    apply ht.norm.mono' hmeas.restrict
    filter_upwards [ae_restrict_of_ae hf.2,
      ae_restrict_mem (R248.Actual.outerRegion_measurable (d := d) R)] with y hy hy'
    have hr : R < ‖y‖ := hy'
    have he : ε < ‖x - y‖ := by
      have hh := norm_sub_norm_le y x
      rw [norm_sub_rev] at hh
      linarith [norm_nonneg x]
    change ‖K y • f y‖≤_
    rw [norm_smul]
    apply (mul_le_of_le_one_right (norm_nonneg _) hy).trans
    unfold K
    rw [if_pos he,if_pos (hR.trans_lt hr),mul_one,← kernel_cast,← kernel_cast,
      ← Complex.ofReal_sub,Complex.norm_real]
  have he : R248.Actual.cutoffRegion (d := d) R ∪ R248.Actual.outerRegion R = univ := by
    ext y
    simp only [R248.Actual.cutoffRegion,R248.Actual.outerRegion,mem_union,mem_setOf_eq,mem_univ,
      iff_true]
    exact le_or_gt _ _
  have hall := hnear.union hfar
  rw [he,integrableOn_univ] at hall
  exact hall

/-- A compensated principal value, whenever it exists, is unique as an almost everywhere class. -/
lemma representative_unique {f : Space d → 𝕜} {g h : Space d → Target 𝕜 d}
    (hg : IsRiesz f g) (hh : IsRiesz f h) : g =ᵐ[volume] h := by
  filter_upwards [hg.2,hh.2] with x hx hy
  exact tendsto_nhds_unique hx hy

/-- Integrability on the open basis sets follows from local integrability. -/
lemma integrable_region (b : BasisKind) (z : Space d) {r : ℝ} (hr : 0 < r)
    {g : Space d → Target 𝕜 d} (hg : LocallyIntegrable g volume) :
    IntegrableOn g (region b z r) volume := by
  cases b with
  | balls => exact (hg.integrableOn_isCompact (isCompact_closedBall z r)).mono_set ball_subset_closedBall
  | cubes =>
    apply (hg.integrableOn_isCompact (isCompact_closedBall z (r * Real.sqrt d))).mono_set
    intro x hx
    exact R248.Actual.geometricRegion_bounded .cube z hr.le (fun i => (hx i).le)

/-- Projection to any coordinate contracts every centered oscillation in the two bases. -/
lemma coordinate_bmo (j : Fin d) (b : BasisKind) (p : ℕ) {g : Space d → Target 𝕜 d}
    (hg : LocallyIntegrable g volume) :
    bmo b p (fun x => g x j) ≤ bmo b p g := by
  let P : Target 𝕜 d →L[ℝ] 𝕜 := (EuclideanSpace.proj (𝕜 := 𝕜) j).restrictScalars ℝ
  unfold bmo
  refine iSup_mono fun z => iSup_mono fun r => iSup_mono fun hr => ?_
  let μ : Measure (Space d) := volume.restrict (region b z r)
  have hi : Integrable g μ := integrable_region b z hr hg
  have havg : average μ (fun x => g x j) = P (average μ g) := by
    rw [average_eq, average_eq, map_smul, ← P.integral_comp_comm hi] <;> rfl
  change eLpNorm (fun x => g x j - average μ (fun y => g y j)) p ((μ univ)⁻¹ • μ) ≤
    eLpNorm (fun x => g x - average μ g) p ((μ univ)⁻¹ • μ)
  rw [havg]
  apply eLpNorm_mono
  · exact ((P.integrable_comp hi).1.sub aestronglyMeasurable_const).mono_ac
      Measure.smul_absolutelyContinuous
  · intro x
    exact PiLp.norm_apply_le (g x - average μ g) j

/-- The middle inequality of Theorem 1.1 for all coordinates and all natural exponents. -/
theorem coordinate_le_vector (𝕜 : Type) [RCLike 𝕜] (j : Fin d) (b : BasisKind) (p : ℕ) :
    representativeSup b p (fun v : Target 𝕜 d => v j) ≤ representativeSup b p (fun v : Target 𝕜 d => v) := by
  unfold representativeSup
  exact iSup_mono fun f => iSup_mono fun _ => iSup_mono fun g =>
    iSup_mono fun h => coordinate_bmo j b p h.1

end PTZ.R248

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology Classical
set_option maxHeartbeats 3000000

namespace R248.Actual
variable {d : ℕ}

/-- Spherical truncation before the additive normalization at infinity. -/
def sharpPV (j : Fin d) (f : Space d → ℂ) (x : Space d) (r : ℝ) : ℂ :=
  ∫ y, (if r < ‖x-y‖ then classicalKernel j (x-y) else 0) * f y

private lemma ballMassPos (x : Space d) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (closedBall x r) :=
  ENNReal.toReal_pos (measure_closedBall_pos volume x hr).ne' measure_closedBall_lt_top.ne

private lemma ballMassMul (x : Space d) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    volume.real (closedBall x (a*r)) = a^d * volume.real (closedBall x r) := by
  rw [Measure.addHaar_real_closedBall volume x (mul_pos ha hr).le,
      Measure.addHaar_real_closedBall volume x hr.le, finrank_euclideanSpace_fin, mul_pow,
      mul_assoc]

private lemma ballMean_add (x : Space d) (s : ℝ) (u v : L2Space d) :
    (⨍ z in closedBall x s, (u+v) z) =
    (⨍ z in closedBall x s, u z) + (⨍ z in closedBall x s, v z) := by
  let S := closedBall x s
  have hS : volume S ≠ ∞ := measure_closedBall_lt_top.ne
  have hM : NullMeasurableSet S volume := measurableSet_closedBall.nullMeasurableSet
  change (⨍ z in S, (u+v) z) = (⨍ z in S, u z) + (⨍ z in S, v z)
  rw [setAverage_eq, setAverage_eq, setAverage_eq, ← L2.inner_indicatorConstLp_one hM hS (u+v),
    inner_add_right, L2.inner_indicatorConstLp_one, L2.inner_indicatorConstLp_one, smul_add]

private lemma meanBoundSq (x : Space d) {s : ℝ} (hs : 0 < s) (u : L2Space d) :
    ‖⨍ z in closedBall x s, u z‖ ^ 2 * volume.real (closedBall x s) ≤ ‖u‖ ^ 2 := by
  let S := closedBall x s
  have hS : volume S ≠ ∞ := measure_closedBall_lt_top.ne
  have hM : NullMeasurableSet S volume := measurableSet_closedBall.nullMeasurableSet
  let I : L2Space d := indicatorConstLp 2 hM hS (1 : ℂ)
  have hI : ‖I‖ ^ 2 = volume.real S := by
    have hS' : MeasurableSet S := measurableSet_closedBall
    rw [l2_norm_sq_integral, ← integral_indicator_one (μ := volume) hS']
    apply integral_congr_ae
    have hi : ⇑I =ᵐ[volume] S.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
    filter_upwards [hi] with y hy
    rw [hy]
    by_cases h : y ∈ closedBall x s <;> simp [S,h]
  have bound : ‖∫ z in S, u z‖ ^ 2 ≤ volume.real S * ‖u‖ ^ 2 := by
    rw [← L2.inner_indicatorConstLp_one hM hS, ← hI, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) I u) _
  have hpos := ballMassPos x hs
  rw [setAverage_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), mul_pow]
  calc
    _ ≤ (volume.real S)⁻¹ ^ 2 * (volume.real S * ‖u‖ ^ 2) * volume.real S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (sq_nonneg _)) hpos.le
    _ = _ := by
      change 0 < volume.real S at hpos
      field_simp

private lemma reflectBall (x y : Space d) (s : ℝ) :
    x+x-y ∈ closedBall x s ↔ y ∈ closedBall x s := by
  rw [mem_closedBall, mem_closedBall, dist_eq_norm, dist_eq_norm,
    show x + x - y - x = x - y by abel, norm_sub_rev]

private lemma clockOdd (j : Fin d) (a b : ℝ) (v : Space d) :
    truncatedKernel j a b (-v) = -truncatedKernel j a b v := by
  unfold truncatedKernel
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with t
  simp [timeKernel, gradHeatComplex, gradHeatReal, heatReal, neg_div, neg_mul, mul_neg]

/-- The mean over a concentric test ball vanishes for a constant times a ball
indicator. Reflection is established first on the heat truncations, then the
actual L² limit is paired against the test indicator. -/
private lemma constantMeanZero (j : Fin d) (x : Space d) (r s : ℝ) (c : ℂ)
    (h₂ : MemLp ((closedBall x r).indicator (fun _ => c)) 2 volume) :
    (⨍ z in closedBall x s, riesz j (h₂.toLp _) z) = 0 := by
  let b := (closedBall x r).indicator (fun _ => c)
  let v : L2Space d := h₂.toLp b
  let S := closedBall x s
  have hM : MeasurableSet S := measurableSet_closedBall
  have hS : volume S ≠ ∞ := measure_closedBall_lt_top.ne
  let I : L2Space d := indicatorConstLp 2 hM.nullMeasurableSet hS (1 : ℂ)
  have hb : Integrable b := (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const measure_closedBall_lt_top.ne)
  have hbM : Measurable b := measurable_const.indicator measurableSet_closedBall
  have hz (n : ℕ) : inner ℂ I (clockTruncatedRiesz j n v) = 0 := by
    let K := truncatedKernel j (1/((n:ℝ)+1)) ((n:ℝ)+1)
    let F := convolution K b
    obtain ⟨hm,he⟩ := physical_clockTruncatedRiesz j n hb hbM h₂
    have hco : ⇑(clockTruncatedRiesz j n v) =ᵐ[volume] F := by
      unfold v
      rw [← he]
      exact hm.coeFn_toLp
    have ho (z : Space d) : F (x+x-z) = -F z := by
      dsimp only [F]
      rw [convolution_commute_source, convolution_commute_source,
        ← integral_sub_left_eq_self (fun y => K (x+x-z-y)*b y) volume (x+x),
        ← integral_neg]
      apply integral_congr_ae
      filter_upwards with y
      have hb' : b (x+x-y) = b y := by
        simp only [b, Set.indicator, reflectBall]
      rw [hb', show x+x-z-(x+x-y) = -(z-y) by abel]
      dsimp only [K]
      rw [clockOdd, neg_mul]
    have hi : (∫ z, S.indicator F z) = -(∫ z, S.indicator F z) := by
      conv_lhs => rw [← integral_sub_left_eq_self (S.indicator F) volume (x+x)]
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : z ∈ closedBall x s
      · have hR : x+x-z ∈ closedBall x s := (reflectBall x z s).mpr hz
        change (closedBall x s).indicator F (x+x-z) = -(closedBall x s).indicator F z
        rw [indicator_of_mem hR,indicator_of_mem hz,ho]
      · have hR : x+x-z ∉ closedBall x s := fun h=>hz ((reflectBall x z s).mp h)
        change (closedBall x s).indicator F (x+x-z) = -(closedBall x s).indicator F z
        rw [indicator_of_notMem hR,indicator_of_notMem hz,neg_zero]
    unfold I
    rw [L2.inner_indicatorConstLp_one, integral_congr_ae (ae_restrict_of_ae hco),
      ← integral_indicator hM]
    linear_combination (1/2:ℂ) * hi
  have ht : Tendsto (fun n => inner ℂ I (clockTruncatedRiesz j n v)) atTop
      (𝓝 (inner ℂ I (riesz j v))) :=
    tendsto_const_nhds.inner (clockTruncatedRiesz_tendsto j v)
  simp_rw [hz] at ht
  have h0 : inner ℂ I (riesz j v) = 0 := tendsto_nhds_unique ht tendsto_const_nhds
  change (⨍ z in S, riesz j v z) = 0
  rw [setAverage_eq, ← L2.inner_indicatorConstLp_one hM.nullMeasurableSet hS]
  change (volume.real S)⁻¹ • inner ℂ I (riesz j v) = 0
  rw [h0,smul_zero]

/-- A dimension-dependent integrable majorant for the far difference.
No uniform-in-dimension assertion is needed for identifying representatives. -/
def pvTailCost (d : ℕ) : ℝ :=
  kernelDecayConstant d * ∫ y : Space d, radialTail d ‖y‖

private lemma pvFarDiff (hd : 0 < d) (j : Fin d) (x z : Space d)
    {a r : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) (hr : 0 < r)
    (hz : z ∈ closedBall x (a*r)) {g : Space d → ℂ}
    (hg : Integrable g) (hm : Measurable g) (hb : ∀ y, ‖g y‖ ≤ 1)
    (hs : ∀ y, g y ≠ 0 → r < ‖y-x‖) :
    ‖convolution (classicalKernel j) g z - convolution (classicalKernel j) g x‖ ≤
      pvTailCost d * a := by
  have hzx : ‖z-x‖ ≤ a*r := by simpa only [mem_closedBall, dist_eq_norm] using hz
  have hzr : ‖z-x‖ ≤ r/2 := hzx.trans (by nlinarith)
  have hK (u : Space d) (hu : ‖u-x‖ ≤ r/2) :
      Integrable (fun y => classicalKernel j (u-y)*g y) := by
    apply (hg.norm.const_mul (rieszConstant d / (r/2)^d)).mono'
      (((classicalKernel_measurable j).comp (measurable_const.sub measurable_id)).mul hm).aestronglyMeasurable
    filter_upwards with y
    change ‖classicalKernel j (u-y)*g y‖≤_
    by_cases h : g y = 0
    · simp [h]
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply classicalKernel_far_norm _ _ (by positivity)
    have ht := norm_sub_norm_le (y-x) (u-x)
    rw [sub_sub_sub_cancel_right, norm_sub_rev y u] at ht
    linarith [hs y h]
  let A := kernelDecayConstant d*a/r^d
  let H := fun y : Space d => radialTail d ‖r⁻¹ • y‖
  have hH : Integrable H := (radialTail_integrable hd).comp_smul (inv_ne_zero hr.ne')
  have he : (∫ y, A * H (y-x)) = pvTailCost d*a := by
    rw [integral_const_mul, integral_sub_right_eq_self]
    unfold H
    rw [Measure.integral_comp_inv_smul_of_nonneg volume
      (fun y : Space d => radialTail d ‖y‖) hr.le, finrank_euclideanSpace_fin, smul_eq_mul]
    unfold A pvTailCost
    field_simp <;> ring
  rw [convolution_commute_source, convolution_commute_source, ← integral_sub (hK z hzr)
    (hK x (by rw [sub_self,norm_zero]; positivity)), ← he]
  apply norm_integral_le_of_norm_le ((hH.comp_sub_right x).const_mul A)
  filter_upwards with y
  by_cases h : g y = 0
  · have hA : 0 ≤ A := by
      have hC := rieszConstant_pos d
      unfold A kernelDecayConstant
      positivity
    rw [h,mul_zero,mul_zero,sub_zero,norm_zero]
    apply mul_nonneg hA
    unfold H radialTail
    by_cases hy : ‖r⁻¹ • (y-x)‖ ∈ Ioi (1:ℝ)
    · rw [Set.indicator_of_mem hy]
      exact Real.rpow_nonneg (norm_nonneg _) _
    · rw [Set.indicator_of_notMem hy]
  have hy := hs y h
  have hy0 : 0 < ‖y-x‖ := hr.trans hy
  have hdec := classicalKernel_difference_decay j (z-x) (y-x) (norm_pos_iff.mp hy0)
    (by linarith)
  rw [sub_sub_sub_cancel_right, neg_sub] at hdec
  rw [← sub_mul,norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (hb y)).trans
  apply hdec.trans
  have hc : 0 ≤ kernelDecayConstant d := by
    have hC := rieszConstant_pos d
    unfold kernelDecayConstant
    positivity
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzx hc)
    (pow_nonneg hy0.le (d+1))).trans
  have hnorm : ‖r⁻¹ • (y-x)‖ = ‖y-x‖ / r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),div_eq_inv_mul]
  have hmem : ‖y-x‖ / r ∈ Ioi (1:ℝ) := (one_lt_div hr).mpr hy
  unfold H radialTail A
  rw [hnorm, indicator_of_mem hmem, show -(d:ℝ)-1 = -((d+1:ℕ):ℝ) by push_cast; ring,
    Real.rpow_neg (by positivity), Real.rpow_natCast,div_pow]
  simp only [pow_succ]
  field_simp
  <;> try ring
  exact le_rfl

private lemma pvFarMean (hd : 0 < d) (j : Fin d) (x : Space d)
    {a r : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) (hr : 0 < r)
    {g : Space d → ℂ} (hg : Integrable g) (hm : Measurable g)
    (hb : ∀ y, ‖g y‖ ≤ 1) (hg₂ : MemLp g 2 volume)
    (hs : ∀ y, g y ≠ 0 → r < ‖y-x‖) :
    ‖(⨍ z in closedBall x (a*r), riesz j (hg₂.toLp g) z) -
       convolution (classicalKernel j) g x‖ ≤ pvTailCost d*a := by
  let S := closedBall x (a*r)
  let u := riesz j (hg₂.toLp g)
  let c := convolution (classicalKernel j) g x
  have hp := ballMassPos x (mul_pos ha hr)
  have hfin : volume S < ∞ := measure_closedBall_lt_top
  have hpos : volume S ≠ 0 := (measure_closedBall_pos volume x (mul_pos ha hr)).ne'
  have hbound : ∀ᵐ z ∂volume.restrict S, ‖u z - c‖ ≤ pvTailCost d*a := by
    filter_upwards [ae_restrict_of_ae (riesz_ae_classical_off_support j hg hm hg₂),
      ae_restrict_mem (show MeasurableSet S from measurableSet_closedBall)] with z hz hzS
    have hsep : ∀ y, g y ≠ 0 → r/2 ≤ ‖z-y‖ := by
      intro y hy
      have ht := norm_sub_norm_le (y-x) (z-x)
      rw [sub_sub_sub_cancel_right, norm_sub_rev y z] at ht
      have hxz : ‖z-x‖ ≤ a*r := by simpa only [S,mem_closedBall,dist_eq_norm] using hzS
      nlinarith [hs y hy]
    unfold u
    rw [hz ⟨r/2,by positivity,hsep⟩]
    exact pvFarDiff hd j x z ha ha' hr hzS hg hm hb hs
  have hi : IntegrableOn (⇑u) S volume :=
    integrableOn_Lp_of_measure_ne_top u (by norm_num) hfin.ne
  have hc : IntegrableOn (fun _ => c) S volume := integrableOn_const hfin.ne
  change ‖(⨍ z in S, u z) - c‖ ≤ _
  rw [← setAverage_const hpos hfin.ne c, ← setAverage_fun_sub hi hc, setAverage_eq,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
  exact (inv_mul_le_iff₀ hp).mpr ((norm_setIntegral_le_of_norm_le_const_ae
    (f := fun z => u z - c) hfin hbound).trans_eq (mul_comm _ _))

/-- The near part after subtraction of its value at the center is small in
quadratic mean, uniformly over all cutoffs at that center. -/
private lemma pvNearEnergy (x : Space d) (r : ℝ)
    {f : Space d → ℂ} (hf : Integrable f) (hbd : ∀ y, ‖f y‖ ≤ 1)
    {v : L2Space d} (hv : ⇑v =ᵐ[volume] (closedBall x r).indicator (fun y => f y-f x)) :
    ‖v‖^2 ≤ 2 * ∫ y in closedBall x r, ‖f y-f x‖ := by
  let B := closedBall x r
  have hi : IntegrableOn (fun y => ‖f y-f x‖) B volume :=
    (hf.integrableOn.sub (integrableOn_const measure_closedBall_lt_top.ne)).norm
  have hM : MeasurableSet B := measurableSet_closedBall
  rw [l2_norm_sq_integral, ← integral_indicator hM, ← integral_const_mul]
  apply integral_mono_ae (l2_norm_sq_integrable v)
    (((integrable_indicator_iff hM).mpr hi).const_mul 2)
  filter_upwards [hv] with y hy
  rw [hy]
  by_cases h : y ∈ closedBall x r
  · simp only [B,indicator_of_mem h]
    have hle : ‖f y - f x‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hbd y,hbd x])
    rw [sq]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  · simp [B,h]

/-- Comparison at every radius. The only exceptional set at this step
concerns the integral over the *test* ball and is eliminated by averaging. -/
theorem sharpPV_difference (hd : 0 < d) (j : Fin d) (x : Space d)
    {a r : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) (hr : 0 < r)
    {f : Space d → ℂ} (hf : Integrable f) (hm : Measurable f)
    (hb : ∀ y, ‖f y‖ ≤ 1) (hf₂ : MemLp f 2 volume) :
    ‖(⨍ z in closedBall x (a*r), riesz j (hf₂.toLp f) z) - sharpPV j f x r‖ ≤
    Real.sqrt ((2 / a^d) * (⨍ y in closedBall x r, ‖f y-f x‖)) + pvTailCost d*a := by
  let B := closedBall x r
  let S := closedBall x (a*r)
  have hM : MeasurableSet B := measurableSet_closedBall
  let g := Bᶜ.indicator f
  let b := B.indicator (fun _ => f x)
  have hg₂ : MemLp g 2 volume := hf₂.indicator hM.compl.nullMeasurableSet
  have hb₂ : MemLp b 2 volume := memLp_indicator_const 2 hM.nullMeasurableSet _
    (Or.inr measure_closedBall_lt_top.ne)
  let G := hg₂.toLp g
  let W := hb₂.toLp b
  let F := hf₂.toLp f
  let V := F - G - W
  have hg : ∀ y, ‖g y‖ ≤ 1 := by
    intro y
    by_cases h : y ∈ B <;> simp [g,h,hb y]
  have hs : ∀ y, g y ≠ 0 → r < ‖y-x‖ := by
    intro y hy
    by_contra! h
    have hh : y ∈ B := by simpa only [B,mem_closedBall,dist_eq_norm] using h
    exact hy (by simp [g,hh])
  have he : convolution (classicalKernel j) g x = sharpPV j f x r := by
    rw [convolution_commute_source,sharpPV]
    apply integral_congr_ae
    filter_upwards with y
    by_cases h : r < ‖x-y‖ <;>
      simp [g, B, mem_closedBall, dist_eq_norm, norm_sub_rev y x, not_le, h]
  have hfar := pvFarMean hd j x ha ha' hr (g := g) (hf.indicator hM.compl)
    (hm.indicator hM.compl) hg hg₂ hs
  rw [he] at hfar
  have hV : ⇑V =ᵐ[volume] B.indicator (fun y => f y-f x) := by
    filter_upwards [Lp.coeFn_sub (F-G) W, Lp.coeFn_sub F G, hf₂.coeFn_toLp,
      hg₂.coeFn_toLp,hb₂.coeFn_toLp] with y h1 h2 h3 h4 h5
    change (F-G-W) y = _
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply]
    change F y = f y at h3
    change G y = g y at h4
    change W y = b y at h5
    rw [h3,h4,h5]
    by_cases h : y ∈ B <;> simp [g,b,h]
  have hnear : ‖⨍ z in S, riesz j V z‖ ≤
      Real.sqrt ((2 / a^d) * (⨍ y in B, ‖f y-f x‖)) := by
    have h₁ := meanBoundSq x (mul_pos ha hr) (riesz j V)
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) (riesz_norm_le j V) 2
    have h₃ := pvNearEnergy x r hf hb hV
    have h := (h₁.trans h₂).trans h₃
    rw [ballMassMul x ha hr] at h
    have hpos := ballMassPos x hr
    have hpow : 0 < a^d := pow_pos ha _
    apply Real.le_sqrt_of_sq_le
    rw [setAverage_eq volume (fun y => ‖f y-f x‖) B, smul_eq_mul]
    dsimp only [B,S]
    field_simp
    <;> nlinarith [h]
  have hlin : riesz j F = (riesz j V + riesz j W) + riesz j G := by
    unfold riesz
    rw [← map_add, ← map_add]
    congr 1
    unfold V
    abel
  have hw : (⨍ z in S, riesz j W z) = 0 := constantMeanZero j x r (a*r) (f x) hb₂
  change ‖(⨍ z in S, riesz j F z) - _‖ ≤ _
  rw [hlin, ballMean_add, ballMean_add, hw, add_zero, add_sub_assoc]
  exact (norm_add_le _ _).trans (add_le_add hnear hfar)

/-- Physical principal values at almost every point, including points of the
support. The differentiation sets are selected before the radius varies. -/
theorem sharpPV_ae (hd : 0 < d) (j : Fin d) {f : Space d → ℂ}
    (hf : Integrable f) (hm : Measurable f) (hb : ∀ y, ‖f y‖ ≤ 1)
    (hf₂ : MemLp f 2 volume) :
    ∀ᵐ x ∂volume, Tendsto (sharpPV j f x) (𝓝[>] 0) (𝓝 (riesz j (hf₂.toLp f) x)) := by
  let u := riesz j (hf₂.toLp f)
  have hu : LocallyIntegrable (⇑u) volume := (Lp.memLp u).locallyIntegrable (by norm_num)
  have hε : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume
    hf.locallyIntegrable 0, IsUnifLocDoublingMeasure.ae_tendsto_average volume hu 0]
    with x hx hux
  have hsmall : Tendsto (fun r => ⨍ y in closedBall x r, ‖f y-f x‖) (𝓝[>] 0) (𝓝 0) :=
    hx (fun _ => x) id tendsto_id (by simp)
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have hac : Tendsto (fun a : ℝ => pvTailCost d * a) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq,mul_zero] using
      (tendsto_const_nhds (x := pvTailCost d)).mul
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
  obtain ⟨a, ha, ha', hcost⟩ := (hε.and
    (((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
      (hac.eventually (gt_mem_nhds (show 0 < η/3 by positivity))))).exists
  change a < 1/2 at ha'
  change pvTailCost d*a < η/3 at hcost
  have har : Tendsto (fun r : ℝ => a*r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hε.mono (fun r hr => mul_pos ha hr)⟩
    simpa only [id_eq,mul_zero] using (tendsto_const_nhds (x := a)).mul
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
  have huv : Tendsto (fun r => ⨍ z in closedBall x (a*r), u z) (𝓝[>] 0) (𝓝 (u x)) :=
    hux (fun _ => x) _ har (by simp)
  have hnear : Tendsto (fun r => Real.sqrt ((2/a^d) *
      (⨍ y in closedBall x r, ‖f y-f x‖))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto _).comp ((tendsto_const_nhds (x := 2/a^d)).mul hsmall)
  filter_upwards [hε, hnear.eventually (gt_mem_nhds (show 0 < η/3 by positivity)),
    Metric.tendsto_nhds.mp huv (η/3) (by positivity)] with r hr hn ht
  have h := sharpPV_difference hd j x ha (le_of_lt ha') hr hf hm hb hf₂
  have he : dist (sharpPV j f x r) (⨍ z in closedBall x (a*r), u z) ≤
      Real.sqrt ((2/a^d)*(⨍ y in closedBall x r, ‖f y-f x‖)) + pvTailCost d*a := by
    rw [dist_comm,dist_eq_norm]
    exact h
  change Real.sqrt ((2/a^d)*(⨍ y in closedBall x r, ‖f y-f x‖)) < η/3 at hn
  change dist (sharpPV j f x r) (u x) < η
  exact (dist_triangle _ (⨍ z in closedBall x (a*r), u z) _).trans_lt
    ((add_lt_add_of_le_of_lt he ht).trans_le (by linarith))

end R248.Actual

namespace PTZ.R248
open _root_.R248.Actual
variable {d : ℕ}

/-- The exact subtraction which relates the local Fourier representative
to the representative selected by the frozen truncation. -/
def originConstant (j : Fin d) (R : ℝ) (f : Space d → ℂ) : ℂ :=
  ∫ y in ringRegion 1 R, classicalKernel j (-y) * f y

private theorem truncation_split (hd : 1 ≤ d) (j : Fin d) {R : ℝ} (hR : 1 ≤ R)
    {f : Space d → ℂ} (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ 1)
    (x : Space d) (hx : 2*‖x‖ ≤ R) {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) :
    truncation f x r j = sharpPV j (cutoff R f) x r + tailCorrection j R f x -
      originConstant j R f := by
  let P := fun y : Space d =>
    (if r < ‖x-y‖ then classicalKernel j (x-y) else 0) * cutoff R f y
  let Q := fun y : Space d =>
    (classicalKernel j (x-y) - classicalKernel j (-y))*f y
  let H := fun y : Space d => classicalKernel j (-y)*f y
  have hP : Integrable P := by
    have hi := memLp_one_iff_integrable.mp (cutoff_memLp R hf hb 1)
    have hK : Measurable (fun y : Space d =>
        if r < ‖x-y‖ then classicalKernel j (x-y) else 0) :=
      Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_id).norm)
        ((classicalKernel_measurable j).comp (measurable_const.sub measurable_id)) measurable_const
    apply (hi.norm.const_mul (rieszConstant d/r^d)).mono'
      (hK.mul (cutoff_measurable R hf)).aestronglyMeasurable
    filter_upwards with y
    change ‖(if r < ‖x-y‖ then classicalKernel j (x-y) else 0)*cutoff R f y‖≤_
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    split_ifs with h
    · exact classicalKernel_far_norm _ _ hr h.le
    · rw [norm_zero]
      exact div_nonneg (rieszConstant_pos d).le (pow_nonneg hr.le _)
  have hQ : Integrable ((outerRegion R).indicator Q) :=
    (tail_integrable hd j hR hf hb x hx).integrable_indicator (outerRegion_measurable R)
  have hH : Integrable ((ringRegion 1 R).indicator H) :=
    (ring_integrable_kernel_origin j (R := 1) (T := R) zero_lt_one hf hb).integrable_indicator
      (ringRegion_measurable 1 R)
  change (∫ y : Space d, ((if r < ‖x-y‖ then kernel j (x-y) else 0) -
    (if 1 < ‖y‖ then kernel j (-y) else 0)) • f y) =
    (∫ y, P y) + (∫ y in outerRegion R, Q y) - (∫ y in ringRegion 1 R, H y)
  rw [← integral_indicator (outerRegion_measurable R),
    ← integral_indicator (ringRegion_measurable 1 R), ← integral_add' hP hQ,
    ← integral_sub (hP.add hQ) hH]
  apply integral_congr_ae
  filter_upwards with y
  rw [Pi.add_apply,Complex.real_smul,Complex.ofReal_sub]
  by_cases hy : ‖y‖ ≤ R
  · have hy₁ : y ∈ cutoffRegion R := hy
    have hy₂ : y ∉ outerRegion R := not_lt.mpr hy
    by_cases hh : 1 < ‖y‖
    · have hy₃ : y ∈ ringRegion 1 R := ⟨hh,hy⟩
      by_cases h : r < ‖x-y‖ <;>
        simp [P,cutoff,H,hy₁,hy₂,hy₃,h,hh,kernel_cast,sub_mul]
    · have hy₃ : y ∉ ringRegion 1 R := fun h => hh h.1
      by_cases h : r < ‖x-y‖ <;>
        simp [P,cutoff,hy₁,hy₂,hy₃,h,hh,kernel_cast]
  · have hy₁ : y ∉ cutoffRegion R := hy
    have hy₂ : y ∈ outerRegion R := lt_of_not_ge hy
    have hy₃ : y ∉ ringRegion 1 R := fun h => hy h.2
    have hh : 1 < ‖y‖ := hR.trans_lt (lt_of_not_ge hy)
    have h : r < ‖x-y‖ := by
      have ht := norm_sub_norm_le y x
      rw [norm_sub_rev] at ht
      linarith
    simp [P,cutoff,Q,hy₁,hy₂,hy₃,h,hh,kernel_cast]

/-- Local identification holds for every admissible cutoff. The exceptional
set depends on the chosen cutoff, but is independent of the truncation radius. -/
theorem truncation_local_ae (hd : 1 ≤ d) (j : Fin d) {R : ℝ} (hR : 1 ≤ R)
    {f : Space d → ℂ} (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ 1) :
    ∀ᵐ x ∂volume, 2*‖x‖ ≤ R →
      Tendsto (fun r => truncation f x r j) (𝓝[>] 0)
        (𝓝 (localExtended j R hf hb x - originConstant j R f)) := by
  have hbc (y : Space d) : ‖cutoff R f y‖ ≤ 1 := by
    by_cases h : y ∈ cutoffRegion R <;> simp [cutoff,h,hb y]
  have hp := sharpPV_ae hd j
    (memLp_one_iff_integrable.mp (cutoff_memLp R hf hb 1))
    (cutoff_measurable R hf) hbc (cutoff_memLp R hf hb 2)
  filter_upwards [hp] with x hx
  intro h
  refine ((hx.add (tendsto_const_nhds (x := tailCorrection j R f x))).sub
    (tendsto_const_nhds (x := originConstant j R f))).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with r hr hr'
  exact (truncation_split hd j hR hf hb x h hr hr').symm

/-- Agreement with the exact representatives used by the existing endpoint
norms for the closed bases. -/
theorem isRiesz_fullLocalRep (hd : 1 ≤ d) (b : GeometricBasis) (c : Space d)
    (r : {r : ℝ // 0 < r}) (f : BoundedData d)
    (R : admissibleCutoffs (geometricRegion b c r.val)) (j : Fin d)
    {g : Space d → Target ℂ d} (hg : IsRiesz f.val g) :
    (fun x => g x j) =ᵐ[volume.restrict (geometricRegion b c r.val)]
      fun x => fullLocalRep hd b c r f R j x - originConstant j R.val f.val := by
  filter_upwards [ae_restrict_of_ae hg.2,
    ae_restrict_of_ae (truncation_local_ae hd j R.property.1 f.property.1 f.property.2),
    ae_restrict_mem (geometricRegion_closed b c r.val).measurableSet,
    fullLocalRep_ae hd b c r f R j] with x ht he hx hrep
  have htj : Tendsto (fun ρ => truncation f.val x ρ j) (𝓝[>] 0) (𝓝 (g x j)) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.tendsto _).comp ht
  rw [hrep]
  exact tendsto_nhds_unique htj (he (R.property.2 x hx))

/-- This definition selects a representative by limits along all positive
real radii. Its values on the exceptional set do not affect any integral. -/
def complexPV (f : Space d → ℂ) (x : Space d) : Target ℂ d :=
  WithLp.toLp 2 fun j => limUnder (𝓝[>] (0:ℝ)) (fun r => truncation f x r j)

private lemma vectorLimit {𝕜 : Type} [RCLike 𝕜] {F : ℝ → Target 𝕜 d} {y : Target 𝕜 d}
    (h : ∀ j : Fin d, Tendsto (fun r => F r j) (𝓝[>] 0) (𝓝 (y j))) :
    Tendsto F (𝓝[>] 0) (𝓝 y) := by
  have h' : Tendsto (fun r => WithLp.ofLp (F r)) (𝓝[>] 0) (𝓝 (WithLp.ofLp y)) :=
    tendsto_pi_nhds.mpr h
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin d => 𝕜)).tendsto _).comp h'

theorem complexPV_isRiesz (hd : 1 ≤ d) {f : Space d → ℂ}
    (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ 1) : IsRiesz f (complexPV f) := by
  constructor
  · intro x
    let s := ‖x‖+1
    let S := closedBall (0 : Space d) s
    let R := 2*s
    have hR : 1 ≤ R := by dsimp [R,s]; linarith [norm_nonneg x]
    have hSR : ∀ z ∈ S, 2*‖z‖ ≤ R := by
      intro z hz
      have hz' : ‖z‖ ≤ s := by simpa only [S,mem_closedBall,dist_zero_right] using hz
      exact mul_le_mul_of_nonneg_left hz' (by norm_num)
    have hM : MeasurableSet S := measurableSet_closedBall
    have hfin : volume S < ∞ := measure_closedBall_lt_top
    have hnhds : S ∈ 𝓝 x := by
      apply mem_of_superset (Metric.isOpen_ball.mem_nhds (show x ∈ ball (0:Space d) s by
        simp [mem_ball,s])) ball_subset_closedBall
    refine ⟨S,hnhds,?_⟩
    change Integrable (complexPV f) (volume.restrict S)
    apply Integrable.of_eval_piLp
    intro j
    letI : IsFiniteMeasure (volume.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    have hL := (localExtended_memLp hd j hR hM hfin hSR hf hb).integrable (by norm_num)
    apply (hL.sub (integrable_const (originConstant j R f))).congr
    filter_upwards [ae_restrict_of_ae (truncation_local_ae hd j hR hf hb),ae_restrict_mem hM]
      with z hz hzS
    exact (hz (hSR z hzS)).limUnder_eq.symm
  · have hall : ∀ᵐ x ∂volume, ∀ n : ℕ, ∀ j : Fin d, 2*‖x‖ ≤ (n:ℝ)+1 →
        Tendsto (fun r => truncation f x r j) (𝓝[>] 0)
          (𝓝 (localExtended j ((n:ℝ)+1) hf hb x - originConstant j ((n:ℝ)+1) f)) := by
      simp only [ae_all_iff]
      intro n j
      exact truncation_local_ae hd j (by simp) hf hb
    filter_upwards [hall] with x hx
    obtain ⟨n,hn⟩ := exists_nat_gt (2*‖x‖)
    apply vectorLimit
    intro j
    exact tendsto_nhds_limUnder ⟨_,hx n j (by linarith)⟩

variable {𝕜 : Type} [RCLike 𝕜]

private lemma embedRe (z : 𝕜) : RCLike.re (RCLike.map 𝕜 ℂ z) = RCLike.re z := by
  change ((RCLike.re z : ℂ) + (RCLike.im z : ℂ) * Complex.I).re = _
  simp

private lemma embedIm (z : 𝕜) : RCLike.im (RCLike.map 𝕜 ℂ z) = RCLike.im z := by
  change ((RCLike.re z : ℂ) + (RCLike.im z : ℂ) * Complex.I).im = _
  simp

theorem embedNorm (z : 𝕜) : ‖RCLike.map 𝕜 ℂ z‖ = ‖z‖ := by
  have he : ‖RCLike.map 𝕜 ℂ z‖^2 = ‖z‖^2 := by
    rw [RCLike.norm_sq_eq_def,RCLike.norm_sq_eq_def,embedRe,embedIm]
  nlinarith [norm_nonneg (RCLike.map 𝕜 ℂ z),norm_nonneg z]

theorem embedLeftInverse (z : 𝕜) : RCLike.map ℂ 𝕜 (RCLike.map 𝕜 ℂ z) = z := by
  rw [RCLike.map_apply,embedRe,embedIm,RCLike.re_add_im]

/-- A measurable bounded version of the embedded scalar input. -/
theorem unitInput_boundedData {f : Space d → 𝕜} (hf : UnitInput f) :
    ∃ b : BoundedData d, b.val =ᵐ[volume] fun y => RCLike.map 𝕜 ℂ (f y) := by
  let F := fun y => RCLike.map 𝕜 ℂ (hf.1.mk f y)
  have hm : Measurable F :=
    (RCLike.map 𝕜 ℂ).continuous.measurable.comp hf.1.stronglyMeasurable_mk.measurable
  let S := {y | ‖F y‖ ≤ 1}
  have hS : MeasurableSet S := measurableSet_le hm.norm measurable_const
  have hb : ∀ y, ‖S.indicator F y‖ ≤ 1 := by
    intro y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
      exact hy
    · simp [hy]
  refine ⟨⟨_,hm.indicator hS,hb⟩,?_⟩
  filter_upwards [hf.1.ae_eq_mk,hf.2] with y hy hy'
  have h : y ∈ S := by
    change ‖RCLike.map 𝕜 ℂ (hf.1.mk f y)‖ ≤ 1
    rw [embedNorm,←hy]
    exact hy'
  change S.indicator F y = _
  rw [indicator_of_mem h,hy]
  <;> rfl

/-- Real-linear maps pass through the exact physical normalisation. -/
theorem truncation_map (hd : 1 ≤ d) {𝕜' : Type} [RCLike 𝕜']
    (L : 𝕜 →L[ℝ] 𝕜') {f : Space d → 𝕜} (hf : UnitInput f)
    {g : Space d → 𝕜'} (hg : g =ᵐ[volume] fun y => L (f y))
    (x : Space d) (j : Fin d) {r : ℝ} (hr : 0 < r) :
    truncation g x r j = L (truncation f x r j) := by
  let K := fun y : Space d => (if r < ‖x-y‖ then kernel j (x-y) else 0) -
    (if 1 < ‖y‖ then kernel j (-y) else 0)
  change (∫ y, K y • g y) = L (∫ y, K y • f y)
  have hi : Integrable (fun y => K y • f y) := truncation_integrable hd hf x j hr
  rw [← L.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [hg] with y hy
  rw [hy,map_smul]

/-- Existence for the whole frozen scalar unit ball. This uses the real-linear
retraction onto the scalar field, including when the field is real. -/
theorem unitInput_isRiesz (hd : 1 ≤ d) {f : Space d → 𝕜} (hf : UnitInput f) :
    ∃ g, IsRiesz f g := by
  obtain ⟨b,hb⟩ := unitInput_boundedData hf
  let L := RCLike.map ℂ 𝕜
  let g := complexPV b.val
  have hg : IsRiesz b.val g := complexPV_isRiesz hd b.property.1 b.property.2
  have hb' : UnitInput b.val :=
    ⟨b.property.1.aestronglyMeasurable,Eventually.of_forall b.property.2⟩
  have he : f =ᵐ[volume] fun y => L (b.val y) := by
    filter_upwards [hb] with y hy
    rw [hy]
    exact (embedLeftInverse (f y)).symm
  refine ⟨fun x => WithLp.toLp 2 fun j => L (g x j),?_,?_⟩
  · intro x
    obtain ⟨S,hS,hi⟩ := hg.1 x
    refine ⟨S,hS,?_⟩
    change Integrable g (volume.restrict S) at hi
    apply Integrable.of_eval_piLp
    intro j
    exact L.integrable_comp (hi.eval_piLp j)
  · filter_upwards [hg.2] with x hx
    apply vectorLimit
    intro j
    have hc : Tendsto (fun r => truncation b.val x r j) (𝓝[>] 0) (𝓝 (g x j)) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.tendsto _).comp hx
    refine ((L.continuous.tendsto _).comp hc).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (truncation_map hd L hb' he x j hr).symm

end PTZ.R248

namespace PTZ.R248
open _root_.R248.Actual
variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜]

def oldBasis : BasisKind → GeometricBasis
  | .balls => .ball
  | .cubes => .cube

def exponent : OscExponent → ℕ
  | .one => 1
  | .two => 2

/-- The boundaries may be removed from the restricted measure, for either basis. -/
lemma region_ae (hd : 1 ≤ d) (b : BasisKind) (z : Space d) (r : ℝ) :
    region b z r =ᵐ[volume] geometricRegion (oldBasis b) z r := by
  cases b with
  | balls =>
    letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    exact ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume z r).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
  | cubes =>
    let U := univ.pi (fun i : Fin d => Ioo (z i-r) (z i+r))
    let V := univ.pi (fun i : Fin d => Icc (z i-r) (z i+r))
    have hUV : U =ᵐ[volume] V := by
      rw [volume_pi]
      exact Measure.pi_Ioo_ae_eq_pi_Icc
    have hu : region .cubes z r = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' U := by
      ext x
      simp only [region,mem_setOf_eq,U,Set.mem_preimage,Set.mem_pi,mem_univ,
        forall_true_left,mem_Ioo,abs_lt]
      apply forall_congr'
      intro i
      change (-r < x i-z i ∧ x i-z i < r) ↔ (z i-r < x i ∧ x i < z i+r)
      constructor <;> intro h <;> constructor <;> linarith
    have hv : geometricRegion .cube z r = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' V := by
      ext x
      simp only [geometricRegion,mem_setOf_eq,V,Set.mem_preimage,Set.mem_pi,mem_univ,
        forall_true_left,mem_Icc,abs_le]
      apply forall_congr'
      intro i
      change (-r ≤ x i-z i ∧ x i-z i ≤ r) ↔ (z i-r ≤ x i ∧ x i ≤ z i+r)
      constructor <;> intro h <;> constructor <;> linarith
    change region .cubes z r =ᵐ[volume] geometricRegion .cube z r
    rw [hu,hv]
    have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin d→ℝ)) (volume : Measure (Space d)) (volume : Measure (Fin d→ℝ)) := PiLp.volume_preserving_ofLp (Fin d)
    exact hmp.quasiMeasurePreserving.ae hUV

private def prob (S : Set (Space d)) := (volume S)⁻¹ • volume.restrict S

/-- The eLpNorm and the two integral normalizations agree without any
dimension, radius or field dependent loss. -/
private lemma osc_formula {E : Type} [NormedAddCommGroup E] {ι : Type*} [Fintype ι]
    (p : OscExponent) (S : Set (Space d)) (hS : 0 < volume S) (hfin : volume S < ∞)
    (u : ι → L2Space d) (F : Space d → E)
    (hm : AEStronglyMeasurable F (volume.restrict S))
    (he : ∀ᵐ x ∂volume.restrict S, ‖F x‖^2 = oscillationSq S u x) :
    eLpNorm F (exponent p) (prob S) = ENNReal.ofReal (localOscillation p S u) := by
  let q := fun x => Real.sqrt (oscillationSq S u x)
  have hq : Integrable q (volume.restrict S) := oscillationRoot_integrable S hfin u
  have hsq (x : Space d) : q x ^ 2 = oscillationSq S u x :=
    Real.sq_sqrt (oscillationSq_nonneg _ _ _)
  have hq₂ : MemLp q 2 (volume.restrict S) := by
    apply (memLp_two_iff_integrable_sq hq.1).mpr
    simp_rw [hsq]
    exact oscillationSq_integrable _ hfin _
  have hnorm (x : Space d) : ‖q x‖ = q x := Real.norm_of_nonneg (Real.sqrt_nonneg _)
  have hne : (volume S)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hS.ne'
  have hfg : ∀ᵐ x ∂prob S, ‖F x‖ = ‖q x‖ := by
    apply Measure.ae_smul_measure
    filter_upwards [he] with x hx
    rw [hnorm]
    dsimp [q]
    rw [← hx,Real.sqrt_sq (norm_nonneg _)]
  change eLpNorm F (exponent p) ((volume S)⁻¹ • volume.restrict S) = _
  rw [eLpNorm_congr_norm_ae (hm.smul_measure _) (hq.1.smul_measure _) hfg]
  change eLpNorm q (exponent p) (prob S) = _
  cases p with
  | one =>
    have h1 : MemLp q 1 (prob S) := (memLp_one_iff_integrable.mpr hq).smul_measure hne
    rw [exponent,Nat.cast_one,h1.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one,Real.rpow_one,inv_one,hnorm,prob,integral_smul_measure,
      ENNReal.toReal_inv,smul_eq_mul,localOscillation,regionVolume]
    <;> rfl
  | two =>
    have h2 : MemLp q 2 (prob S) := hq₂.smul_measure hne
    rw [exponent,Nat.cast_ofNat,h2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,hnorm,hsq,prob,integral_smul_measure,
      ENNReal.toReal_inv,smul_eq_mul,localOscillation,regionVolume,Real.sqrt_eq_rpow,one_div]

private lemma centered_ae {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S : Set (Space d)} (hS : 0 < volume S) (hfin : volume S < ∞)
    (u : L2Space d) (F : Space d → E) (hi : IntegrableOn F S volume)
    (L : E →L[ℝ] ℂ) (c : ℂ)
    (he : (fun x => L (F x)) =ᵐ[volume.restrict S] fun x => u x-c) :
    ∀ᵐ x ∂volume.restrict S,
      L (F x - average (volume.restrict S) F) = centeredCoord S u x := by
  have hu := integrableOn_Lp_of_measure_ne_top u (by norm_num) hfin.ne
  have hc : IntegrableOn (fun _ => c) S volume := integrableOn_const hfin.ne
  have hmean : L (average (volume.restrict S) F) = localMean S u-c := by
    calc
      _ = ⨍ x in S, L (F x) := by
        rw [average_eq,average_eq,map_smul,L.integral_comp_comm hi]
      _ = ⨍ x in S, u x-c := average_congr he
      _ = _ := by
        rw [setAverage_fun_sub hu hc,setAverage_const hS.ne' hfin.ne,setAverage_eq]
        <;> rfl
  filter_upwards [he] with x hx
  rw [map_sub,hmean,hx,sub_sub_sub_cancel_right]
  <;> rfl

/-- Applying any real-linear output map can be done before truncation. -/
private lemma mapped_isRiesz (hd : 1 ≤ d) {𝕜' : Type} [RCLike 𝕜']
    {f : Space d → 𝕜} {g : Space d → Target 𝕜 d}
    (hf : UnitInput f) (hg : IsRiesz f g)
    (L : 𝕜 →L[ℝ] 𝕜') {f' : Space d → 𝕜'} (he : f' =ᵐ[volume] fun y => L (f y)) :
    IsRiesz f' (fun x => WithLp.toLp 2 (fun j => L (g x j))) := by
  constructor
  · intro x
    obtain ⟨S,hS,hi⟩ := hg.1 x
    refine ⟨S,hS,?_⟩
    change Integrable g (volume.restrict S) at hi
    apply Integrable.of_eval_piLp
    intro j
    exact L.integrable_comp (hi.eval_piLp j)
  · filter_upwards [hg.2] with x hx
    have h : Tendsto (fun r => fun j => truncation f' x r j) (𝓝[>] 0)
        (𝓝 (fun j => L (g x j))) := by
      apply tendsto_pi_nhds.mpr
      intro j
      have hc : Tendsto (fun r => truncation f x r j) (𝓝[>] 0) (𝓝 (g x j)) :=
        ((EuclideanSpace.proj (𝕜 := 𝕜) j).continuous.tendsto _).comp hx
      refine ((L.continuous.tendsto _).comp hc).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (truncation_map hd L hf he x j hr).symm
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin d => 𝕜')).tendsto _).comp h

private lemma full_upper (hd : 1 ≤ d) (b : BasisKind) (p : OscExponent) :
    representativeSup b (exponent p) (fun v : Target 𝕜 d => v) ≤ fullRieszVectorNorm hd (oldBasis b) p := by
  unfold representativeSup
  refine iSup_le fun f => iSup_le fun hf => iSup_le fun g => iSup_le fun hg => ?_
  obtain ⟨a,ha⟩ := unitInput_boundedData hf
  let L := RCLike.map 𝕜 ℂ
  have hG := mapped_isRiesz hd hf hg L ha
  unfold bmo
  refine iSup_le fun z => iSup_le fun r => iSup_le fun hr => ?_
  let ρ : {r : ℝ // 0 < r} := ⟨r,hr⟩
  let B := oldBasis b
  let S := geometricRegion B z r
  obtain ⟨R⟩ := admissibleCutoffs_nonempty B z ρ
  let u := fullLocalRep hd B z ρ a R
  have hp := region_volume_pos_finite B z r hr
  have hm : volume.restrict (region b z r) = volume.restrict S :=
    Measure.restrict_congr_set (region_ae hd b z r)
  have hi : Integrable g (volume.restrict S) := by
    rw [← hm]
    exact integrable_region b z hr hg.1
  let G := fun x => g x - average (volume.restrict S) g
  have he (j : Fin d) : ∀ᵐ x ∂volume.restrict S, L (G x j) = centeredCoord S (u j) x := by
    let P : Target 𝕜 d →L[ℝ] ℂ := L.comp ((EuclideanSpace.proj (𝕜 := 𝕜) j).restrictScalars ℝ)
    exact centered_ae hp.1 hp.2 (u j) g hi P (originConstant j R.val a.val)
      (isRiesz_fullLocalRep hd B z ρ a R j hG)
  have hs : ∀ᵐ x ∂volume.restrict S, ‖G x‖^2 = oscillationSq S u x := by
    filter_upwards [ae_all_iff.mpr he] with x hx
    rw [PiLp.norm_sq_eq_of_L2, oscillationSq]
    exact Finset.sum_congr rfl fun j _ => by rw [← hx j, embedNorm]
  change eLpNorm (fun x => g x - average (volume.restrict (region b z r)) g)
    (exponent p) (((volume.restrict (region b z r)) univ)⁻¹ • volume.restrict (region b z r)) ≤ _
  rw [hm,Measure.restrict_apply_univ]
  change eLpNorm G (exponent p) (prob S) ≤ _
  rw [osc_formula p S hp.1 hp.2 u G (hi.1.sub aestronglyMeasurable_const) hs]
  unfold fullRieszVectorNorm
  exact le_iSup_of_le a (le_iSup_of_le z (le_iSup_of_le ρ (le_iSup_of_le R le_rfl)))

/-- The absolute constant in the lower estimate loses at most a factor of two.
Real and imaginary parts are tested separately as real-valued inputs in 𝕜. -/
private lemma coordinate_lower (𝕜 : Type) [RCLike 𝕜] (hd : 1 ≤ d)
    (b : BasisKind) (p : OscExponent) (j : Fin d) :
    fullRieszNorm hd (oldBasis b) p j ≤
      representativeSup b (exponent p) (fun v : Target 𝕜 d => v j) +
      representativeSup b (exponent p) (fun v : Target 𝕜 d => v j) := by
  unfold fullRieszNorm
  refine iSup_le fun a => iSup_le fun z => iSup_le fun r => iSup_le fun R => ?_
  let B := oldBasis b
  let S := geometricRegion B z r.val
  let u := fullLocalRep hd B z r a R j
  let g := complexPV a.val
  let F := fun x => g x j
  let G := fun x => F x - average (volume.restrict S) F
  let N := representativeSup b (exponent p) (fun v : Target 𝕜 d => v j)
  have hp := region_volume_pos_finite B z r.val r.property
  have hm : volume.restrict (region b z r.val) = volume.restrict S :=
    Measure.restrict_congr_set (region_ae hd b z r.val)
  have hg : IsRiesz a.val g := complexPV_isRiesz hd a.property.1 a.property.2
  have hf : UnitInput a.val := ⟨a.property.1.aestronglyMeasurable,
    Eventually.of_forall a.property.2⟩
  have hi : Integrable g (volume.restrict S) := by
    rw [← hm]
    exact integrable_region b z r.property hg.1
  have hiF : Integrable F (volume.restrict S) := hi.eval_piLp j
  have hmG : AEStronglyMeasurable G (volume.restrict S) :=
    hiF.1.sub aestronglyMeasurable_const
  have hcenter : ∀ᵐ x ∂volume.restrict S, G x = centeredCoord S u x :=
    centered_ae hp.1 hp.2 u F hiF (ContinuousLinearMap.id ℝ ℂ)
      (originConstant j R.val a.val) (isRiesz_fullLocalRep hd B z r a R j hg)
  have he : ∀ᵐ x ∂volume.restrict S, ‖G x‖^2 =
      oscillationSq S (fun _ : Fin 1 => u) x := by
    filter_upwards [hcenter] with x hx
    simp [hx,oscillationSq]
  have hbound (L : ℂ →L[ℝ] 𝕜) (hL : ∀ w, ‖L w‖ ≤ ‖w‖) :
      eLpNorm (fun x => ‖L (G x)‖) (exponent p) (prob S) ≤ N := by
    let f' := fun y => L (a.val y)
    let g' := fun x => WithLp.toLp 2 (fun k => L (g x k))
    have hf' : UnitInput f' :=
      ⟨L.continuous.comp_aestronglyMeasurable hf.1,
        hf.2.mono fun y hy => (hL _).trans hy⟩
    have hg' : IsRiesz f' g' := mapped_isRiesz hd hf hg L EventuallyEq.rfl
    have hmL : AEStronglyMeasurable (fun x => L (G x)) (prob S) :=
      (L.continuous.comp_aestronglyMeasurable hmG).smul_measure _
    have havg : average (volume.restrict S) (fun y => L (F y)) =
        L (average (volume.restrict S) F) := by
      rw [average_eq,average_eq,map_smul,L.integral_comp_comm hiF]
    rw [eLpNorm_norm _ hmL]
    unfold N representativeSup
    refine le_iSup_of_le f' (le_iSup_of_le hf' (le_iSup_of_le g' (le_iSup_of_le hg' ?_)))
    unfold bmo
    refine le_iSup_of_le z (le_iSup_of_le r.val (le_iSup_of_le r.property ?_))
    change _ ≤ eLpNorm (fun x => L (F x) - average (volume.restrict (region b z r.val))
      (fun y => L (F y))) (exponent p)
      (((volume.restrict (region b z r.val)) univ)⁻¹ • volume.restrict (region b z r.val))
    rw [hm,Measure.restrict_apply_univ]
    change _ ≤ eLpNorm (fun x => L (F x) - average (volume.restrict S)
      (fun y => L (F y))) (exponent p) (prob S)
    simp only [havg,G,map_sub,le_refl]
  let A : ℂ →L[ℝ] 𝕜 := RCLike.ofRealCLM.comp Complex.reCLM
  let D : ℂ →L[ℝ] 𝕜 := RCLike.ofRealCLM.comp Complex.imCLM
  have hA (w : ℂ) : ‖A w‖ = |w.re| := RCLike.norm_ofReal (K := 𝕜) w.re
  have hD (w : ℂ) : ‖D w‖ = |w.im| := RCLike.norm_ofReal (K := 𝕜) w.im
  have h1 : 1 ≤ (exponent p : ℝ≥0∞) := by cases p <;> norm_num [exponent]
  have hAr := hbound A (fun w => by rw [hA]; exact Complex.abs_re_le_norm w)
  have hDi := hbound D (fun w => by rw [hD]; exact Complex.abs_im_le_norm w)
  rw [← osc_formula p S hp.1 hp.2 (fun _ : Fin 1 => u) G hmG he]
  calc
    _ ≤ eLpNorm ((fun x => ‖A (G x)‖) + (fun x => ‖D (G x)‖)) (exponent p) (prob S) := by
      apply eLpNorm_mono (hmG.smul_measure _)
      intro x
      rw [Pi.add_apply,Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
        hA,hD]
      exact Complex.norm_le_abs_re_add_abs_im _
    _ ≤ N + N := (eLpNorm_add_le h1).trans (add_le_add hAr hDi)

open scoped Classical in
/-- The L-infinity to BMO-p norm of the projected Riesz vector. A missing
principal-value representative anywhere on the unit ball gives infinite norm. -/
def opNorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : BasisKind) (p : ℕ) (P : Target 𝕜 d → E) : ℝ≥0∞ :=
  if (∀ f : Space d → 𝕜, UnitInput f → ∃ g, IsRiesz f g) then
    ⨆ (f : Space d → 𝕜) (_ : UnitInput f) (g : Space d → Target 𝕜 d) (_ : IsRiesz f g),
      bmo b p (P ∘ g)
  else ⊤

/-- Theorem 1.1 with the frozen quantifiers and physical normalization. -/
theorem theorem_1_1 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (𝕜 : Type) [RCLike 𝕜] (d : ℕ) (hd : 1 ≤ d) (b : BasisKind) (p : ℕ),
        p = 1 ∨ p = 2 →
        let first := opNorm b p (fun v : Target 𝕜 d => v ⟨0, hd⟩)
        let full := opNorm b p (fun v : Target 𝕜 d => v)
        let scale := Real.sqrt (Real.log ((d : ℝ) + 2))
        ENNReal.ofReal (c * scale) ≤ first ∧ first ≤ full ∧ full ≤ ENNReal.ofReal (C * scale) := by
  obtain ⟨c,C,hc,hC,H⟩ := paper_R248_main_unconditional
  refine ⟨c/2,C,by positivity,hC,?_⟩
  intro 𝕜 inst d hd b p hp
  obtain ⟨q,rfl⟩ : ∃ q : OscExponent, p = exponent q := by
    rcases hp with hp | hp
    · exact ⟨.one,hp⟩
    · exact ⟨.two,hp⟩
  obtain ⟨hl,_,hu⟩ := H d hd (oldBasis b) q
  have hfull : ∀ f : Space d → 𝕜, UnitInput f → ∃ g, IsRiesz f g :=
    fun _ hf => unitInput_isRiesz hd hf
  simp only [opNorm, if_pos hfull]
  refine ⟨?_,coordinate_le_vector 𝕜 ⟨0,hd⟩ b _,
    (full_upper hd b q).trans hu⟩
  let s := Real.sqrt (Real.log ((d:ℝ)+2))
  have hn : 0 ≤ c/2*s := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have h := hl.trans (coordinate_lower 𝕜 hd b q ⟨0,hd⟩)
  by_contra! hbad
  have hlt := ENNReal.add_lt_add hbad hbad
  rw [← ENNReal.ofReal_add hn hn,show c/2*s + c/2*s = c*s by ring] at hlt
  exact hlt.not_ge h

end PTZ.R248
