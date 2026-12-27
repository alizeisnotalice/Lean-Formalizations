module

public import Mathlib
public import R363.ActualJointLaw

@[expose] public section

/-!
# Centered Maximal Averages of a Box

Peng, Tang and Zheng, Hexagon 2612.07597v1. Coordinates carry product
Lebesgue measure. A single function of a real parameter determines all
averaging half-widths at all spatial points.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace PTZ.R363

/-- Cartesian coordinates on ℝᵈ, equipped with product Lebesgue measure. -/
abbrev Space (d : ℕ) := Fin d → ℝ

variable {d : ℕ}

/-- Closed axis-parallel box of half-widths s centered at x. -/
def box (s x : Space d) : Set (Space d) := {y | ∀ i, |y i - x i| ≤ s i}

/-- Positivity of every half-width of the input box. -/
def Positive (s : Space d) : Prop := ∀ i, 0 < s i

/-- Positive, coordinatewise nondecreasing, locally absolutely continuous radii,
at least one of which grows to infinity at the right end. -/
def Admissible (r : ℝ → Space d) : Prop :=
  (∀ l, Positive (r l)) ∧
  (∀ i, Monotone (fun l => r l i)) ∧
  (∀ (i : Fin d) (a b : ℝ), AbsolutelyContinuousOnInterval (fun l => r l i) a b) ∧
  ∃ i, Tendsto (fun l => r l i) atTop atTop

/-- Every coordinate shrinks to zero at the left end. -/
def Shrinks (r : ℝ → Space d) : Prop := ∀ i, Tendsto (fun l => r l i) atBot (𝓝 0)

/-- A_l(x), the volume of the intersection divided by the full averaging volume. -/
def average (s : Space d) (r : ℝ → Space d) (l : ℝ) (x : Space d) : ℝ≥0∞ :=
  volume (box s 0 ∩ box (r l) x) / volume (box (r l) 0)

/-- Centered maximal function of the given box indicator along the prescribed chain. -/
def maximal (s : Space d) (r : ℝ → Space d) (x : Space d) : ℝ≥0∞ :=
  ⨆ l : ℝ, average s r l x

/-- The strict superlevel volume multiplied by its level. -/
def weakMass (s : Space d) (r : ℝ → Space d) (lam : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal lam * volume {x | ENNReal.ofReal lam < maximal s r x}

/-- The cube family r_i(l) = exp(l), independent of the spatial point. -/
def cubes (d : ℕ) (l : ℝ) : Space d := fun _ => Real.exp l

/-- The measure P_l with density A_l/|Q| relative to product Lebesgue measure. -/
def spatialLaw (s : Space d) (r : ℝ → Space d) (l : ℝ) : Measure (Space d) :=
  (volume : Measure (Space d)).withDensity (fun x => average s r l x / volume (box s 0))

/-- The logarithmic loss T_l, taking value +∞ at zero overlap. -/
def loss (s : Space d) (r : ℝ → Space d) (l : ℝ) (x : Space d) : ℝ≥0∞ :=
  let a := average s r l x
  if a = 0 then ∞ else ENNReal.ofReal (-Real.log a.toReal)

/-- Indices on the strictly sloping part of the one-dimensional overlap. -/
def slopes (s : Space d) (r : ℝ → Space d) (l : ℝ) (x : Space d) : Finset (Fin d) :=
  Finset.univ.filter fun i => |s i - r l i| < |x i| ∧ |x i| < s i + r l i

/-- The deterministic shift t in the one-time law (2.1). -/
def shift (s : Space d) (r : ℝ → Space d) (l : ℝ) : ℝ :=
  ∑ i : Fin d, max 0 (Real.log (r l i / s i))

/-- Probability that the sloping coordinates are exactly J in the independent Bernoulli law. -/
def activeMass (s : Space d) (r : ℝ → Space d) (l : ℝ) (J : Finset (Fin d)) : ℝ≥0∞ :=
  ∏ i : Fin d, ENNReal.ofReal
    (let p := min (s i) (r l i) / max (s i) (r l i)
     if i ∈ J then p else 1 - p)

/-- Exponential distribution of rate two on the real line. -/
def exponential : Measure ℝ :=
  (volume : Measure ℝ).withDensity
    (fun u => if 0 ≤ u then ENNReal.ofReal (2 * Real.exp (-2 * u)) else 0)

/-- The logarithmic derivative a_i(l), zero where the derivative does not exist. -/
def rate (r : ℝ → Space d) (l : ℝ) (i : Fin d) : ℝ :=
  deriv (fun u => Real.log (r u i)) l

/-- V_l(x), adding a_i B_i/2 below s_i and a_i(1−B_i/2) at or above s_i. -/
def speed (s : Space d) (r : ℝ → Space d) (l : ℝ) (x : Space d) : ℝ :=
  ∑ i : Fin d,
    let b : ℝ := if i ∈ slopes s r l x then 1 else 0
    if r l i < s i then rate r l i * b / 2 else rate r l i * (1 - b / 2)

/-- Extend a test on nonnegative reals to +∞ by the value zero. -/
def test (g : ℝ → ℝ≥0∞) (v : ℝ≥0∞) : ℝ≥0∞ := if v = ∞ then 0 else g v.toReal

/-- The occupation integral of Lemma 3.1, with no finiteness restriction on the test. -/
def occupation (s : Space d) (r : ℝ → Space d) (g : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ l : ℝ, (∫⁻ x, ENNReal.ofReal (speed s r l x) * test g (loss s r l x)
    ∂(spatialLaw s r l)) ∂volume

open _root_.R363
open Set
set_option maxHeartbeats 2500000

private def chain (s : Space d) (r : ℝ → Space d) (hs : Positive s) (hr : Admissible r) :
    ActualBoxChain d where
  s := s
  r := fun i l => r l i
  hs_pos := hs
  hr_pos := fun i l => hr.1 l i
  hr_mono := hr.2.1
  hr_cont := by
    intro i
    apply continuous_iff_continuousAt.mpr
    intro x
    have hc := (hr.2.2.1 i (x-1) (x+1)).continuousOn
    rw [uIcc_of_le (by linarith : x-1 ≤ x+1)] at hc
    exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  hr_AC := by
    intro i
    apply (monotoneLocallyAC_iff_primitive _ _ _).mpr
    refine ⟨deriv (fun u => r u i), fun _ => (hr.2.1 i).deriv_nonneg,
      measurable_deriv _,fun u v => (hr.2.2.1 i u v).intervalIntegrable_deriv,
      fun u v => (hr.2.2.1 i u v).integral_deriv_eq_sub⟩
  hr_unbounded := hr.2.2.2

private lemma box_zero (s : Space d) :
    box s 0 = Set.pi Set.univ (fun i => Icc (-s i) (s i)) := by
  ext y
  constructor
  · intro hy i _
    change -s i ≤ y i ∧ y i ≤ s i
    simpa only [Pi.zero_apply, sub_zero, abs_le] using hy i
  · intro hy i
    rw [Pi.zero_apply, sub_zero, abs_le]
    exact hy i (Set.mem_univ i)

private lemma box_average (s : Space d) (r : ℝ → Space d) (hs : Positive s) (hr : Admissible r)
    (l : ℝ) (x : Space d) :
    average s r l x = ENNReal.ofReal (avgFun (chain s r hs hr).toChain l x) := by
  let C := chain s r hs hr
  have htrans : box (r l) x = actualTranslatedR C l x := by
    rw [actualTranslatedR_eq]
    ext y
    constructor
    · intro h i _
      obtain ⟨a,b⟩ := abs_le.mp (h i)
      change x i - r l i ≤ y i ∧ y i ≤ x i + r l i
      constructor <;> linarith
    · intro h i
      have e : x i - r l i ≤ y i ∧ y i ≤ x i + r l i := h i (Set.mem_univ i)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hQ : box s 0 = actualQ C := box_zero s
  have hR : box (r l) 0 = actualR C l := box_zero (r l)
  rw [average,htrans,hQ,hR,← actualAverage_eq,actualAverage,
    volume_actual_overlap,volume_actualR]
  have hpos : 0 < ∏ i : Fin d, 2 * C.r i l :=
    Finset.prod_pos fun i _ => mul_pos (by norm_num) (C.hr_pos i l)
  rw [ENNReal.toReal_ofReal hpos.le,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ => overlapLen_nonneg _ _ _),
    ENNReal.ofReal_div_of_pos hpos]

private lemma level_eq (s : Space d) (r : ℝ → Space d) (hs : Positive s) (hr : Admissible r)
    (lam : ℝ) (hl : 0 < lam) :
    weakMass s r lam = ENNReal.ofReal lam *
      volume {x | lam < actualMaximal (chain s r hs hr) x} := by
  unfold weakMass
  congr 2
  ext x
  simp only [Set.mem_setOf_eq,maximal,lt_iSup_iff,box_average s r hs hr,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl.le,actualMaximal_eq,maximalAvg,
    lt_ciSup_iff (avgFun_bddAbove (chain s r hs hr).toChain x)]

private lemma law_eq (s : Space d) (r : ℝ → Space d) (hs : Positive s) (hr : Admissible r)
    (l : ℝ) : spatialLaw s r l = physicalMeasure (chain s r hs hr).toChain l := by
  have hQ : box s 0 = actualQ (chain s r hs hr) := box_zero s
  unfold spatialLaw physicalMeasure
  simp only [box_average s r hs hr,hQ,volume_actualQ,ENNReal.ofReal_div_of_pos
    (boxVol_pos (chain s r hs hr).toChain)]

private lemma loss_eq (s : Space d) (r : ℝ → Space d) (hs : Positive s) (hr : Admissible r)
    (l : ℝ) (x : Space d) : loss s r l x = actualLoss (chain s r hs hr) l x := by
  let C := chain s r hs hr
  have ha := avgFun_nonneg C.toChain l x
  simp only [loss,box_average s r hs hr,actualLoss,actualAverage_eq]
  by_cases hp : 0 < avgFun C.toChain l x
  · rw [if_neg (ENNReal.ofReal_pos.mpr hp).ne',ENNReal.toReal_ofReal ha,if_pos hp]
  · have hz := le_antisymm (not_lt.mp hp) ha
    rw [if_neg hp,hz,ENNReal.ofReal_zero,if_pos rfl]

private lemma speed_ae (s : Space d) (r : ℝ → Space d) (hs : Positive s) (hr : Admissible r) :
    ∀ᵐ l ∂(volume : Measure ℝ), ∀ x : Space d,
      speed s r l x = VFun (chain s r hs hr).toChain l x := by
  let C := chain s r hs hr
  filter_upwards [actual_logRate_ae_deriv C] with l hl
  intro x
  rw [VFun_eq_sum_VCoord, speed]
  apply Finset.sum_congr rfl
  intro i _
  have he : rate r l i = logRate C i l := (hl i).deriv
  have hb : (if i ∈ slopes s r l x then (1 : ℝ) else 0) = BFun (s i) (r l i) (x i) := by
    simp [slopes,BFun,isSloping]
  rw [he,hb]
  rfl

private lemma exp_eq : exponential = expMeasure := by
  have h : (fun u : ℝ => if 0 ≤ u then ENNReal.ofReal (2 * Real.exp (-2*u)) else 0) =
      (Ici (0 : ℝ)).indicator (fun u => ENNReal.ofReal (expDensity u)) := by
    funext u
    simp [Set.indicator,expDensity]
  rw [exponential,h,withDensity_indicator measurableSet_Ici,
    ← Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := volume) (a := (0 : ℝ)))]
  rfl

/-- Theorem 1.1, weak (1,1) with constant one at every positive level. -/
theorem theorem_1_1_upper (s : Space d) (r : ℝ → Space d) (hs : Positive s)
    (hr : Admissible r) (lam : ℝ) (hl : 0 < lam) :
    weakMass s r lam ≤ volume (box s 0) := by
  rw [level_eq s r hs hr lam hl, show box s 0 = actualQ (chain s r hs hr) from box_zero s]
  exact (paper_main_actual _).1 lam hl

/-- Theorem 1.1, exact weak norm if the averaging rectangles shrink at the left end. -/
theorem theorem_1_1_sharp (s : Space d) (r : ℝ → Space d) (hs : Positive s)
    (hr : Admissible r) (hzero : Shrinks r) :
    (⨆ (lam : ℝ) (_ : 0 < lam), weakMass s r lam) = volume (box s 0) := by
  have he := (paper_main_actual (chain s r hs hr)).2 hzero
  rw [iSup_subtype] at he
  rw [show box s 0 = actualQ (chain s r hs hr) from box_zero s, ← he]
  exact iSup_congr fun lam => iSup_congr fun hl => level_eq s r hs hr lam hl

/-- The centered cube consequence for an arbitrary positive-dimensional input box. -/
theorem cube_case (hd : 0 < d) (s : Space d) (hs : Positive s) :
    (⨆ (lam : ℝ) (_ : 0 < lam), weakMass s (cubes d) lam) = volume (box s 0) := by
  apply theorem_1_1_sharp s (cubes d) hs
  · refine ⟨fun _ _ => Real.exp_pos _, fun _ => Real.exp_monotone,
      fun _ _ _ => ?_, ⟨⟨0,hd⟩,Real.tendsto_exp_atTop⟩⟩
    exact (Real.contDiff_exp.contDiffOn).absolutelyContinuousOnInterval
  · exact fun _ => Real.tendsto_exp_atBot

/-- Equation (2.1), joint distribution of T and the complete set of sloping indices.
The product measure supplies independent rate-two exponentials. -/
theorem fixed_time_law (s : Space d) (r : ℝ → Space d) (hs : Positive s)
    (hr : Admissible r) (l : ℝ) (J : Finset (Fin d)) (E : Set ℝ≥0∞) (hE : MeasurableSet E) :
    spatialLaw s r l {x | slopes s r l x = J ∧ loss s r l x ∈ E} =
      activeMass s r l J * (Measure.pi (fun _ : Fin d => exponential))
        {z : Space d | ENNReal.ofReal (shift s r l + ∑ i ∈ J, z i) ∈ E} := by
  classical
  let C := chain s r hs hr
  let P := physicalMeasure C.toChain l
  let M := independentExp d
  letI : IsProbabilityMeasure P := physicalMeasure_prob _ _
  letI : IsProbabilityMeasure M := independentExp_prob _
  let bit : Finset (Fin d) → Space d := fun I i => if i ∈ I then 1 else 0
  have hb : Function.Injective bit := by
    intro I K h
    ext i
    have he := congrFun h i
    by_cases hi : i ∈ I <;> by_cases hk : i ∈ K <;> simp [bit,hi,hk] at he ⊢
  let A : Set (ℝ × Space d) := {z | ENNReal.ofReal z.1 ∈ E ∧ z.2 = bit J}
  have hA : MeasurableSet A :=
    (hE.preimage measurable_fst.ennreal_ofReal).inter
      (measurableSet_eq_fun measurable_snd measurable_const)
  let g : ℝ × Space d → ℝ := A.indicator 1
  have hg : Measurable g := measurable_const.indicator hA
  have hbound : ∀ z, |g z| ≤ 1 := by
    intro z
    by_cases hz : z ∈ A <;> simp [g,Set.indicator,hz]
  let b : Space d → Space d := fun x i => BFun (C.s i) (C.r i l) (x i)
  let F : Space d → ℝ × Space d := fun x => (negLogAvg C.toChain l x,b x)
  have hF : Measurable F := (negLogAvg_measurable C.toChain l).prodMk
    (Measurable.of_eval (BFun_spatial_measurable C.toChain l))
  have he (x : Space d) : b x = bit (slopes s r l x) := by
    funext i
    change BFun (s i) (r l i) (x i) = _
    simp [bit,slopes,BFun,isSloping]
  have hp : P {x | slopes s r l x = J ∧ loss s r l x ∈ E} = P (F ⁻¹' A) := by
    apply measure_congr
    filter_upwards [actualLoss_ae_eq C l] with x hx
    rw [loss_eq s r hs hr,hx]
    change (slopes s r l x = J ∧ ENNReal.ofReal (negLogAvg C.toChain l x) ∈ E) ↔
      ENNReal.ofReal (negLogAvg C.toChain l x) ∈ E ∧ b x = bit J
    rw [he, hb.eq_iff, and_comm]
  let B : Set (Space d) := {z | ENNReal.ofReal (shift s r l + ∑ i ∈ J, z i) ∈ E}
  have hB : MeasurableSet B :=
    hE.preimage (measurable_const.add (Finset.measurable_sum J (fun i _ => measurable_pi_apply i))).ennreal_ofReal
  have hmain := actual_joint_loss_slope_law C l g hg zero_le_one hbound
  have hleft : (∫ x, g (F x) ∂P) = (P (F ⁻¹' A)).toReal := by
    have hi := integral_indicator_one (μ := P) (hA.preimage hF)
    refine Eq.trans ?_ hi
    apply integral_congr_ae
    filter_upwards with x
    simp [g, Set.indicator]
  have hright : (∫ y, g (tSum C.toChain l + maskedSum J y,bit J) ∂M) = (M B).toReal := by
    have he' : (fun y => g (tSum C.toChain l + maskedSum J y,bit J)) =
        B.indicator (1 : Space d → ℝ) := by
      funext y
      have eh : maskedSum J y = ∑ i ∈ J, y i := by
        simp [maskedSum,maskLoss,← Finset.sum_filter]
      have et : tSum C.toChain l = shift s r l := rfl
      simp [g,Set.indicator,A,B,eh,et]
    rw [he']
    exact integral_indicator_one hB
  change (∫ x, g (F x) ∂P) = ∑ I : Finset (Fin d), piWeight (mixP C l) I *
    (∫ y, g (tSum C.toChain l + maskedSum I y,bit I) ∂M) at hmain
  rw [hleft,Finset.sum_eq_single J] at hmain
  · rw [hright] at hmain
    have hnon : ∀ i, 0 ≤ mixP C l i := fun i => (pFun_pos (C.hs_pos i) (C.hr_pos i l)).le
    have hone : ∀ i, mixP C l i ≤ 1 := fun i => pFun_le_one (C.hs_pos i)
    have hw : activeMass s r l J = ENNReal.ofReal (piWeight (mixP C l) J) := by
      let v : Fin d → ℝ := fun i => if i ∈ J then mixP C l i else 1 - mixP C l i
      have hv (i : Fin d) (_ : i ∈ Finset.univ) : 0 ≤ v i := by
        dsimp only [v]
        split
        · exact hnon _
        · exact sub_nonneg.mpr (hone _)
      change (∏ i, ENNReal.ofReal (v i)) = _
      rw [← ENNReal.ofReal_prod_of_nonneg hv,← Finset.prod_mul_prod_compl J v]
      unfold piWeight
      congr 2
      · exact Finset.prod_congr rfl fun i hi => if_pos hi
      · exact Finset.prod_congr rfl fun i hi => if_neg (Finset.mem_compl.mp hi)
    rw [law_eq s r hs hr,hp,hw,exp_eq]
    change P (F ⁻¹' A) = ENNReal.ofReal (piWeight (mixP C l) J) * M B
    have hh := congrArg ENNReal.ofReal hmain
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_mul (piWeight_nonneg hnon hone J),
      ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
    exact hh
  · intro I _ hij
    have hn : bit I ≠ bit J := fun h => hij (hb h)
    simp [g,A,Set.indicator,hn]
  · simp

/-- Normalization and the zero mass of infinite losses in Lemma 3.1. -/
theorem lemma_3_1_probability (s : Space d) (r : ℝ → Space d) (hs : Positive s)
    (hr : Admissible r) (l : ℝ) :
    IsProbabilityMeasure (spatialLaw s r l) ∧ spatialLaw s r l {x | loss s r l x = ∞} = 0 := by
  simp only [law_eq s r hs hr, loss_eq s r hs hr]
  exact ⟨physicalMeasure_prob _ _,actualLoss_infinite_null _ _⟩

/-- Lemma 3.1 for every nonnegative Borel test, including equality in the shrinking case.
The values of g on negative reals do not enter either side. -/
theorem lemma_3_1_occupation (s : Space d) (r : ℝ → Space d) (hs : Positive s)
    (hr : Admissible r) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    occupation s r g ≤ (∫⁻ u in Set.Ici (0 : ℝ), g u ∂volume) ∧
    (Shrinks r → occupation s r g = (∫⁻ u in Set.Ici (0 : ℝ), g u ∂volume)) := by
  let C := chain s r hs hr
  have ht : Measurable (test g) := by
    unfold test
    exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const (hg.comp ENNReal.measurable_toReal)
  have hu : (∫⁻ t in Set.Ici (0 : ℝ), test g (ENNReal.ofReal t)) =
      ∫⁻ t in Set.Ici (0 : ℝ), g t := by
    apply setLIntegral_congr_fun measurableSet_Ici
    intro t h
    change test g (ENNReal.ofReal t) = g t
    change 0 ≤ t at h
    unfold test
    rw [if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h]
  have ho : occupation s r g = ∫⁻ l : ℝ, ∫⁻ x : Space d,
      test g (actualLoss C l x) * ENNReal.ofReal (VFun C.toChain l x)
        ∂(physicalMeasure C.toChain l) := by
    apply lintegral_congr_ae
    filter_upwards [speed_ae s r hs hr] with l hl
    rw [law_eq s r hs hr]
    apply lintegral_congr
    intro x
    rw [hl x,loss_eq s r hs hr,mul_comm]
  rw [ho,← hu]
  exact ⟨paper_lemma_3_1 C ht,fun hz => paper_lemma_3_1_eq C hz ht⟩

/-- Equation (4.1), at each fixed x and almost every parameter in the positive range.
The derivative is only bounded above. -/
theorem loss_derivative (s : Space d) (r : ℝ → Space d) (hs : Positive s)
    (hr : Admissible r) (x : Space d) :
    ∀ᵐ l ∂(volume : Measure ℝ), 0 < average s r l x →
      DifferentiableAt ℝ (fun u => (loss s r u x).toReal) l ∧
      deriv (fun u => (loss s r u x).toReal) l ≤ speed s r l x := by
  let C := chain s r hs hr
  let V : ℝ → ℝ := fun t => VFun C.toChain t x
  let U : ℝ → ℝ := fun t => ∫ l in (0 : ℝ)..t, V l
  let T : ℝ → ℝ := fun t => (loss s r t x).toReal
  let S : Set ℝ := {t | 0 < avgFun C.toChain t x}
  have hV : Measurable V :=
    (VFun_pair_measurable C.toChain).comp (measurable_id.prodMk measurable_const)
  have hi (a b : ℝ) : IntervalIntegrable V volume a b := by
    have hsum : IntervalIntegrable (∑ i : Fin d, logRate C i) volume a b :=
      IntervalIntegrable.sum _ fun i _ => (logWidth_primitive C i).integrable a b
    apply hsum.mono_fun' hV.aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (VFun_nonneg C.toChain t x), Finset.sum_apply]
    exact VFun_le_sum_rates C.toChain t x
  have hp : Primitive U V := by
    refine ⟨hV,hi,?_⟩
    intro a b
    unfold U
    rw [eq_sub_iff_add_eq,add_comm,intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b)]
  have hT (t : ℝ) (ht : t ∈ S) : T t = negLogAvg C.toChain t x := by
    unfold T
    change 0 < avgFun C.toChain t x at ht
    rw [loss_eq s r hs hr,actualLoss,actualAverage_eq,if_pos ht]
    exact ENNReal.toReal_ofReal (negLogAvg_nonneg C.toChain t x)
  have hmono : MonotoneOn (U - T) S := by
    intro a ha b hb hab
    have h := (actual_path_increment C hab (x := x) ha).2
    change negLogAvg C.toChain b x - negLogAvg C.toChain a x ≤ ∫ t in a..b, V t at h
    rw [hp.increment] at h
    rw [Pi.sub_apply,Pi.sub_apply,hT a ha,hT b hb]
    linarith
  filter_upwards [hp.ae_hasDerivAt,hmono.ae_differentiableWithinAt_of_mem,
    speed_ae s r hs hr] with l hu hm hv
  intro hl
  rw [box_average s r hs hr] at hl
  have hs' : l ∈ S := ENNReal.ofReal_pos.mp hl
  have hn : S ∈ 𝓝 l := (isOpen_lt continuous_const (avgFun_time_continuous C.toChain x)).mem_nhds hs'
  have hw := (hm hs').differentiableAt hn
  have hdiff : DifferentiableAt ℝ T l := by
    simpa only [sub_sub_cancel] using hu.differentiableAt.sub hw
  have hnon : 0 ≤ derivWithin (U - T) S l := hmono.derivWithin_nonneg
  rw [derivWithin_of_mem_nhds hn,deriv_sub hu.differentiableAt hdiff,hu.deriv] at hnon
  rw [hv x]
  exact ⟨hdiff, sub_nonneg.mp hnon⟩

end PTZ.R363

end

