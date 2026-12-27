module

public import EuclideanBallJN.Shell
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}

open scoped Real

/-- The coordinate variance is t/2. -/
def kernel (t : ℝ) (x y : Point d) : ℝ :=
  exp (-(‖y-x‖^2)/t) / (√(π*t))^d

def heat (t : ℝ) (x : Point d) (E : Set (Point d)) := ∫ y in E, kernel t x y

variable {x y z : Point d} {s t : ℝ} {E F : Set (Point d)}

theorem kernel_pos (ht : 0 < t) (x y : Point d) : 0 < kernel t x y := by
  unfold kernel
  positivity

theorem kernel_bound (ht : 0 < t) (x y : Point d) :
    kernel t x y ≤ 1 / (√(π*t))^d :=
  div_le_div_of_nonneg_right (exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ht.le)) (by positivity)

theorem kernel_symm (t : ℝ) (x y : Point d) : kernel t x y = kernel t y x := by
  rw [kernel, kernel, norm_sub_rev]

theorem kernel_cont (ht : 0 < t) (x : Point d) : Continuous (kernel t x) := by
  have h : (√(π*t))^d ≠ 0 := by positivity
  have := ht.ne'
  unfold kernel
  fun_prop

theorem kernel_total (ht : 0 < t) (x : Point d) : ∫ y, kernel t x y = 1 := by
  have h : (0:ℝ) < 1/t := by positivity
  have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Point d) h
  rw [Real.rpow_div_two_eq_sqrt _ (by positivity), Real.rpow_natCast] at h1
  simp only [Point, finrank_euclideanSpace, Fintype.card_fin, show π / (1/t) = π * t by field_simp] at h1
  unfold kernel
  rw [integral_div, ← div_self (show (√(π*t))^d ≠ 0 by positivity)]
  congr 1
  rw [← h1, ← integral_sub_right_eq_self (fun v : Point d => exp (-(1/t) * ‖v‖^2)) x]
  congr 1
  ext v
  congr 1
  ring

theorem kernel_integrable (ht : 0 < t) (x : Point d) : Integrable (kernel t x) := by
  by_contra h
  have h1 := kernel_total ht x
  rw [integral_undef h] at h1
  exact zero_ne_one h1

theorem heat_nonneg (ht : 0 < t) (x : Point d) (E : Set (Point d)) : 0 ≤ heat t x E :=
  integral_nonneg (fun y => (kernel_pos ht x y).le)

theorem heat_mono (ht : 0 < t) (x : Point d) (h : E ⊆ F) :
    heat t x E ≤ heat t x F :=
  setIntegral_mono_set (kernel_integrable ht x).integrableOn
    (Filter.Eventually.of_forall fun y => (kernel_pos ht x y).le) (Filter.Eventually.of_forall h)

theorem heat_univ (ht : 0 < t) (x : Point d) : heat t x univ = 1 := by
  rw [heat, setIntegral_univ, kernel_total ht]

theorem heat_le_one (ht : 0 < t) (x : Point d) (E : Set (Point d)) : heat t x E ≤ 1 :=
  (heat_mono ht x (subset_univ E)).trans_eq (heat_univ ht x)

theorem heat_compl (ht : 0 < t) (x : Point d) (hE : MeasurableSet E) :
    heat t x E + heat t x Eᶜ = 1 := by
  rw [heat, heat, integral_add_compl hE (kernel_integrable ht _), kernel_total ht]

theorem heat_union (ht : 0 < t) (x : Point d) (hE : MeasurableSet E) (hF : MeasurableSet F) :
    heat t x (E ∪ F) ≤ heat t x E + heat t x F := by
  have hi := kernel_integrable ht x
  rw [show E ∪ F = E ∪ (F \ E) by ext; simp, heat, setIntegral_union
    disjoint_sdiff_right (hF.diff hE) hi.integrableOn hi.integrableOn]
  exact add_le_add_right (heat_mono ht x sdiff_subset) _

theorem heat_cover (ht : 0 < t) (x : Point d) {A : Set (Point d)}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (h : A ⊆ E ∪ F) :
    heat t x A ≤ heat t x E + heat t x F :=
  (heat_mono ht x h).trans (heat_union ht x hE hF)

theorem complete_sq (hs : 0 < s) (ht : 0 < t) (a b : Point d) :
    -(‖a‖^2)/s + -(‖b-a‖^2)/t =
      -(‖b‖^2)/(s+t) + -(‖a - (s/(s+t)) • b‖^2)/(s*t/(s+t)) := by
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, real_inner_comm b a,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp
  ring

theorem kernel_pair (hs : 0 < s) (ht : 0 < t) (x y z : Point d) :
    kernel s x z * kernel t z y =
      kernel (s+t) x y * kernel (s*t/(s+t)) (x + (s/(s+t)) • (y-x)) z := by
  have ha := complete_sq hs ht (z-x) (y-x)
  rw [sub_sub_sub_cancel_right, sub_sub] at ha
  unfold kernel
  rw [div_mul_div_comm, div_mul_div_comm, ← exp_add, ← exp_add, ha, ← mul_pow, ← mul_pow,
    ← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
  congr 3
  field_simp

theorem heat_two_step (hs : 0 < s) (ht : 0 < t) (x : Point d) (E : Set (Point d)) :
    Integrable (Function.uncurry fun z y => kernel s x z * kernel t z y)
      (volume.prod (volume.restrict E)) := by
  have h : (√(π*t))^d ≠ 0 := by positivity
  have := ht.ne'
  refine (integrable_prod_iff (by
    apply Continuous.aestronglyMeasurable
    change Continuous (fun p : Point d × Point d => kernel s x p.1 * kernel t p.1 p.2)
    exact ((kernel_cont hs x).comp continuous_fst).mul (by unfold kernel; fun_prop))).2 ?_
  constructor
  · exact Filter.Eventually.of_forall fun z => ((kernel_integrable ht z).restrict (s := E)).const_mul (kernel s x z)
  · apply (kernel_integrable hs x).mono'
    · exact (show AEStronglyMeasurable
        (fun p : Point d × Point d => ‖kernel s x p.1 * kernel t p.1 p.2‖)
          (volume.prod (volume.restrict E)) from
        (((kernel_cont hs x).comp continuous_fst).mul
          (by unfold kernel; fun_prop : Continuous (fun p : Point d × Point d =>
            kernel t p.1 p.2))).norm.aestronglyMeasurable).integral_prod_right'
    · refine Filter.Eventually.of_forall fun z => ?_
      simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg
        (mul_nonneg (kernel_pos hs _ _).le (kernel_pos ht _ _).le), integral_const_mul]
      change ‖kernel s x z * heat t z E‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (kernel_pos hs _ _).le (heat_nonneg ht _ _))]
      exact mul_le_of_le_one_right (kernel_pos hs _ _).le (heat_le_one ht _ _)

theorem heat_semigroup (hs : 0 < s) (ht : 0 < t) (x : Point d) (E : Set (Point d)) :
    (∫ z, kernel s x z * heat t z E) = heat (s+t) x E := by
  unfold heat
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (heat_two_step hs ht x E)]
  simp_rw [kernel_pair hs ht, integral_const_mul, kernel_total (div_pos (mul_pos hs ht)
    (add_pos hs ht)), mul_one]

theorem heat_integrable (hs : 0 < s) (ht : 0 < t) (x : Point d) (E : Set (Point d)) :
    Integrable (fun z => kernel s x z * heat t z E) := by
  have hi := (heat_two_step hs ht x E).integral_prod_left
  simp only [Function.uncurry_apply_pair, integral_const_mul] at hi
  exact hi

theorem midpoint_pair (ht : 0 < t) (x y z : Point d) :
    kernel t x y * kernel t x (z-y) =
      kernel (2*t) x (z-x) * kernel (t/2) ((1/2:ℝ) • z) y := by
  have hp := kernel_pair ht ht x (z-x) y
  rw [show t*t/(t+t) = t/2 by field_simp; ring, show t/(t+t) = 1/2 by field_simp; ring,
    show x + (1/2:ℝ) • (z-x-x) = (1/2:ℝ) • z by module, ← two_mul t] at hp
  rw [← hp]
  unfold kernel
  rw [show z-y-x = z-x-y by abel]

def mirror (z : Point d) (F : Set (Point d)) := (fun y => z-y) ⁻¹' F

theorem mirror_meas (z : Point d) (hF : MeasurableSet F) : MeasurableSet (mirror z F) :=
  hF.preimage (measurable_const.sub measurable_id)

theorem heat_product (ht : 0 < t) (x : Point d) (E : Set (Point d)) (hF : MeasurableSet F) :
    heat t x E * heat t x F =
      ∫ z, kernel (2*t) x (z-x) * heat (t/2) ((1/2:ℝ) • z) (E ∩ mirror z F) := by
  let g (y z : Point d) := kernel t x y * F.indicator (kernel t x) (z-y)
  have hg (y : Point d) : ∫ z, g y z = kernel t x y * heat t x F := by
    unfold g
    rw [integral_const_mul, integral_sub_right_eq_self, integral_indicator hF, heat]
  have hpos (y z : Point d) : 0 ≤ g y z :=
    mul_nonneg (kernel_pos ht _ _).le
      (indicator_nonneg (fun _ _ => (kernel_pos ht _ _).le) _)
  have hi : Integrable (Function.uncurry g) ((volume.restrict E).prod volume) := by
    have hm : Measurable (Function.uncurry g) := by
      apply Measurable.mul ((kernel_cont ht x).measurable.comp measurable_fst)
      exact ((kernel_cont ht x).measurable.indicator hF).comp (measurable_snd.sub measurable_fst)
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine Filter.Eventually.of_forall fun y => ?_
      have hk : Integrable (fun z => F.indicator (kernel t x) (z-y)) := by
        have h1 : (fun z => F.indicator (kernel t x) (z-y)) =
            ((fun z => z-y) ⁻¹' F).indicator (kernel t (y+x)) := by
          ext z
          by_cases hz : z-y ∈ F
          · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ (fun z => z-y) ⁻¹' F from hz),
              kernel, kernel, sub_sub]
          · rw [indicator_of_notMem hz, indicator_of_notMem
              (show z ∉ (fun z => z-y) ⁻¹' F from hz)]
        rw [h1]
        exact (kernel_integrable ht _).indicator (hF.preimage (measurable_id.sub measurable_const))
      exact hk.const_mul (kernel t x y)
    · simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (hpos _ _), hg]
      exact ((kernel_integrable ht x).restrict (s := E)).mul_const _
  have hpair (z : Point d) : ∫ y in E, g y z =
      kernel (2*t) x (z-x) * heat (t/2) ((1/2:ℝ) • z) (E ∩ mirror z F) := by
    have hfun : (fun y => g y z) = fun y =>
        kernel (2*t) x (z-x) * (mirror z F).indicator (kernel (t/2) ((1/2:ℝ) • z)) y := by
      ext y
      unfold g
      by_cases hy : z-y ∈ F
      · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ mirror z F from hy),
          midpoint_pair ht]
      · rw [indicator_of_notMem hy, indicator_of_notMem (show y ∉ mirror z F from hy),
          mul_zero, mul_zero]
    rw [hfun, integral_const_mul, setIntegral_indicator (mirror_meas z hF), heat]
  have hs := integral_integral_swap hi
  simp_rw [hg, hpair] at hs
  rw [integral_mul_const] at hs
  exact hs

end EuclideanBallJN
