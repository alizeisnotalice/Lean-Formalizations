module

public import Gap.Geometry.CorrectedClassicalDivergence
public import Gap.Core.Smoothing.Cone
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # From a scalar kernel's Hessian lower bound to monotonicity of stress heat mass

The spatial inequality here follows from the literal stationarity assumption,
including for singular probabilities. Heat kernel existence and the matrix
heat estimate are separate inputs.
-/

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace Set
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Geometry

variable {n : ℕ} {τ : Measure (Amb n)} {A : Amb n → End n}

/-- The trace of the product of two positive endomorphisms is nonnegative if
the first endomorphism is self-adjoint. -/
theorem trace_comp_nonneg (B H : End n)
    (hB : ∀ u v, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ)
    (hBpos : ∀ u, 0 ≤ ⟪B u, u⟫_ℝ) (hHpos : ∀ u, 0 ≤ ⟪H u, u⟫_ℝ) :
    0 ≤ LinearMap.trace ℝ (Amb n) (B.comp H).toLinearMap := by
  have hs : B.toLinearMap.IsSymmetric := hB
  have hdim : Module.finrank ℝ (Amb n) = n + 2 := by simp
  let b := hs.eigenvectorBasis hdim
  let eig := hs.eigenvalues hdim
  have hb (i : Fin (n + 2)) : B (b i) = eig i • b i := hs.apply_eigenvectorBasis hdim i
  have hnonneg (i : Fin (n + 2)) : 0 ≤ eig i := by
    simpa only [hb, real_inner_smul_left, real_inner_self_eq_norm_sq,
      b.orthonormal.norm_eq_one, one_pow, mul_one] using hBpos (b i)
  rw [trace_in_orthonormal_basis b]
  apply Finset.sum_nonneg
  intro i hi
  rw [ContinuousLinearMap.comp_apply, ← hB, hb, real_inner_smul_left]
  exact mul_nonneg (hnonneg i) ((real_inner_comm (b i) (H (b i))).symm ▸ hHpos (b i))

private theorem integrable_stress_trace_hess (hA : IsStress τ A) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    Integrable (fun x => LinearMap.trace ℝ (Amb n) ((A x).comp (hessS f x)).toLinearMap) τ := by
  let L := Hodge.traceCLM n
  let H := hessS f
  have hH : Continuous H := (contDiff_covD (contDiff_gradS hf)).continuous
  have hCont : Continuous (fun p : End n × End n => L (p.1.comp p.2)) :=
    L.continuous.comp (continuous_fst.clm_comp continuous_snd)
  simp_rw [← Hodge.traceCLM_apply]
  have hi : Integrable (fun x => ‖L‖ * ‖H x‖) τ := hA.integrable (hH.norm.const_mul ‖L‖)
  apply hi.mono'
  · exact hCont.comp_aestronglyMeasurable (hA.2.2.1.prodMk hH.aestronglyMeasurable)
  · filter_upwards [hA.2.2.2.1] with x hx
    calc
      ‖L ((A x).comp (H x))‖ ≤ ‖L‖ * ‖(A x).comp (H x)‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (‖A x‖ * ‖H x‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg L)
      _ ≤ ‖L‖ * ‖H x‖ := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg L)
        exact mul_le_of_le_one_left (norm_nonneg (H x)) (Smoothing.admissible_norm_le hx)

/-- Integrating the spherical Laplacian against a stationary probability
leaves just the complementary trace-one stress. -/
theorem integral_lapS_eq_complement (hn : 0 < n) (hA : IsStress τ A)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ x, lapS f x ∂τ) =
      ∫ x, LinearMap.trace ℝ (Amb n) ((complement A x).comp (hessS f x)).toLinearMap ∂τ := by
  have heq :
      (fun x => LinearMap.trace ℝ (Amb n) ((complement A x).comp (hessS f x)).toLinearMap) =ᵐ[τ]
        fun x => lapS f x + Lop A f x := by
    filter_upwards [hA.2.1] with x hx
    have hp : (proj x).comp (hessS f x) = hessS f x := by
      ext1 z
      exact proj_idempotent hn hx _
    rw [complement, ContinuousLinearMap.sub_comp, ContinuousLinearMap.toLinearMap_sub,
      map_sub, hp]
    change _ = (LinearMap.trace ℝ (Amb n) (hessS f x).toLinearMap) -
      LinearMap.trace ℝ (Amb n) ((A x).comp (hessS f x)).toLinearMap
    rfl
  have hi := hA.integrable (contDiff_lapS hf).continuous
  have hj : Integrable (Lop A f) τ := (integrable_stress_trace_hess hA hf).neg
  rw [integral_congr_ae heq, integral_add hi hj, integral_Lop_zero hn hA hf, add_zero]

/-- The integrated scalar Hessian lower bound used in the proof of the
(t^{1/2}) comparison of heat densities. -/
theorem integral_lapS_lower_of_hessian (hn : 0 < n) (hA : IsStress τ A)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ)
    (hessian : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ∀ u,
      0 ≤ ⟪(hessS f x + (c * f x) • proj x) u, u⟫_ℝ) :
    -c * (∫ x, f x ∂τ) ≤ ∫ x, lapS f x ∂τ := by
  rw [integral_lapS_eq_complement hn hA hf, ← integral_const_mul]
  have hi : Integrable (fun x => -c * f x) τ := (hA.integrable hf.continuous).const_mul (-c)
  have he :
      (fun x => LinearMap.trace ℝ (Amb n) ((complement A x).comp (hessS f x)).toLinearMap) =ᵐ[τ]
        fun x => lapS f x + Lop A f x := by
    filter_upwards [hA.2.1] with x hx
    have hp : (proj x).comp (hessS f x) = hessS f x := by
      ext1 z
      exact proj_idempotent hn hx _
    simp only [complement, ContinuousLinearMap.sub_comp, ContinuousLinearMap.toLinearMap_sub,
      map_sub, hp, Lop]
    rfl
  have hj : Integrable (fun x => LinearMap.trace ℝ (Amb n)
      ((complement A x).comp (hessS f x)).toLinearMap) τ :=
    ((hA.integrable (contDiff_lapS hf).continuous).add
      (integrable_stress_trace_hess hA hf).neg).congr he.symm
  apply integral_mono_ae hi hj
  filter_upwards [hA.2.1, hA.2.2.2.1] with x hx hxA
  have h := trace_comp_nonneg (complement A x) (hessS f x + (c * f x) • proj x)
    (complement_symmetric hxA) (complement_pos hn hx hxA) (hessian x hx)
  have hc : (complement A x).comp (proj x) = complement A x := by
    rw [complement, ContinuousLinearMap.sub_comp, comp_proj_of_annihilates hxA.1,
      show (proj x).comp (proj x) = proj x from ContinuousLinearMap.ext (proj_idempotent hn hx)]
  rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, hc,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
    map_smul, trace_complement hn hx hxA, smul_eq_mul, mul_one] at h
  linarith


/-- Scalar heat mass as a function of time for a fixed observation point.
The kernel slice is integrated against the given probability itself. -/
def stressHeatMass (τ : Measure (Amb n)) (K : ℝ → Amb n → ℝ) (t : ℝ) : ℝ :=
  ∫ y, K t y ∂τ

/-- The stationary trace-one reduction yields monotonicity from the true
kernel Hessian bound and differentiation of its integration against `τ`. -/
theorem sqrt_stressHeatMass_monotone (hn : 0 < n) (hA : IsStress τ A)
    (K : ℝ → Amb n → ℝ)
    (hSmooth : ∀ t > 0, ContDiff ℝ ∞ (K t))
    (hDiff : ∀ t > 0, HasDerivAt (stressHeatMass τ K) (∫ y, lapS (K t) y ∂τ) t)
    (hHessian : ∀ t > 0, ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ u,
      0 ≤ ⟪(hessS (K t) y + (K t y / (2 * t)) • proj y) u, u⟫_ℝ) :
    MonotoneOn (fun t => Real.sqrt t * stressHeatMass τ K t) (Ioi 0) := by
  let p := stressHeatMass τ K
  have hderiv (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun t => Real.sqrt t * p t)
        ((1 / (2 * Real.sqrt t)) * p t + Real.sqrt t * (∫ y, lapS (K t) y ∂τ)) t :=
    (Real.hasDerivAt_sqrt ht.ne').mul (hDiff t ht)
  apply monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ))
  · exact fun t ht => (hderiv t (mem_Ioi.mp ht)).continuousAt.continuousWithinAt
  · intro t ht
    exact (hderiv t (by simpa only [interior_Ioi, mem_Ioi] using ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' : 0 < t := by simpa only [interior_Ioi, mem_Ioi] using ht
    rw [(hderiv t ht').deriv]
    have h := integral_lapS_lower_of_hessian hn hA (hSmooth t ht') (1 / (2 * t))
      (fun y hy u => by
        have he : (1 / (2 * t)) * K t y = K t y / (2 * t) := by ring
        rw [he]
        exact hHessian t ht' y hy u)
    have h2 := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg t)
    change Real.sqrt t * (-(1 / (2 * t)) * p t) ≤ _ at h2
    have hcoef : Real.sqrt t * (-(1 / (2 * t)) * p t) =
        -((1 / (2 * Real.sqrt t)) * p t) := by
      have hsq := Real.sq_sqrt ht'.le
      have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht').ne'
      field_simp [ht'.ne', hs]
      rw [hsq]
    rw [hcoef] at h2
    linarith only [h2]

theorem stressHeatMass_bound_of_one (p : ℝ → ℝ) {C : ℝ}
    (hm : MonotoneOn (fun t => Real.sqrt t * p t) (Ioi 0))
    (h1 : p 1 ≤ C) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    p t ≤ C / Real.sqrt t := by
  apply (le_div_iff₀ (Real.sqrt_pos.2 ht)).mpr
  rw [mul_comm]
  have hb := hm (mem_Ioi.mpr ht) (mem_Ioi.mpr zero_lt_one) ht1
  change Real.sqrt t * p t ≤ Real.sqrt (1 : ℝ) * p 1 at hb
  rw [Real.sqrt_one, one_mul] at hb
  exact hb.trans h1

end YauGap.Geometry
