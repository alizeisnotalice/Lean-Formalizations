module

public import Gap.Selection.PotentialCapComparison
public import Gap.Selection.IntrinsicProjectionDefect

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators

namespace YauGap.Selection

open YauGap.Geometry YauGap.Recovery YauGap.Moving

theorem averageSmoothSquareCap_smooth {L : ℝ} (hL : 0 < L) :
    ContDiff ℝ ∞ (averageSmoothSquareCap L) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have h : ContDiff ℝ ∞ (fun y : ℝ => y^2/3) := (contDiff_id.pow 2).div_const _
    apply h.contDiffAt.congr_of_eventuallyEq
    have hE := continuous_abs.continuousAt.eventually_lt continuousAt_const
      (show |(0:ℝ)| < L by simpa only [abs_zero] using hL)
    exact hE.mono fun y hy => averageSmoothSquareCap_eq hL hy.le
  · have h := ((smoothSquarePrimitive_smooth L).contDiffAt (x := x)).div
      ((contDiff_id : ContDiff ℝ ∞ (id : ℝ → ℝ)).contDiffAt) hx
    apply h.congr_of_eventuallyEq
    exact (eventually_ne_nhds hx).mono fun y hy => by
      change averageSmoothSquareCap L y = smoothSquarePrimitive L y/y
      rw [smoothSquarePrimitive_eq,eq_div_iff hy,mul_comm]

theorem commonPotential_cap_le_tail (I : ℕ → Input) {C : ℝ} (hC : 0 ≤ C)
    (r : CommonTestResponses I C) {L : ℝ} (hL : 1 ≤ L) :
    let v i := Real.sqrt (r.s i) • r.a i
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ i,
      (∫ x, squareCap 1 (v i x)*(r.a i x)^2 ∂weighted (I i).ρ) ≤
        25*L^2*(∫ x in {x | L < |v i x|}, (r.a i x)^2 ∂weighted (I i).ρ)+e i := by
  let v i := Real.sqrt (r.s i) • r.a i
  let τ i := weighted (I i).ρ
  let a := r.a
  let b := r.b
  let ψ i := smoothSquareCap L ∘ v i
  let G i := averageSmoothSquareCap L ∘ v i
  let S i := {x | L < |v i x|}
  let B i (f : Amb (I i).dim → ℝ) := ∫ x, f x*a i x^2 ∂τ i
  let W i := ∫ x, ψ i x*‖gradS (v i) x‖^2 ∂round (I i).dim
  let R i := ∫ x, G i x*a i x*(a i x-b i x) ∂τ i
  let E i := max 0 (B i (ψ i)-2*W i)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have ha (i : ℕ) := (r.smooth i).2.1
  have hb (i : ℕ) := (r.smooth i).2.2.1
  have hv (i : ℕ) : ContDiff ℝ ∞ (v i) := (ha i).const_smul (Real.sqrt (r.s i))
  have hψ (i : ℕ) : ContDiff ℝ ∞ (ψ i) := (smoothSquareCap_smooth L).comp (hv i)
  have hG (i : ℕ) : ContDiff ℝ ∞ (G i) := (averageSmoothSquareCap_smooth hL₀).comp (hv i)
  have hEL : Tendsto E atTop (𝓝 0) := commonPotential_smooth_cap_test I hC r hL₀
  have hRL : Tendsto (fun i => |R i|) atTop (𝓝 0) := by
    have hLim : Tendsto (fun i => (4*L^2)*Real.sqrt (massSq (τ i) (a i-b i))) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero,mul_zero] using ((commonPotential_mass_difference_tendsto I r).sqrt.const_mul (4*L^2))
    apply squeeze_zero (fun _ => abs_nonneg _) _ hLim
    intro i
    exact potential_scalar_mass_error_le (I i).pair (ha i) (hb i) (hG i) (by positivity)
      (fun x _ => (abs_of_nonneg (averageSmoothSquareCap_bounds hL₀ (v i x)).1).trans_le
        (averageSmoothSquareCap_bounds hL₀ (v i x)).2) (r.unit_mass i)
  let e i := 3*E i+6*|R i|
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (hEL.const_mul (3:ℝ)).add (hRL.const_mul (6:ℝ))
  refine ⟨e,he,fun i => ?_⟩
  have hn₀ : 0 < (I i).dim := Nat.lt_of_lt_of_le (by decide) (I i).dim_ge
  have hP : W i = ∫ x, G i x*a i x*b i x ∂τ i :=
    potential_primitive_green (smoothSquarePrimitive_smooth L)
      (fun x => (smoothSquarePrimitive_hasDerivAt L x).deriv) (smoothSquarePrimitive_eq L)
      hn₀ (I i).pair (r.scale_pos i) (ha i) (fun x hx => (r.chain i x hx).2.1)
  have hQ : B i (G i) = W i+R i := by
    rw [hP]
    have hi : Integrable (fun x => G i x*a i x*b i x) (τ i) :=
      (I i).pair.2.2.1.integrable (((hG i).continuous.mul (ha i).continuous).mul (hb i).continuous)
    have hj : Integrable (fun x => G i x*a i x*(a i x-b i x)) (τ i) :=
      (I i).pair.2.2.1.integrable (((hG i).continuous.mul (ha i).continuous).mul
        ((ha i).continuous.sub (hb i).continuous))
    unfold B R
    rw [← integral_add hi hj]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have hA := (I i).pair.2.2.1
  have hS : MeasurableSet (S i) := measurableSet_lt measurable_const ((hv i).continuous.abs.measurable)
  have hi : Integrable (fun x => ψ i x*a i x^2) (τ i) :=
    hA.integrable ((hψ i).continuous.mul ((ha i).continuous.pow 2))
  have hj : Integrable (fun x => G i x*a i x^2) (τ i) :=
    hA.integrable ((hG i).continuous.mul ((ha i).continuous.pow 2))
  have hTail : Integrable ((S i).indicator (fun x => a i x^2)) (τ i) :=
    (hA.integrable ((ha i).continuous.pow 2)).indicator hS
  have hF : Integrable (fun x => squareCap 1 (v i x)*a i x^2) (τ i) := by
    have hC' : Continuous (fun x => squareCap 1 (v i x)) := ((hv i).continuous.pow 2).min continuous_const
    exact hA.integrable (hC'.mul ((ha i).continuous.pow 2))
  have hInt : (∫ x, squareCap 1 (v i x)*a i x^2 ∂τ i) ≤
      3*(B i (ψ i)-2*B i (G i)) + 25*L^2*(∫ x in S i, a i x^2 ∂τ i) := by
    have hMain : Integrable (fun x => 3*(ψ i x*a i x^2-2*(G i x*a i x^2))) (τ i) :=
      (hi.sub (hj.const_mul _)).const_mul _
    have hFull := hMain.add (hTail.const_mul (25*L^2))
    have hBound := integral_mono hF hFull (fun x => ?_)
    swap
    have h := mul_le_mul_of_nonneg_right (smooth_cap_one_le_amplitude_tail (x := v i x) hL)
      (sq_nonneg (a i x))
    change squareCap 1 (v i x)*a i x^2 ≤
      3*(ψ i x*a i x^2-2*(G i x*a i x^2))+(25*L^2)*(S i).indicator (fun x => a i x^2) x
    apply h.trans_eq
    by_cases hx : x ∈ S i
    · rw [ite_eq_left (show L < |v i x| from hx),Set.indicator_of_mem hx]
      change _ = 3*(smoothSquareCap L (v i x)*a i x^2-
         2*(averageSmoothSquareCap L (v i x)*a i x^2))+(25*L^2)*(a i x^2)
      ring
    · rw [ite_eq_right (show ¬ L < |v i x| from hx),Set.indicator_of_notMem hx]
      change _ = 3*(smoothSquareCap L (v i x)*a i x^2-
         2*(averageSmoothSquareCap L (v i x)*a i x^2))+(25*L^2)*0
      ring
    change _ ≤ ∫ x, 3*(ψ i x*a i x^2-2*(G i x*a i x^2)) +
      (25*L^2)*(S i).indicator (fun x => a i x^2) x ∂τ i at hBound
    rw [integral_add hMain (hTail.const_mul (25*L^2)),integral_const_mul,integral_const_mul,
      integral_sub hi (hj.const_mul _),integral_const_mul,integral_indicator hS] at hBound
    exact hBound
  refine hInt.trans ?_
  rw [hQ]
  have hE := le_max_right (0:ℝ) (B i (ψ i)-2*W i)
  have hR := neg_le_abs (R i)
  change _ ≤ _ + (3*E i+6*|R i|)
  linarith only [hE,hR]

end YauGap.Selection
