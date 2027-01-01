module

public import Gap.Moving.ActualMovingScore
public import Gap.Moving.ScaleActivation
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped Topology InnerProductSpace ContDiff NNReal

namespace YauGap.Moving

open YauGap.Geometry YauGap.Heat YauGap.Selection.Compact

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem intrinsicHeatFlow_injective (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (t : ℝ≥0) : Function.Injective (intrinsicHeatFlow hn p h t) := by
  intro f g he
  let b := (intrinsicCompact hn p h).spectralBasis
  apply b.repr.injective
  apply lp.ext
  funext i
  have hx := congrArg (fun u => b.repr u i) he
  change b.repr (intrinsicHeatFlow hn p h t f) i = b.repr (intrinsicHeatFlow hn p h t g) i at hx
  rw [intrinsicHeatFlow_repr, intrinsicHeatFlow_repr] at hx
  exact mul_left_cancel₀ (Real.exp_pos _).ne' hx

theorem intrinsicEulerStep_injective (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {η : ℝ} (hη : 0 < η) : Function.Injective (intrinsicEulerStep hn p h hη) :=
  (weightedH2Value_injective hn p h).comp (intrinsicEulerShift hn p h hη).symm.injective

theorem actualMovingDensity_positive (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) (hM : 0 ≤ M) (u q : RoundDomain n)
    (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    0 < actualMovingDensity hn p h hε b u q t x := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let τ := weighted ρ
  let C := auxiliaryCorrectionCoeff ε
  let f := |weightedH2Value p q|
  let G := intrinsicAuxiliaryGraph hn p h (pow_pos hε 2) f t
  let V := weightedH2Value p G
  let W := obstacleWeight b (weightedH2Value p u)
  let R := auxiliaryQuartic C t p G
  have hf : 0 ≤ f := abs_nonneg _
  have hfM : ∀ᵐ y ∂τ, f y ≤ M := by
    filter_upwards [Lp.coeFn_abs (weightedH2Value p q),hq] with y hfy hqy
    exact hfy.trans_le hqy
  have hG := intrinsicAuxiliaryGraph_bounded hn p h (pow_pos hε 2) hf hfM t
  have huM : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p h hs hε.le hu,hq] with y huy hqy
    exact huy.trans ((le_abs_self _).trans hqy)
  have hC : 0 < C := by unfold C auxiliaryCorrectionCoeff; positivity
  have hWi := obstacleWeight_integrable p h u b M huM
  have hRi := (obstacleWeight_integrable p h G 0 M
    (hG.mono fun _ hy => hy.2)).const_mul (C*t^4)
  have hi : Integrable (fun y => kernel n t x y * (W+R) y) τ :=
    integrable_stressHeatApply hn ht h.2.2.1.2.1 (hWi.add hRi)
  have hpos : ∀ᵐ y ∂τ, 0 ≤ kernel n t x y * (W+R) y := by
    filter_upwards [h.2.2.1.2.1] with y hy
    exact mul_nonneg (kernel_positive hn ht hx hy).le
      (add_nonneg (obstacleWeight_nonneg _ _ _)
        (mul_nonneg (mul_nonneg hC.le (pow_nonneg ht.le _)) (obstacleWeight_nonneg _ _ _)))
  change 0 < ∫ y, kernel n t x y * (W+R) y ∂τ
  apply lt_of_le_of_ne (integral_nonneg_of_ae hpos)
  intro hzero
  have hz := (integral_eq_zero_iff_of_nonneg_ae hpos hi).mp hzero.symm
  have hV₀ : V = 0 := by
    apply Lp.ext
    filter_upwards [hz,hG,h.2.2.1.2.1,Lp.coeFn_zero ℝ 2 τ] with y hy hGy hsphere h₀
    have hSum := (mul_eq_zero.mp hy).resolve_left (kernel_positive hn ht hx hsphere).ne'
    have hR₀ : R y = 0 := le_antisymm
      ((le_add_of_nonneg_left (obstacleWeight_nonneg b (weightedH2Value p u) y)).trans_eq hSum)
      (mul_nonneg (mul_nonneg hC.le (pow_nonneg ht.le _)) (obstacleWeight_nonneg _ _ _))
    change C*t^4 * (max (V y-0) 0)^4 = 0 at hR₀
    rw [sub_zero,max_eq_left hGy.1] at hR₀
    have hpower := (mul_eq_zero.mp hR₀).resolve_left (mul_pos hC (pow_pos ht _)).ne'
    have hev : V y = 0 := by by_contra hne; exact pow_ne_zero 4 hne hpower
    exact hev.trans h₀.symm
  have hV : V = intrinsicHeatFlow hn p h (ε^2-2*t).toNNReal
      (intrinsicEulerStep hn p h (pow_pos hε 2) f) := intrinsicAuxiliaryGraph_value hn p h _ f t
  rw [hV, ← (intrinsicHeatFlow hn p h _).map_zero,
    (intrinsicHeatFlow_injective hn p h _).eq_iff, ← (intrinsicEulerStep hn p h (pow_pos hε 2)).map_zero,
    (intrinsicEulerStep_injective hn p h (pow_pos hε 2)).eq_iff] at hV₀
  apply hq₀
  apply Lp.ext
  filter_upwards [Lp.coeFn_abs (weightedH2Value p q),Lp.coeFn_zero ℝ 2 τ] with y hy hz
  have he : f y = 0 := hV₀ ▸ hz
  exact (abs_eq_zero.mp (hy.symm.trans he)).trans hz.symm

theorem density_rpow_mono {a b : ℝ} (ha : 0 < a) {H : ℝ → ℝ}
    (h : ∀ r ∈ Icc a b, DifferentiableAt ℝ H r ∧ -(5/8)*H r/r ≤ deriv H r) :
    MonotoneOn (fun r => r ^ (5/8 : ℝ) * H r) (Icc a b) := by
  let F := fun r => r ^ (5/8 : ℝ) * H r
  have hF (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivAt F (r ^ (5/8 : ℝ) * (deriv H r + (5/8)*H r/r)) r := by
    have hpos := ha.trans_le hr.1
    have hpow := Real.hasDerivAt_rpow_const (p := (5/8 : ℝ)) (Or.inl hpos.ne')
    have hd := hpow.mul (h r hr).1.hasDerivAt
    rw [Real.rpow_sub_one hpos.ne'] at hd
    convert hd using 1
    ring
  have hInterior : interior (Icc a b) ⊆ Icc a b := interior_subset
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun r hr => (hF r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hF r (hInterior hr)).differentiableAt.differentiableWithinAt)
  intro r hr
  rw [(hF r (hInterior hr)).deriv]
  have hp : 0 ≤ r ^ (5/8 : ℝ) := Real.rpow_nonneg (ha.trans_le (hInterior hr).1).le _
  apply mul_nonneg hp
  apply neg_le_iff_add_nonneg.mp
  simpa only [neg_mul, neg_div] using (h r (hInterior hr)).2

theorem density_rpow_growth {t l : ℝ} (ht : 0 < t) (htl : t ≤ l) {H : ℝ → ℝ}
    (h : ∀ r ∈ Icc t l, DifferentiableAt ℝ H r ∧ -(5/8)*H r/r ≤ deriv H r) :
    (l/t) ^ (3/8 : ℝ) * (t * H t) ≤ l * H l := by
  have hl := ht.trans_le htl
  have hmono := density_rpow_mono ht h (left_mem_Icc.mpr htl) (right_mem_Icc.mpr htl) htl
  have hmul := mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hl.le (3/8 : ℝ))
  have hT : l^(3/8 : ℝ) * (t^(5/8 : ℝ)*H t) = (l/t)^(3/8 : ℝ)*(t*H t) := by
    rw [Real.div_rpow hl.le ht.le]
    have he : t^(5/8 : ℝ) = t/t^(3/8 : ℝ) := by
      have he := Real.rpow_sub ht (1 : ℝ) (3/8 : ℝ)
      norm_num [Real.rpow_one] at he
      exact he
    rw [he]
    field_simp
  have hL : l^(3/8 : ℝ) * (l^(5/8 : ℝ)*H l) = l*H l := by
    rw [← mul_assoc, ← Real.rpow_add hl]
    norm_num
  rwa [hT,hL] at hmul

end YauGap.Moving
