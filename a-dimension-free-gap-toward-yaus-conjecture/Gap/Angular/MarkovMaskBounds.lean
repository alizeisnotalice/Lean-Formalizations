module

public import Gap.Angular.ClippingGraphNorm
public import Gap.Angular.MaskResponse

open MeasureTheory Filter
open scoped ENNReal ContDiff

@[expose] public section

namespace YauGap.Selection

open YauGap.Endpoint YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem lp_finset_sum_ae {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (J : Finset ι) (f : ι → Lp ℝ 2 μ) :
    (∑ i ∈ J, f i : Lp ℝ 2 μ) =ᵐ[μ] fun x ↦ ∑ i ∈ J, f i x := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 μ
  | insert i J hi hJ =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ J, f j),hJ] with x hx hy
    simpa only [Finset.sum_insert hi,Pi.add_apply,hy] using hx

theorem weightedPhysicalResolvent_iterate_abs_le (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) (k : ℕ) (f : Lp ℝ 2 (weighted ρ)) :
    let P := weightedPhysicalResolvent hn p h.1.continuous hs
    ∀ᵐ x ∂weighted ρ, |P^[k] f x| ≤ P^[k] (absoluteWeighted f) x := by
  dsimp only
  let P := weightedPhysicalResolvent hn p h.1.continuous hs
  induction k with
  | zero =>
    simpa only [Function.iterate_zero,id_eq] using (absoluteWeighted_ae f).mono fun _ hx ↦ hx.ge
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    apply (weightedPhysicalResolvent_abs_le hn p h hs (P^[k] f)).mp
    have hk : ∀ᵐ x ∂weighted ρ, absoluteWeighted (P^[k] f) x ≤ P^[k] (absoluteWeighted f) x := by
      filter_upwards [ih,absoluteWeighted_ae (P^[k] f)] with x hx hy
      rwa [hy]
    exact (weightedPhysicalResolvent_mono_ae hn p h hs hk).mono fun _ h₂ h₁ ↦ h₁.trans h₂

/-- Markov contraction of the finite sum of absolute values of a list of
inputs. The bound is pointwise almost everywhere for the weighted resolvent
and uniform in the finite list. -/
theorem weightedPhysicalResolvent_iterate_sum_abs_le (hn : 0 < n)
    (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s)
    {ι : Type*} (J : Finset ι) (f : ι → Lp ℝ 2 (weighted ρ)) (k : ℕ) {C : ℝ}
    (hC : ∀ᵐ x ∂weighted ρ, (∑ i ∈ J, |f i x|) ≤ C) :
    let P := weightedPhysicalResolvent hn p h.1.continuous hs
    ∀ᵐ x ∂weighted ρ, (∑ i ∈ J, |P^[k] (f i) x|) ≤ C := by
  dsimp only
  classical
  let P := weightedPhysicalResolvent hn p h.1.continuous hs
  have := h.2.2.1.1
  let c := Lp.const 2 (weighted ρ) C
  let g := fun i ↦ absoluteWeighted (f i)
  let a := ∑ i ∈ J, g i
  have hg : ∀ᵐ x ∂weighted ρ, ∀ i ∈ J, g i x = |f i x| :=
    (ae_ball_iff J.finite_toSet.countable).mpr (fun i _ ↦ absoluteWeighted_ae (f i))
  have ha : ∀ᵐ x ∂weighted ρ, a x ≤ c x := by
    filter_upwards [hC,hg,lp_finset_sum_ae J g,Lp.coeFn_const 2 (weighted ρ) C] with x hx hAbs hSum hc
    change a x ≤ c x
    rw [hSum,hc]
    rwa [Finset.sum_congr rfl hAbs]
  have hFix : P c = c := by
    have hC : c = C • lpOne (weighted ρ) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_const 2 (weighted ρ) C,Lp.coeFn_smul C (lpOne (weighted ρ)),
        lpOne_ae (weighted ρ)] with x hx hy hz
      simp only [c,hx,hy,Pi.smul_apply,hz,smul_eq_mul,mul_one,Function.const_apply]
    rw [hC,map_smul,weighted_resolvent_one hn h p hs]
  have hUpper : ∀ᵐ x ∂weighted ρ, P^[k] a x ≤ c x := by
    induction k with
    | zero => exact ha
    | succ k ih =>
      rw [Function.iterate_succ_apply',← hFix]
      exact weightedPhysicalResolvent_mono_ae hn p h hs ih
  let T : Lp ℝ 2 (weighted ρ) →L[ℝ] Lp ℝ 2 (weighted ρ) := P ^ k
  have hT (v : Lp ℝ 2 (weighted ρ)) : T v = P^[k] v :=
    pow_apply_eq_iterate P k v
  have hTA : P^[k] a = ∑ i ∈ J, P^[k] (g i) := by
    simp only [← hT,a,map_sum]
  have hEach : ∀ᵐ x ∂weighted ρ, ∀ i ∈ J, |P^[k] (f i) x| ≤ P^[k] (g i) x :=
    (ae_ball_iff J.finite_toSet.countable).mpr (fun i _ ↦ weightedPhysicalResolvent_iterate_abs_le hn p h hs k (f i))
  rw [hTA] at hUpper
  filter_upwards [hUpper,hEach,lp_finset_sum_ae J (fun i ↦ P^[k] (g i)),
    Lp.coeFn_const 2 (weighted ρ) C] with x hx H hSum hc
  rw [hSum,hc] at hx
  exact (Finset.sum_le_sum H).trans hx

end YauGap.Selection
