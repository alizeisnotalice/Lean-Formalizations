module

public import Gap.Moving.RoundTransition
public import Gap.Moving.DyadicHeatSchedule

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace YauGap.Moving

open YauGap.Heat

/-- First-exit Gaussian domination for the actual scalar heat kernel. The
hypotheses describe the one-step displacement law, the remaining-time
supremum, and the vanishing terminal contribution separately. -/
theorem dyadic_heat_gaussian_exit {n : ℕ} (hn : 0 < n) {σ : Measure (Amb n)} [IsFiniteMeasure σ]
    (hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n) {g : Amb n → ℝ} (hg : Measurable g)
    {D B s t C A : ℝ} (hD : 0 < D) (hB : 16*D ≤ B) (hs : 0 < s) (hst : s ≤ t)
    (hA : 0 ≤ A) (hΛ : 8 ≤ B^2*t/(2048*D*s))
    (hTail : ∀ y, ‖y‖ = Real.sqrt n → ∀ h ∈ Ioc 0 t, ∀ b, 2*(D/t)*h ≤ b →
      (∫ z in {z | b < |g z-g y|}, kernel n h y z ∂round n) ≤
        2*Real.exp (-(b^2*t/(16*D*h))))
    (hF : ∀ k y, ‖y‖ = Real.sqrt n → measureHeat σ (dyadicHeatTime s k) y ≤ A*(2 : ℝ)^k)
    {R : ℕ → ℝ} (hR : ∀ k, 0 ≤ R k) (hRlim : Tendsto R atTop (𝓝 0))
    (hEnd : ∀ k y, ‖y‖ = Real.sqrt n → C+dyadicLevelBuffer B k ≤ g y →
      measureHeat σ (dyadicHeatTime s k) y ≤ R k)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hxB : C+B ≤ g x) :
    measureHeat σ s x ≤ 8*A*Real.exp (-(B^2*t/(2048*D*s))) := by
  let Λ := B^2*t/(2048*D*s)
  let d := dyadicHeatTime s
  let h := fun k => d (k+1)
  let b := fun k => C+dyadicLevelBuffer B k
  let M := fun k => A*(2 : ℝ)^k
  let P := fun k => 2*Real.exp (-(Λ*(49/32 : ℝ)^k))
  have hd (k : ℕ) : 0 < d k := dyadicHeatTime_positive hs k
  have hh (k : ℕ) : 0 < h k := hd (k+1)
  have hU (k : ℕ) : h k ≤ t := by
    have he : 1 ≤ (2 : ℝ)^(k+1) := one_le_pow₀ (by norm_num)
    exact (div_le_self hs.le he).trans hst
  have hBd (k : ℕ) : b k-b (k+1) = dyadicLevelBuffer B k-dyadicLevelBuffer B (k+1) := by
    dsimp [b]
    ring
  have hTail' (k : ℕ) (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :
      (∫ z in {z | b k-b (k+1) < |g z-g y|}, kernel n (h k) y z ∂round n) ≤ P k := by
    rw [hBd]
    have h := hTail y hy (h k) ⟨hh k,hU k⟩ _ (dyadicLevelBuffer_drift hD.le hs hst hB k)
    rw [dyadicLevelBuffer_exponent hD hs k] at h
    exact h
  have hX : b 0 ≤ g x := by simpa [b,dyadicLevelBuffer] using hxB
  have hAll (N : ℕ) : measureHeat σ s x ≤ 8*A*Real.exp (-Λ)+R N := by
    have hF' := measureHeat_first_exit_finite hn hσ hg (hR N) hd hh
      (dyadicHeatTime_split s) (M := M) (P := P) (b := b)
      (fun k => mul_nonneg hA (by positivity)) (fun k => by dsimp [P]; positivity)
      hF hTail' (hEnd N) x hx hX
    have hd₀ : d 0 = s := by simp [d,dyadicHeatTime]
    rw [hd₀] at hF'
    apply hF'.trans
    have heq : (∑ k ∈ Finset.range N, M (k+1)*P k) =
        A*(∑ k ∈ Finset.range N, (2 : ℝ)^(k+1)*(2*Real.exp (-(Λ*(49/32 : ℝ)^k)))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by dsimp [M,P]; ring
    rw [heq]
    have hsum := mul_le_mul_of_nonneg_left (dyadic_gaussian_sum hΛ N) hA
    exact add_le_add (hsum.trans_eq (by ring)) le_rfl
  have hlim := tendsto_const_nhds (x := 8*A*Real.exp (-Λ)) |>.add hRlim
  simpa only [add_zero] using le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hAll

end YauGap.Moving
