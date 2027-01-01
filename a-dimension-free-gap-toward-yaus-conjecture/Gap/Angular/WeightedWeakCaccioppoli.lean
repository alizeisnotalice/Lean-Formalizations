module

public import Gap.Angular.WeakGraphCaccioppoli

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The second test in (W15), on the weighted graph of the actual
(X=-s
ho^{-1}Delta) and a bounded physical H¹ multiplier. -/
theorem round_caccioppoli_weighted_bounded_graph (hn : 0 < n)
    (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (q : RoundDomain n) {s Q C : ℝ} (hs : 0 < s) (hQ : 0 ≤ Q) (hC : 0 ≤ C)
    (hq : ∀ᵐ x ∂weighted ρ, |weightedH2Value p q x| ≤ Q)
    (hX : ∀ᵐ x ∂weighted ρ, |weightedH2X p h.1.continuous s q x| ≤ C)
    {η : Amb n → ℝ} {dη : Amb n → Amb n} (hη : VolumeHOne η dη)
    {N : ℝ} (hN : 0 ≤ N) (hNb : ∀ᵐ x ∂round n, |η x| ≤ N) :
    (∫ x, (η x)^2*‖roundH2Gradient q x‖^2 ∂round n) ≤
      (2*C*Q/s)*(∫ x, (η x)^2 ∂weighted ρ) +
        4*(∫ x, (roundH2Value q x)^2*‖dη x‖^2 ∂round n) := by
  let μ := round n
  let τ := weighted ρ
  let U := roundH2Value q
  let D := roundH2D n q
  let X := weightedH2X p h.1.continuous s q
  have hab : μ ≪ τ := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hV : weightedH2Value p q =ᵐ[μ] U := hab (p.volumeToWeighted_ae U)
  have hUb : ∀ᵐ x ∂μ, |U x| ≤ Q := by
    filter_upwards [hV,hab hq] with x hx hy
    simpa only [hx] using hy
  have hPoint : ∀ᵐ x ∂μ, s*(D x*U x*(η x)^2) ≤ ρ x*((C*Q)*(η x)^2) := by
    filter_upwards [hUb,hab hX,weightedH2X_ae_round p h.1.continuous s q,round_support n] with x hu hx hxe hS
    have hρ := (h.2.2.2 x hS).1
    have hAbs : ρ x*(X x*U x) ≤ ρ x*(C*Q) := by
      refine mul_le_mul_of_nonneg_left ?_ hρ.le
      refine ((le_abs_self _).trans_eq (abs_mul _ _)).trans ?_
      exact mul_le_mul hx hu (abs_nonneg _) hC
    calc
      _ = (ρ x*(X x*U x))*(η x)^2 := by
        rw [show X x = (s/ρ x)*D x from hxe]
        field_simp [hρ.ne']
      _ ≤ (ρ x*(C*Q))*(η x)^2 := mul_le_mul_of_nonneg_right hAbs (sq_nonneg _)
      _ = _ := by ring
  have hInt₀ : Integrable (fun x ↦ D x*U x*(η x)^2) μ := by
    have hDU := (Lp.memLp D).integrable_mul (Lp.memLp U)
    have hB : ∀ᵐ x ∂μ, ‖(η x)^2‖ ≤ N^2 := hNb.mono fun x hx ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs (η x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    exact hDU.mul_bdd (hη.1.aestronglyMeasurable.pow 2) hB
  have hInt₁ : Integrable (fun x ↦ ρ x*((C*Q)*(η x)^2)) μ := by
    obtain ⟨B,hB⟩ := norm_ae_bounded_round (round_support n) h.1.continuous.continuousOn
    exact (hη.1.integrable_sq.const_mul _).bdd_mul h.1.continuous.aestronglyMeasurable hB
  have hFirst := integral_mono_ae (hInt₀.const_mul s) hInt₁ hPoint
  rw [integral_const_mul,← weighted_integral_eq_mul h] at hFirst
  have hFirst' : s*(∫ x,D x*U x*(η x)^2 ∂μ) ≤
      (C*Q)*(∫ x,(η x)^2 ∂τ) := by
    simpa only [integral_const_mul] using hFirst
  have he := (le_div_iff₀ hs).mpr ((mul_comm _ s).trans_le hFirst')
  refine (round_caccioppoli_bounded_graph hn q hη hQ hN hUb hNb).trans (add_le_add_left ?_ _)
  calc
    _ ≤ 2*(((C*Q)*(∫ x,(η x)^2 ∂τ))/s) := mul_le_mul_of_nonneg_left he (by norm_num)
    _ = _ := by ring

end YauGap.Geometry
