module

public import Gap.Endpoint.ResidualNormalDefect

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection
open scoped ContDiff ENNReal

/-- A localized bare phase multiplies the original physical normal
defect only on its active band. Both values use the same stress
complement, hence the same positive defect density. -/
theorem local_normal_defect_multiplier {n : ℕ} (hn : 0 < n)
    {ρ f m ξ : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    {B : ℝ} (hf : MemLp (ρ*f) 2 (round n))
    (hξ : AEStronglyMeasurable ξ (round n)) (hξB : ∀ᵐ x ∂round n, |ξ x| ≤ B)
    (S : Set (Amb n)) (hS : MeasurableSet S)
    (hVal : ∀ᵐ x ∂round n, m x=ξ x*f x)
    (hSupp : ∀ᵐ x ∂round n, x ∉ S → ξ x=0) :
    normalDefect ρ A m ≤ B^2*(∫ x in S,(ρ x*f x)^2*(1-hsSq (complement A x)) ∂round n) := by
  let μ := round n
  let D x := 1-hsSq (complement A x)
  let J x := (ρ x*f x)^2*D x
  let U x := (ρ x*m x)^2*D x
  have hD : Continuous D :=
    continuous_const.sub (((tensorCoordinatesCLM n).continuous.comp
      (continuous_proj.sub h.2.1.continuous)).norm.pow 2)
  have hDb : ∀ᵐ x ∂μ, D x ∈ Icc 0 1 :=
    (round_support n).mono fun x hx => ⟨sub_nonneg.mpr
      (complement_hsSq_le_one hn hx (h.2.2.2 x hx).2.1),sub_le_self _ (sq_nonneg _)⟩
  have hDNorm : ∀ᵐ x ∂μ, ‖D x‖ ≤ 1 := hDb.mono fun x hx => by
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2
  have hJ : Integrable J μ := hf.integrable_sq.mul_bdd hD.aestronglyMeasurable hDNorm
  have hMi : MemLp (fun x => ξ x*(ρ x*f x)) 2 μ :=
    memLp_round_bdd_smul hξ hf hξB
  have hU : Integrable U μ :=
    (hMi.integrable_sq.mul_bdd hD.aestronglyMeasurable hDNorm).congr
      (hVal.mono fun x hx => by unfold U; rw [hx]; ring)
  have hEq : (∫ x,U x ∂μ) = ∫ x in S,U x ∂μ := by
    rw [← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards [hVal,hSupp] with x hx hy
    by_cases hA : x ∈ S
    · rw [Set.indicator_of_mem hA]
    · rw [Set.indicator_of_notMem hA]
      unfold U
      rw [hx,hy hA]
      ring
  unfold normalDefect
  change (∫ x,U x ∂μ) ≤ B^2*(∫ x in S,J x ∂μ)
  rw [hEq,← integral_const_mul]
  apply integral_mono_ae hU.restrict (hJ.const_mul _).restrict
  filter_upwards [ae_restrict_of_ae (s := S) hVal,ae_restrict_of_ae (s := S) hDb,
    ae_restrict_of_ae (s := S) hξB] with x hx hy hz
  have hPow := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at hPow
  unfold U J
  rw [hx,show (ρ x*(ξ x*f x))^2*D x=(ξ x)^2*((ρ x*f x)^2*D x) by ring]
  exact mul_le_mul_of_nonneg_right hPow (mul_nonneg (sq_nonneg _) hy.1)

end YauGap.Endpoint
