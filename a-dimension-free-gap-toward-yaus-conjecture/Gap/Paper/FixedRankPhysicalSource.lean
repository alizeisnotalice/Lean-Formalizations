module
public import Gap.Paper.FixedRankTangentDual
public import Gap.Paper.FixedRankBorelM15

@[expose] public noncomputable section
namespace YauGap.Selection
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace
open YauGap.Geometry YauGap.Moving
set_option maxHeartbeats 3000000
variable {n rank : ℕ}

/-- An arbitrary measurable family of intrinsic supported tangent distributions
has an exact ambient Lie-graph representation, without a smooth-load
assumption. Values at times outside the original time range are zero. -/
theorem exists_fixedRankPhysicalSource (hn : 0 < n)
    (V : MovingHeatLevel n) {B T h : ℝ} (hT : T ≤ 1) (hh : 0 < h) (hh₁ : h ≤ 1)
    (F : ℝ → SmoothTangentFixedRank n rank →ₗ[ℝ] ℝ) (N : ℝ → ℝ)
    (hN : ∀ r, Real.exp r ≤ T → 0 ≤ N r)
    (hBound : ∀ r, Real.exp r ≤ T → ∀ W, |F r W| ≤ N r * fixedRankCovariantHOne (h*Real.exp r) W.val)
    (hSupport : ∀ r, Real.exp r ≤ T → ∀ W : SmoothTangentFixedRank n rank,
      (∀ x ∈ {x | ‖x‖ = Real.sqrt n ∧ |V.level (Real.exp r) x| ≤ B},
        W.val =ᶠ[𝓝[sphere (0 : Amb n) (Real.sqrt n)] x] 0) → F r W = 0)
    (hMeas : ∀ W : SmoothTangentFixedRank n rank, Measurable (fun r => F r W)) :
    let L r := h*Real.exp r
    ∃ Y : (r : ℝ) → fixedRankSobolevSpace n rank (L r),
      (∀ r, Real.exp r ≤ T →
        FixedRankDistributionSupported (Y r) {x | ‖x‖ = Real.sqrt n ∧ |V.level (Real.exp r) x| ≤ B}) ∧
      (∀ r, Real.exp r ≤ T → ‖Y r‖ ≤ N r) ∧
      (∀ W : SmoothFixedRankFields n rank, Measurable
        (fun r => ⟪Y r,fixedRankSobolevJet n rank (L r) W⟫_ℝ)) ∧
      (∀ r, Real.exp r ≤ T → ∀ W : SmoothTangentFixedRank n rank,
        ⟪Y r,fixedRankSobolevJet n rank (L r) (tangentFixedRankForget n rank W)⟫_ℝ = F r W) ∧
      ∀ r (W : SmoothFixedRankFields n rank),
        ⟪Y r,fixedRankSobolevJet n rank (L r) W⟫_ℝ =
          if Real.exp r ≤ T then F r (smoothFixedRankTangentProject hn W) else 0 := by
  intro L
  have hExists (r : ℝ) : ∃ Y : fixedRankSobolevSpace n rank (L r),
      (Real.exp r ≤ T → FixedRankDistributionSupported Y
        {x | ‖x‖ = Real.sqrt n ∧ |V.level (Real.exp r) x| ≤ B}) ∧
      (Real.exp r ≤ T → ‖Y‖ ≤ N r) ∧
      (Real.exp r ≤ T → ∀ W : SmoothTangentFixedRank n rank,
        ⟪Y,fixedRankSobolevJet n rank (L r) (tangentFixedRankForget n rank W)⟫_ℝ = F r W) ∧
      ∀ W : SmoothFixedRankFields n rank,
        ⟪Y,fixedRankSobolevJet n rank (L r) W⟫_ℝ =
          if Real.exp r ≤ T then F r (smoothFixedRankTangentProject hn W) else 0 := by
    by_cases hr : Real.exp r ≤ T
    · have hL : 0 < L r := mul_pos hh (Real.exp_pos _)
      have hL₁ : L r ≤ 1 :=
        (mul_le_of_le_one_left (Real.exp_nonneg _) hh₁).trans (hr.trans hT)
      obtain ⟨Y,hY,hS,hP,hA⟩ := exists_fixedRankTangentDistribution_supported hn hL hL₁
        (F r) (hN r hr) (hBound r hr) (hSupport r hr)
      exact ⟨Y,fun _ => hS,fun _ => hY,fun _ => hP,fun W => by rw [if_pos hr]; exact hA W⟩
    · exact ⟨0,fun h₀ => False.elim (hr h₀),fun h₀ => False.elim (hr h₀),
      fun h₀ => False.elim (hr h₀),fun W => by simp only [if_neg hr,inner_zero_left]⟩
  choose Y hS hCost hP hA using hExists
  refine ⟨Y,hS,hCost,?_,hP,hA⟩
  intro W
  have hSet : MeasurableSet {r : ℝ | Real.exp r ≤ T} :=
    measurableSet_le Real.measurable_exp measurable_const
  have hEq : (fun r => ⟪Y r,fixedRankSobolevJet n rank (L r) W⟫_ℝ) =
      (fun r => if Real.exp r ≤ T then F r (smoothFixedRankTangentProject hn W) else 0) := funext fun r => hA r W
  rw [hEq]
  exact (hMeas (smoothFixedRankTangentProject hn W)).ite hSet measurable_const

end YauGap.Selection
