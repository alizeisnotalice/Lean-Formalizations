module

public import Gap.Selection.CommonMovingHeatLevel
public import Gap.Selection.RankThreeDistributionLocalized

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Endpoint

/-- Endpoint heat transfer for the actual common logarithmic moving level.
The physical sources may have been assembled from any finite positive list. -/
theorem actual_common_mellin_endpoint_dual :
    ∃ A₀ a₀ : ℝ, 0 < A₀ ∧ 0 < a₀ ∧
      ∀ {n : ℕ} (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
        {s : ℝ} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
        (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
        {t L z : ℝ} (ht : 0 < t) (hL : 0 < L), 2*(t+L) ≤ S.U → L ≤ z*t →
      ∀ (B : ℝ) (j : ℤ) (Y Z : rankThreeSobolevSpace n t),
      RankThreeDistributionSupported Y {x | ‖x‖ = Real.sqrt n ∧
        |Real.log (S.scale t x)-Real.log s-(j:ℝ)*Real.log 2| ≤ B} →
      RankThreeDistributionSupported Z {x | ‖x‖ = Real.sqrt n ∧ |Real.log (S.scale t x)-Real.log s| ≤ B} →
      |⟪Y,rankThreeDistributionPrimitive hn ht hL.le Z⟫_ℝ| ≤
        A₀*(1+z)*Real.exp (-a₀*(max 0 (|(j:ℝ)| *Real.log 2-(2*(max 0 B+4)+2)-144*Real.log (1+z)))^2)*‖Y‖*‖Z‖ := by
  obtain ⟨A₀,a₀,hA₀,ha₀,hW12⟩ := rankThreeDistributionPrimitive_moving_level_bound
  refine ⟨A₀,a₀,hA₀,ha₀,?_⟩
  intro n hn ρ A s p h ι S hs t L z ht hL hTU hLz B j Y Z hY hZ
  let V := commonMovingHeatLevel S hs
  have hW := hW12 n hn V t ht L hL hTU B ((j:ℝ)*Real.log 2) t ht Y Z hY hZ
  dsimp only at hW
  have hz : L/t ≤ z := (div_le_iff₀ ht).mpr hLz
  have hz₀ : 0 ≤ z := (div_nonneg hL.le ht.le).trans hz
  have hLt : 0 < (t+L)/t := div_pos (add_pos ht hL) ht
  have hZt : 0 < 1+z := by positivity
  have hl : Real.log ((t+L)/t) ≤ Real.log (1+z) := by
    apply (Real.log_le_log_iff hLt hZt).mpr
    rw [add_div,div_self ht.ne']
    linarith only [hz]
  let d := max 0 (|(j:ℝ)| *Real.log 2-(2*(max 0 B+4)+2)-144*Real.log (1+z))
  let d' := max 0 (|((j:ℝ)*Real.log 2)|-2*(max 0 B+4)-144*Real.log ((t+L)/t)-2)
  have hlog₂ : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hd : d ≤ d' := by
    unfold d d'
    apply max_le_max_left
    rw [abs_mul,abs_of_nonneg hlog₂]
    linarith only [hl]
  have hX : Real.exp (-a₀*d'^2) ≤ Real.exp (-a₀*d^2) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (le_max_left _ _) hd 2) (neg_nonpos.mpr ha₀.le)
  exact hW.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_right hz 1) hA₀.le) hX (Real.exp_nonneg _) (by positivity))
    (norm_nonneg _)) (norm_nonneg _))

end YauGap.Geometry
