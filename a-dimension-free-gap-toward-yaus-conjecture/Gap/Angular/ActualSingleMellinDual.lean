module

public import Gap.Angular.ActualSingleMovingHeatLevel
public import Gap.Selection.RankThreeDistributionLocalized

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Endpoint

/-- At the actual single-weight scale, the capped heat primitive at each
Mellin endpoint has the Gaussian dyadic dual estimate used in (W16).
The analogue for rank one uses its equivariant rank-three embedding. -/
theorem actual_single_mellin_endpoint_dual :
    ∃ A₀ a₀ : ℝ, 0 < A₀ ∧ 0 < a₀ ∧
      ∀ {n : ℕ} (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
      (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
      {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
      (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
      (hq₀ : weightedH2Value p q ≠ 0)
      (hu : ∀ᵐ y ∂weighted ρ, max
        (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
        (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
      {t L z : ℝ} (ht : 0 < t) (hL : 0 < L), 2*(t+L) ≤ ε^2/32 → L ≤ z*t →
      ∀ (B : ℝ) (j : ℤ) (Y Z : rankThreeSobolevSpace n t),
      let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
      RankThreeDistributionSupported Y {x | ‖x‖ = Real.sqrt n ∧
        |Real.log (v t x)-Real.log s-(j:ℝ)*Real.log 2| ≤ B} →
      RankThreeDistributionSupported Z {x | ‖x‖ = Real.sqrt n ∧ |Real.log (v t x)-Real.log s| ≤ B} →
      |⟪Y,rankThreeDistributionPrimitive hn ht hL.le Z⟫_ℝ| ≤
        A₀*(1+z)*Real.exp (-a₀*(max 0 (|(j:ℝ)| *Real.log 2-(2*(max 0 B+4)+2)-144*Real.log (1+z)))^2)*‖Y‖*‖Z‖ := by
  obtain ⟨A₀,a₀,hA₀,ha₀,hW12⟩ := rankThreeDistributionPrimitive_moving_level_bound
  refine ⟨A₀,a₀,hA₀,ha₀,?_⟩
  intro n hn ρ A p h s ε b M hs hε hb hM u q hq hq₀ hu t L z ht hL hTU hLz B j Y Z
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let V := actualSingleMovingHeatLevel hn p h hs hε hb hM u q hq hq₀ hu
  have htI : t ∈ Ioo 0 (ε^2/32) := ⟨ht,by linarith only [ht,hL,hTU]⟩
  have hV (x : Amb n) : V.level t x = Real.log (v t x)-Real.log s := by
    change Real.log (if t ∈ Ioo 0 (ε^2/32) then v t x else 0)-Real.log s = _
    rw [ite_eq_left htI]
  dsimp only
  intro hY hZ
  have hY' : RankThreeDistributionSupported Y {x | ‖x‖ = Real.sqrt n ∧ |V.level t x-(j:ℝ)*Real.log 2| ≤ B} := by
    simpa only [hV] using hY
  have hZ' : RankThreeDistributionSupported Z {x | ‖x‖ = Real.sqrt n ∧ |V.level t x| ≤ B} := by
    simpa only [hV] using hZ
  have hBound := hW12 n hn V t ht L hL hTU B ((j:ℝ)*Real.log 2) t ht Y Z hY' hZ'
  dsimp only at hBound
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
  exact hBound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_right hz 1) hA₀.le) hX (Real.exp_nonneg _) (by positivity))
    (norm_nonneg _)) (norm_nonneg _))

end YauGap.Geometry
