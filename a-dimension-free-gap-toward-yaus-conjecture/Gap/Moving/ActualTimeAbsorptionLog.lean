module

public import Gap.Moving.ActualTimeAbsorption
public import Gap.Moving.ActualCentralProfileZero

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace Function TensorProduct
open scoped Topology InnerProductSpace TensorProduct ContDiff

namespace YauGap.Moving

open YauGap.Heat

set_option maxRecDepth 2200 in
set_option maxHeartbeats 900000 in
/-- Actual W19 on the full original logarithmic time interval, with the
positive profile and fixed sampled normal at a physical point. -/
theorem actual_time_absorption_log_domain (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {T c₀ C₀ : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1)
    (hTU : 2*T ≤ ε^2/32) (hCut : 4*cutoffTime T ≤ ε^2/32)
    (hc : 0 < c₀) (hcc : c₀ ≤ C₀)
    (hSmall₁ : (768*C₀)*(2^52:ℝ)*T^48 ≤ 1)
    (hSmall₂ : (768*C₀)*(2^196:ℝ)*T^36 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {e : Amb n ⊗[ℝ] Amb n} (he : ‖e‖ = 1) :
    let τ := weighted ρ
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let W := obstacleWeight b (weightedH2Value p u)
    let h := actualCentralProfile c₀ C₀
    let V := fun w => scalePrimitive v (Real.exp w) x
    let U := fun w => lineComplement e (sphereBivector n x (scalePrimitiveGradient v (Real.exp w) x))
    let f := fun w => v (Real.exp w) x
    let I := fun w => movingTimePositiveScore τ A W v (Real.exp w) x e
    (1/1600:ℝ)*(∫ w in Iic (Real.log T), h (V w/s)*(I w+‖U w‖^2/f w)) ≤
      ∫ w in Iic (Real.log T), h (V w/s)*I w+(deriv h (V w/s)/s)*‖U w‖^2 := by
  let τ := weighted ρ
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let W := obstacleWeight b (weightedH2Value p u)
  let h := actualCentralProfile c₀ C₀
  let V := fun w => scalePrimitive v (Real.exp w) x
  let U := fun w => lineComplement e (sphereBivector n x (scalePrimitiveGradient v (Real.exp w) x))
  let f := fun w => v (Real.exp w) x
  let I := fun w => movingTimePositiveScore τ A W v (Real.exp w) x e
  let L := fun w => h (V w/s)*(I w+‖U w‖^2/f w)
  let R := fun w => h (V w/s)*I w+(deriv h (V w/s)/s)*‖U w‖^2
  let z := Real.log T
  obtain ⟨a,ha,hZero⟩ := actual_primitive_profile_uniform_zero hn p pair hs hε hb hM u q hq hq₀ hu
    hT hTU hc hcc
  have hBelow (w : ℝ) (hw : w ≤ a) : h (V w/s) = 0 := hZero w hw x hx
  have hBelow' (w : ℝ) (hw : w ≤ a) : deriv h (V w/s) = 0 := by
    have hm : IsLocalMin h (V w/s) := by
      change ∀ᶠ y in 𝓝 (V w/s), h (V w/s) ≤ h y
      exact Eventually.of_forall fun y => (hBelow w hw).trans_le (movingCentralProfile_bounds _ _ _ _ y).1
    exact hm.deriv_eq_zero
  have hCompare (g : ℝ → ℝ) (hg : ∀ w ≤ a, g w = 0) :
      (∫ w in Iic z, g w) = ∫ w in a..z, g w := by
    rw [intervalIntegral.integral_of_le ha,← integral_indicator measurableSet_Iic,← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact ae_of_all _ fun w => by
      by_cases hw : w ≤ z
      · rw [indicator_of_mem (show w ∈ Iic z from hw)]
        rcases le_or_gt w a with h | h
        · rw [indicator_of_notMem (show w ∉ Ioc a z from fun ha => h.not_gt ha.1),hg w h]
        · rw [indicator_of_mem (show w ∈ Ioc a z from ⟨h,hw⟩)]
      · rw [indicator_of_notMem (show w ∉ Iic z from hw),
          indicator_of_notMem (show w ∉ Ioc a z from fun hz => hw hz.2)]
  have hL (w : ℝ) (hw : w ≤ a) : L w = 0 := by unfold L; rw [hBelow w hw,zero_mul]
  have hR (w : ℝ) (hw : w ≤ a) : R w = 0 := by unfold R; rw [hBelow w hw,hBelow' w hw]; simp
  have hz : Real.exp z = T := Real.exp_log hT
  have hz₁ : Real.exp z ≤ 1 := hz.symm ▸ hT₁
  have hzU : 2*Real.exp z ≤ ε^2/32 := hz.symm ▸ hTU
  have hzC : 4*cutoffTime (Real.exp z) ≤ ε^2/32 := hz.symm ▸ hCut
  have hzS₁ : (768*C₀)*(2^52:ℝ)*(Real.exp z)^48 ≤ 1 := hz.symm ▸ hSmall₁
  have hzS₂ : (768*C₀)*(2^196:ℝ)*(Real.exp z)^36 ≤ 1 := hz.symm ▸ hSmall₂
  have h' := actual_positive_time_absorption hn p pair (b₀ := z) hs hε hb hM u q hq hq₀ hu
    ha hz₁ hzU hzC hc hcc hzS₁ hzS₂ hx he (hBelow a le_rfl)
  change (1/1600:ℝ)*(∫ w in Iic z, L w) ≤ ∫ w in Iic z, R w
  rw [hCompare L hL,hCompare R hR]
  exact h'

end YauGap.Moving
