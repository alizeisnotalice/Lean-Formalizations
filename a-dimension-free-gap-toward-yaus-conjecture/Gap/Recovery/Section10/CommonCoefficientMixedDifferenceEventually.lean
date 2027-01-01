module
public import Gap.Recovery.Section10.CommonCoefficientMixedDifferenceLate
public import Gap.Recovery.CommonCoefficientMixedLimitLate

public import Gap.Endpoint.CommonCoefficientMixedLimit

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry Mixed
open scoped NNReal ENNReal Topology ContDiff InnerProductSpace

/-- The exact, unapproximated physical stress and scaled round pairings
in (P:24)/(P:32) vanish once their actual fixed-order tests have the
three required derivative budgets. Coefficient replacement uses the
same growing family of solved obstacles and original response-gradient
law, with the support overlap before all frequency/order limits. -/
theorem common_coefficient_mixed_difference_eventually (I : ℕ → Input) {B : ℝ}
    (r : CommonTestResponses I B) (p : ∀ k, RoundDensityBounds (I k).ρ) (K : NNReal)
    (Nmin : ℕ → ℕ)
    (O : ∀ k, CommonOrderObstacleFamily (n := (I k).dim)
      (by have := (I k).dim_ge; omega) (p k) (I k).pair (r.scale_pos k) (r.smooth k).2.1 K)
    (hO : ∀ k, ∀ j ∈ Finset.Icc 2 k, (O k).hasCoefficientBudget (Nmin k) j)
    (R : ℕ → Finset ℕ) (hR : ∀ k i, i ∈ R k → i < Nmin k)
    (T : ℕ → ℝ) (hT : Tendsto T atTop (𝓝 0)) (hT₁ : ∀ k, T k ≤ 1)
    (S : ∀ k, Set (Amb (I k).dim × (ℕ × ℝ))) (hS : ∀ k, MeasurableSet (S k))
    {lo hi C : ℝ} {L : NNReal} {D ζ : ℝ → ℝ}
    (hL : LipschitzWith L D) (hLo : 0 < lo) (hHi : 0 ≤ hi) (hC : 0 ≤ C)
    (hSupport : ∀ x, D x ≠ 0 → lo ≤ x ∧ x ≤ hi)
    (hζm : Measurable ζ) (hζ : ∀ y, |ζ y| ≤ 1)
    (hζ₁ : ∀ y ≤ 1/4, ζ y = 1) (hζ₀ : ∀ y ≥ 1/2, ζ y = 0)
    (hOver : ∀ k, ∀ᵐ x ∂round (I k).dim,
      dyadicLogTime (R k) (T k) {t : ℕ × ℝ | (x,t) ∈ S k} ≤ ENNReal.ofReal C)
    (Y : ∀ k, Amb (I k).dim × (ℕ × ℝ) → Amb (I k).dim)
    (hY : ∀ k, MemLp (Y k) 2 ((round (I k).dim).prod (dyadicLogTime (R k) (T k))))
    (hYS : ∀ k, ∀ᵐ z ∂(round (I k).dim).prod (dyadicLogTime (R k) (T k)), z ∉ S k → Y k z = 0)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hYA : ∀ k, (∫ z,⟪(I k).A z.1 (Y k z),Y k z⟫_ℝ
       ∂(weighted (I k).ρ).prod (dyadicLogTime (R k) (T k))) ≤ C₀)
    (hYR : ∀ k, r.s k*(∫ z,‖Y k z‖^2 ∂(round (I k).dim).prod
      (dyadicLogTime (R k) (T k))) ≤ C₀)
    (F : ∀ j, 2≤j → ∀ k, DyadicExteriorFamily (I k).dim (R k) (T k))
    (hF : ∀ j (hj : 2≤j), ∀ᶠ k in atTop, ∀ᵐ z ∂(round (I k).dim).prod (dyadicLogTime (R k) (T k)),
      (F j hj k).form z = (ζ ((O k).coefficientTail j z.2.1 z.1) *
        D ((O k).coefficientValue j z.2.1 z.1)) • Y k z)
    (hFS : ∀ j (hj : 2≤j) k, ∀ᵐ z ∂(round (I k).dim).prod (dyadicLogTime (R k) (T k)),
      z ∉ S k → (F j hj k).form z=0)
    (hDS : ∀ j (hj : 2≤j) k, ∀ᵐ z ∂(round (I k).dim).prod (dyadicLogTime (R k) (T k)),
      z ∉ S k → (F j hj k).derivative z=0)
    (hBounds : ∀ j (hj : 2≤j), ∃ Cj ≥ 0, (∀ k, r.s k*(∫ z,‖(F j hj k).form z‖^2
      ∂(round (I k).dim).prod (dyadicLogTime (R k) (T k))) ≤ Cj) ∧
      (∀ k, r.s k*(∫ z,‖(F j hj k).derivative z‖^2
      ∂(round (I k).dim).prod (dyadicLogTime (R k) (T k))) ≤ Cj) ∧
      (∀ k, (∫ z,⟪(I k).A z.1 ((F j hj k).form z),(F j hj k).form z⟫_ℝ
      ∂(weighted (I k).ρ).prod (dyadicLogTime (R k) (T k))) ≤ Cj)) :
    let G k (z : Amb (I k).dim × (ℕ × ℝ)) :=
      D (r.a k z.1 / amplitudeLevel z.2.1) • Y k z
    Tendsto (fun k => (∫ z,⟪(I k).A z.1 (gradS (r.a k) z.1),G k z⟫_ℝ
      ∂(weighted (I k).ρ).prod (dyadicLogTime (R k) (T k)))-
      (r.s k/2)*(∫ z,⟪gradS (r.a k) z.1,G k z⟫_ℝ
      ∂(round (I k).dim).prod (dyadicLogTime (R k) (T k)))) atTop (𝓝 0) := by
  intro G
  let Q k := ∫ z,⟪(I k).A z.1 (gradS (r.a k) z.1),G k z⟫_ℝ
    ∂(weighted (I k).ρ).prod (dyadicLogTime (R k) (T k))
  let P k := r.s k*(∫ z,⟪gradS (r.a k) z.1,G k z⟫_ℝ
    ∂(round (I k).dim).prod (dyadicLogTime (R k) (T k)))
  have hSmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in atTop, |Q k-P k/2| < ε := by
    let E := (ε/(4*(1+Real.sqrt C₀)))^2
    have hE : 0 < E := sq_pos_of_pos (div_pos hε (by positivity))
    have hEbound : Real.sqrt E*Real.sqrt C₀ ≤ ε/4 := by
      have hn : 0 ≤ ε/(4*(1+Real.sqrt C₀)) := by positivity
      rw [show E = (ε/(4*(1+Real.sqrt C₀)))^2 from rfl,Real.sqrt_sq hn]
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
      have hden : 0 < 4*(1+Real.sqrt C₀) := by positivity
      calc
        _ = (4*ε*Real.sqrt C₀)/(4*(1+Real.sqrt C₀)) := by ring
        _ ≤ ε := (div_le_iff₀ hden).mpr (by nlinarith only [hε.le])
    have hApprox := common_coefficient_product_error_small I r p K Nmin O hO R hR T S hS
      hL hLo hHi hE hC hSupport hζm hζ hζ₁ hζ₀ (Eventually.of_forall hOver)
    obtain ⟨j,hj,hLate⟩ := (hApprox.and (eventually_ge_atTop 2)).exists
    obtain ⟨Cj,hCj,hVol,hExt,hStress⟩ := hBounds j hLate
    have hDiff := selected_dyadic_mixed_difference I r R T (F j hLate) S hS
      hC hCj hOver (hFS j hLate) (hDS j hLate) hVol hExt hStress
    let A' k := ∑ i ∈ R k,∫ t,mixedStressPair (weighted (I k).ρ) (I k).A (r.a k)
      ((F j hLate k).formSlice (i,t)) ∂logTime (T k)
    let B' k := r.s k*(∑ i ∈ R k,∫ t,mixedRoundPair (r.a k)
      ((F j hLate k).formSlice (i,t)) ∂logTime (T k))
    have hDiff':Tendsto (fun k=>A' k-B' k/2) atTop (𝓝 0):=by
      convert hDiff using 1
      funext k
      dsimp only [A',B']
      ring
    have hεDiff := (Metric.tendsto_nhds.mp hDiff') (ε/2) (half_pos hε)
    filter_upwards [hj,hεDiff,hF j hLate] with k hk hAk hFk
    let e := (O k).coefficientProductError j D ζ (S k)
    have he : Measurable e := (O k).coefficientProductError_measurable j
      hL.continuous.measurable hζm (hS k)
    obtain ⟨hErrA,hErrB⟩ := dyadic_coefficient_pair_error (I k).pair
      (r.smooth k).2.1 (r.scale_pos k) hE.le (F j hLate k) (S k) (hS k)
      (hOver k) (hFS j hLate k) e he (Y k) (hY k) hk
    have hG : (fun z => (F j hLate k).form z+e z • Y k z) =ᵐ[
        (round (I k).dim).prod (dyadicLogTime (R k) (T k))] G k := by
      filter_upwards [hFk,hYS k] with z hf hy
      by_cases hz : z ∈ S k
      · rw [hf]
        unfold e CommonOrderObstacleFamily.coefficientProductError
        rw [indicator_of_mem hz,← add_smul]
        congr 1
        ring
      · have hYz := hy hz
        rw [hf,hYz,smul_zero,smul_zero,zero_add]
        simp only [G,hYz,smul_zero]
    have hGτ : (fun z => (F j hLate k).form z+e z • Y k z) =ᵐ[
        (weighted (I k).ρ).prod (dyadicLogTime (R k) (T k))] G k :=
      ((withDensity_absolutelyContinuous _ _).prod Measure.AbsolutelyContinuous.rfl).ae_le hG
    have heA : |Q k-A' k| ≤ ε/4 := by
      calc
        _ ≤ Real.sqrt E*Real.sqrt (∫ z,⟪(I k).A z.1 (Y k z),Y k z⟫_ℝ
          ∂(weighted (I k).ρ).prod (dyadicLogTime (R k) (T k))) := by
            simpa only [Q,A',integral_congr_ae (hGτ.mono fun z hz =>
              congrArg (fun x => ⟪(I k).A z.1 (gradS (r.a k) z.1),x⟫_ℝ) hz)] using hErrA
        _ ≤ ε/4 := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hYA k)) (Real.sqrt_nonneg _)).trans hEbound
    have heB : |P k-B' k| ≤ ε/4 := by
      calc
        _ ≤ Real.sqrt E*Real.sqrt (r.s k*(∫ z,‖Y k z‖^2
          ∂(round (I k).dim).prod (dyadicLogTime (R k) (T k)))) := by
            simpa only [P,B',integral_congr_ae (hG.mono fun z hz =>
              congrArg (fun x => ⟪gradS (r.a k) z.1,x⟫_ℝ) hz)] using hErrB
        _ ≤ ε/4 := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hYR k)) (Real.sqrt_nonneg _)).trans hEbound
    rw [Real.dist_eq,sub_zero] at hAk
    have hErr:|Q k-P k/2|≤|Q k-A' k|+|A' k-B' k/2|+|P k-B' k|/2:=by
      have he:Q k-P k/2=(Q k-A' k)+(A' k-B' k/2)-(P k-B' k)/2:=by ring
      rw [he]
      have h₁:=abs_add_le ((Q k-A' k)+(A' k-B' k/2)) (-((P k-B' k)/2))
      rw [←sub_eq_add_neg,abs_neg] at h₁
      have h₂:=abs_add_le (Q k-A' k) (A' k-B' k/2)
      rw [abs_div,abs_of_nonneg (by norm_num:(0:ℝ)≤2)] at h₁
      linarith only [h₁,h₂]
    linarith only [hErr,heA,heB,hAk,hε]
  have hLim:Tendsto (fun k=>Q k-P k/2) atTop (𝓝 0):=
    Metric.tendsto_nhds.mpr fun ε hε=>(hSmall ε hε).mono fun k hk=>by simpa only [Real.dist_eq,sub_zero] using hk
  convert hLim using 1
  funext k
  dsimp only [Q,P]
  ring
end YauGap.Endpoint
