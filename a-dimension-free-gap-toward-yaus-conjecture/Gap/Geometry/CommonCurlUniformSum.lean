module

public import Gap.Geometry.CommonCurlComponentSum

/-! # The common log-time curl bound with the original square-root coefficients -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T h : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

set_option maxHeartbeats 1250000 in
theorem actual_common_curl_uniform_sum (B : Transport.Range S c C T) (hT₁ : T ≤ 1) (hh : h ∈ Ioc 0 1)
    (H g : ℝ → Amb n → ℝ) (dH d : ℝ → Amb n → Amb n)
    (hH : ∀ t ∈ Ioc 0 T, VolumeHOne (H t) (dH t))
    (hH₁ : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂round n, |H t x| ≤ 1)
    (hG : ∀ t ∈ Ioc 0 T, VolumeHOne (g t) (d t))
    (hgm : Measurable (Function.uncurry g)) (hdm : Measurable (Function.uncurry d))
    (he : ∀ t ∈ Ioc 0 T, g t =ᵐ[round n] fun x => S.weight x*H t x)
    (he' : ∀ t ∈ Ioc 0 T, d t =ᵐ[round n] fun x => H t x • Transport.commonGradient S x+S.weight x • dH t x)
    (hOut : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s S.scale t → dH t x = 0)
    (y : ι → RoundDomain n) (C₀ : ι → ℝ)
    (hY : ∀ i ∈ S.indices, weightedH2Value p (S.component i).q = weightedH2X p pair.1.continuous s (y i))
    (hD : ∀ i ∈ S.indices, 0 ≤ C₀ i)
    (hComp : ∀ t ∈ Ioc 0 T, ∀ i ∈ S.indices, ∀ F : SmoothRankThreeFields n,
      |∫ x,H t x*normalTensorSobolevPair ρ (S.component i).weight A
        (obstacleWeightedGrad (S.component i).b p (S.component i).u) F.val x ∂round n| ≤
          Real.sqrt (C₀ i*(1+C)/S.c i*commonComponentBandCurlBudget S c C y i t)*‖rankThreeSobolevJet n t F‖) :
    let M t := ∫ x in centralBand c C s S.scale t, commonCutoffRootCost S (dH t) x ∂weighted ρ
    Integrable M (logTime T) →
    let F := commonWeakCurlTrajectory hn pair T h hT₁ hh hG
    let Q t := ‖F (Real.log t)‖^2
    Integrable Q (logTime T) ∧
    (∫ t,Q t ∂logTime T) ≤
      2*commonBandLength c C*(1+C)*(∑ i ∈ S.indices,Real.sqrt (S.c i)*Real.sqrt (C₀ i)*
        Real.sqrt (commonComponentGlobalCurlBudget S T y i))^2+
      8*Components.traceConstant C*s*h^(49/100 : ℝ)*(∫ t,M t ∂logTime T) := by
  intro M hMI F Q
  let C' i := C₀ i*(1+C)/S.c i
  have hC : 0 ≤ 1+C := by have h := B.hc.le.trans B.hcc; positivity
  have hC' (i : ι) (hi : i ∈ S.indices) : 0 ≤ C' i := div_nonneg (mul_nonneg (hD i hi) hC) (S.positive i hi).le
  have hComp' (t : ℝ) (ht : t ∈ Ioc 0 T) (i : ι) (hi : i ∈ S.indices) (F : SmoothRankThreeFields n) :
      |∫ x,H t x*normalTensorSobolevPair ρ (S.component i).weight A
        (obstacleWeightedGrad (S.component i).b p (S.component i).u) F.val x ∂round n| ≤
          Real.sqrt (C' i)*Real.sqrt (commonComponentBandCurlBudget S c C y i t)*‖rankThreeSobolevJet n t F‖ := by
    rw [← Real.sqrt_mul (hC' i hi)]
    exact hComp t ht i hi F
  have hTsum := actual_common_curl_component_sum B hT₁ hh H g dH d hH hH₁ hG hgm hdm he he' hOut
    y C' hY hC' hComp' hMI
  refine ⟨hTsum.1,hTsum.2.trans_eq ?_⟩
  have hSum : (∑ i ∈ S.indices,S.c i*Real.sqrt (C' i)*Real.sqrt (commonComponentGlobalCurlBudget S T y i)) =
      Real.sqrt (1+C)*(∑ i ∈ S.indices,Real.sqrt (S.c i)*Real.sqrt (C₀ i)*
        Real.sqrt (commonComponentGlobalCurlBudget S T y i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hp := S.positive i hi
    have hP : 0 < Real.sqrt (S.c i) := Real.sqrt_pos.2 hp
    unfold C'
    rw [Real.sqrt_div (mul_nonneg (hD i hi) hC),Real.sqrt_mul (hD i hi)]
    have hQ : S.c i/Real.sqrt (S.c i) = Real.sqrt (S.c i) :=
      (div_eq_iff hP.ne').2 (by rw [← pow_two,Real.sq_sqrt hp.le])
    calc
      _ = (S.c i/Real.sqrt (S.c i))*(Real.sqrt (C₀ i)*Real.sqrt (1+C)*
        Real.sqrt (commonComponentGlobalCurlBudget S T y i)) := by ring
      _ = _ := by rw [hQ]; ring
  rw [hSum,mul_pow,Real.sq_sqrt hC]
  ring

end YauGap.Geometry
