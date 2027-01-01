module

public import Gap.Geometry.CommonCurlNormTimeM10

/-! # The log-time common curl estimate with the original component budgets -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T h : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

def commonComponentGlobalCurlBudget (S : CommonPhysicalSources hn p pair s ι) (T : ℝ)
    (y : ι → RoundDomain n) (i : ι) : ℝ :=
  ‖roundGraphCorrectedTensor A pair.2.1.continuous s (y i)‖^2+s^2*T*‖roundH2Gradient (y i)‖^2+
    s*(∫ x,componentCurlEnergy (S.component i) x ∂weighted ρ)

def commonComponentBandCurlBudget (S : CommonPhysicalSources hn p pair s ι) (c C : ℝ)
    (y : ι → RoundDomain n) (i : ι) (t : ℝ) : ℝ :=
  let V := centralBand c C s S.scale t
  (∫ x in V,hsSq (componentCorrected (S.component i) (y i) x) ∂round n)+
    s^2*t*(∫ x in V,‖roundH2Gradient (y i) x‖^2 ∂round n)+
    s*(∫ x in V,componentCurlEnergy (S.component i) x ∂weighted ρ)

set_option maxHeartbeats 1300000 in
theorem actual_common_curl_component_sum (B : Transport.Range S c C T) (hT₁ : T ≤ 1) (hh : h ∈ Ioc 0 1)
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
          Real.sqrt (C₀ i)*Real.sqrt (commonComponentBandCurlBudget S c C y i t)*‖rankThreeSobolevJet n t F‖) :
    let M t := ∫ x in centralBand c C s S.scale t, commonCutoffRootCost S (dH t) x ∂weighted ρ
    Integrable M (logTime T) →
    let F := commonWeakCurlTrajectory hn pair T h hT₁ hh hG
    let Q t := ‖F (Real.log t)‖^2
    Integrable Q (logTime T) ∧
    (∫ t,Q t ∂logTime T) ≤
      2*commonBandLength c C*(∑ i ∈ S.indices,S.c i*Real.sqrt (C₀ i)*
        Real.sqrt (commonComponentGlobalCurlBudget S T y i))^2+
      8*Components.traceConstant C*s*h^(49/100 : ℝ)*(∫ t,M t ∂logTime T) := by
  intro M hMI F Q
  let τ := weighted ρ
  let ν := logTime T
  let U t := centralBand c C s S.scale t
  let J := commonComponentBandCurlBudget S c C y
  let P := commonComponentGlobalCurlBudget S T y
  have hJnorm (t : ℝ) (ht : t ∈ Ioc 0 T) (i : ι) : 0 ≤ J i t := by
    have he₀ : 0 ≤ ∫ x in U t,componentCurlEnergy (S.component i) x ∂τ := by
      apply integral_nonneg_of_ae
      apply ae_restrict_of_ae
      filter_upwards [obstacleRelativeEnergy_nonneg p pair (S.component i).u (S.component i).b,
        pair.2.2.1.2.1] with x hx hr
      exact add_nonneg hx (mul_nonneg (by positivity) ((pair.2.2.2 x hr).2.1.2.2.1 _))
    exact add_nonneg (add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (mul_nonneg (mul_nonneg (sq_nonneg _) ht.1.le) (integral_nonneg fun _ => sq_nonneg _)))
      (mul_nonneg B.hs.le he₀)
  have hJ (i : ι) (hi : i ∈ S.indices) := actual_common_curl_component_time B (S.component i) (y i) (hY i hi)
  have hPos (i : ι) (_hi : i ∈ S.indices) : 0 ≤ᵐ[ν] J i :=
    (Comparison.ae_time T).mono fun t ht => hJnorm t ht i
  have hR := actual_common_curl_norm_time B hT₁ hh H g dH d hH hH₁ hG hgm hdm he he' hOut
    J C₀ (fun i hi => (hJ i hi).1) hPos hD hComp hMI
  refine ⟨hR.1,hR.2.trans ?_⟩
  have hB₀ : 0 ≤ commonBandLength c C := commonBandLength_nonneg B.hc B.hcc
  have hSum : (∑ i ∈ S.indices,S.c i*Real.sqrt (C₀ i)*Real.sqrt (∫ t,J i t ∂ν)) ≤
      Real.sqrt (commonBandLength c C)*(∑ i ∈ S.indices,S.c i*Real.sqrt (C₀ i)*Real.sqrt (P i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hiB : (∫ t,J i t ∂ν) ≤ commonBandLength c C*P i := (hJ i hi).2
    have hiS := Real.sqrt_le_sqrt hiB
    rw [Real.sqrt_mul hB₀] at hiS
    exact (mul_le_mul_of_nonneg_left hiS (mul_nonneg (S.positive i hi).le (Real.sqrt_nonneg _))).trans_eq (by ring)
  have hN₀ : 0 ≤ ∑ i ∈ S.indices,S.c i*Real.sqrt (C₀ i)*Real.sqrt (∫ t,J i t ∂ν) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (mul_nonneg (S.positive i hi).le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hN₂ := pow_le_pow_left₀ hN₀ hSum 2
  rw [mul_pow,Real.sq_sqrt hB₀] at hN₂
  calc
    _ ≤ 2*(commonBandLength c C*(∑ i ∈ S.indices,S.c i*Real.sqrt (C₀ i)*Real.sqrt (P i))^2)+
        8*Components.traceConstant C*s*h^(49/100 : ℝ)*(∫ t,M t ∂ν) :=
      add_le_add (mul_le_mul_of_nonneg_left hN₂ (by norm_num)) le_rfl
    _ = _ := by rw [← mul_assoc]

end YauGap.Geometry
