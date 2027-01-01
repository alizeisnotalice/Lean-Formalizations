module

public import Gap.Endpoint.PhaseLeadingCurrent
public import Gap.Endpoint.PhaseLeadingCurlBound
public import Gap.Endpoint.PhaseDerivativeDualSplit

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T t r : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 650000 in
/-- The true weak normal-curl cost of a leading source whose phase is
differentiated. The input supplying the remaining projected dual estimate
is the literal two-tensor wedge pair on the original sphere. -/
theorem phase_leading_curl_split_budget
    (hn₂ : 2 ≤ n) {S : CommonPhysicalSources hn p pair s ι} (B : Transport.Range S c C T)
    (ht : t ∈ Ioc 0 T) (hr : r ∈ Ioc 0 1) (hsmall : r*t ≤ 1)
    {f m ξ : Amb n → ℝ} {dm dξ d₀ d₁ : Amb n → Amb n}
    (hf : ContDiff ℝ ∞ f) (hm : VolumeHOne m dm) (hξ : VolumeHOne ξ dξ)
    {N K : ℝ} (hN : 0 ≤ N) (hK : 0 ≤ K) (hξB : ∀ᵐ x ∂round n, |ξ x| ≤ N)
    (y : RoundDomain n) (hCharge : ∀ᵐ x ∂round n, s*roundH2D n y x=ρ x*f x)
    (hVal : ∀ᵐ x ∂round n, m x=f x*ξ x)
    (hGrad : ∀ᵐ x ∂round n, dm x-ξ x • gradS f x=f x • dξ x)
    (E : Set (Amb n)) (hE : MeasurableSet E)
    (hSupp : ∀ᵐ x ∂round n, x ∉ E → ξ x=0 ∧ dξ x=0)
    (hSplit : (fun x => f x • dξ x) =ᵐ[round n] d₀+d₁)
    (h₀ : MemLp d₀ 2 (round n)) (h₁ : MemLp d₁ 2 (round n))
    (hTan : ∀ᵐ x ∂round n, ⟪d₀ x,x⟫_ℝ = 0)
    (hBand : ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s S.scale t → d₀ x = 0)
    (hZero : ∀ᵐ x ∂weighted ρ, S.weight x=0 → d₀ x=0)
    (hF : Integrable (currentFisher A d₀ S.weight) (weighted ρ))
    (hMul : ∀ {η : Amb n → ℝ}, ContDiff ℝ ∞ η →
      (∫ x,η x^2*‖dξ x‖^2 ∂round n) ≤ K*(∫ x,(r*t)⁻¹*η x^2+‖gradS η x‖^2 ∂round n))
    (Y : SmoothRankThreeFields n) (hY : TangentRankThree Y.val) :
    let l := r*t
    let G := roundGraphCorrectedTensor A pair.2.1.continuous s y
    let J := ∫ x,currentFisher A d₀ S.weight x ∂weighted ρ
    |∫ x,normalTensorSobolevPair ρ m A dm Y.val x ∂round n| ≤
      ((3*N+2*Real.sqrt (2*K))*Real.sqrt (∫ x in E,‖G x‖^2 ∂round n)+
        2*s*N*Real.sqrt l*Real.sqrt (∫ x in E,‖roundH2Gradient y x‖^2 ∂round n)+
        Real.sqrt ((2*Components.traceConstant C)*s*r^(49/100:ℝ)*J))*‖rankThreeSobolevJet n l Y‖+
      |∫ x,ρ x*⟪Y.val x,Geometry.wedgeRankThree (d₁ x) (complement A x)⟫_ℝ ∂round n| := by
  have hMain := phase_leading_curl_corrected_bound (pair := pair) hn₂ B.hs.le (mul_pos hr.1 ht.1)
    hsmall hf hm hξ hN hK hξB y hCharge hVal hGrad E hE hSupp hMul Y hY
  have hRest := phase_split_normal_wedge_dual B ht hr hsmall hSplit h₀ h₁ hTan hBand hZero hF Y hY
  exact hMain.trans ((add_le_add le_rfl hRest).trans_eq (by ring))

set_option maxHeartbeats 640000 in
/-- The corresponding leading current estimate with the actual phase
derivative kept separate from the frequency-uniform Fisher cost. -/
theorem phase_leading_current_split_budget
    {S : CommonPhysicalSources hn p pair s ι} (B : Transport.Range S c C T)
    (ht : t ∈ Ioc 0 T) (hr : r ∈ Ioc 0 1)
    {f ξ : Amb n → ℝ} {dm dξ d₀ d₁ : Amb n → Amb n}
    (hf : ContDiff ℝ ∞ f) (hξ : VolumeHOne ξ dξ)
    {N K : ℝ} (hN : 0 ≤ N) (hK : 0 ≤ K) (hξB : ∀ᵐ x ∂round n, |ξ x| ≤ N)
    (y : RoundDomain n) (hCharge : ∀ᵐ x ∂round n, s*roundH2D n y x=ρ x*f x)
    (hGrad : ∀ᵐ x ∂round n, dm x-ξ x • gradS f x=f x • dξ x)
    (E : Set (Amb n)) (hE : MeasurableSet E)
    (hSupp : ∀ᵐ x ∂round n, x ∉ E → ξ x=0 ∧ dξ x=0)
    (hSplit : (fun x => f x • dξ x) =ᵐ[round n] d₀+d₁)
    (h₀ : MemLp d₀ 2 (round n)) (h₁ : MemLp d₁ 2 (round n))
    (hBand : ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s S.scale t → d₀ x = 0)
    (hZero : ∀ᵐ x ∂weighted ρ, S.weight x=0 → d₀ x=0)
    (hF : Integrable (currentFisher A d₀ S.weight) (weighted ρ))
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0)
    (hMul : (∫ x,‖dξ x‖^2*‖Y x‖^2 ∂round n) ≤ K*roundFieldCost n (r*t) Y) :
    let l := r*t
    let J := ∫ x,currentFisher A d₀ S.weight x ∂weighted ρ
    |roundVectorPair n (weakChargeCurrent ρ A dm) Y| ≤
      (Real.sqrt (2*(K+N^2))*Real.sqrt (∫ x in E,‖roundGraphCorrectedTensor A pair.2.1.continuous s y x‖^2 ∂round n)+
        s*N*Real.sqrt l*Real.sqrt (∫ x in E,‖roundH2Gradient y x‖^2 ∂round n)+
        Real.sqrt (Components.traceConstant C*s*r^(49/100:ℝ)*J))*Real.sqrt (roundFieldCost n l Y)+
      |roundVectorPair n (weakChargeCurrent ρ A d₁) Y| := by
  let μ := round n
  let l := r*t
  have hMain := phase_leading_current_corrected_bound (pair := pair) hn p B.hs.le (mul_pos hr.1 ht.1)
    hf hξ hN hK hξB y hCharge hGrad E hE hSupp hY hTan hMul
  have hRest := phase_split_current_dual B ht hr hSplit h₀ h₁ hBand hZero hF hY hTan
  have hRank : RankOne.hOne l Y = Real.sqrt (roundFieldCost n l Y) := by
    unfold RankOne.hOne roundFieldCost
    have hYD : Integrable (fun x => hsSq (covD Y x)) μ := (isotropic_round_stress hn).integrable
      (RankOne.cont_hsSq hY)
    have hYI : Integrable (fun x => ‖Y x‖^2) μ := (isotropic_round_stress hn).integrable
      (hY.continuous.norm.pow 2)
    rw [integral_add (hYI.const_mul _) hYD,integral_const_mul,add_comm]
  rw [hRank] at hRest
  exact hMain.trans ((add_le_add le_rfl hRest).trans_eq (by ring))

end YauGap.Endpoint
