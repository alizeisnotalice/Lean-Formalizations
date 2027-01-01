module

public import Gap.Geometry.CommonRankThreeTrace
public import Gap.Geometry.CommonFisherTimeM10
public import Gap.Angular.CentralDerivativeSource

/-! # The collective derivative contribution to the localized common curl -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Moving
  YauGap.Recovery YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

set_option maxHeartbeats 900000 in
theorem actual_common_cutoff_curl_cost (B : Transport.Range S c C T) {t h : ℝ}
    (ht : t ∈ Ioc 0 T) (hh : h ∈ Ioc 0 1) (hsmall : h*t ≤ 1)
    {H : Amb n → ℝ} {dH : Amb n → Amb n} (hH : VolumeHOne H dH)
    (F : SmoothRankThreeFields n) (hF : TangentRankThree F.val) :
    let μ := (weighted ρ).restrict (centralBand c C s S.scale t)
    let E := commonCutoffRootCost S dH
    Integrable E μ ∧
    (∫ x,S.weight x*⟪wedgeRankThree (dH x) (complement A x),F.val x⟫_ℝ ∂μ)^2 ≤
      4*Components.traceConstant C*s*h^(49/100 : ℝ)*(∫ x,E x ∂μ)*
        ‖rankThreeSobolevJet n (h*t) F‖^2 := by
  intro μ E
  let W := S.weight
  let Cw := ∑ i ∈ S.indices, S.c i*(S.component i).M^4
  have hCw : 0 ≤ Cw := Finset.sum_nonneg fun i hi =>
    mul_nonneg (S.positive i hi).le (pow_nonneg (S.component i).M_nonneg _)
  obtain ⟨hW₀,hWm,hWb⟩ := S.weight_bounded B.hs.le
  have hW : ∀ᵐ x ∂weighted ρ, 0 ≤ W x ∧ W x ≤ Cw := hWb.mono fun x hx => ⟨hW₀ x,hx⟩
  obtain ⟨hi,hBound⟩ := actual_central_cutoff_wedge_cost hn p pair hH hCw hWm hW
    (smoothRankThree F).continuous (centralBand c C s S.scale t)
  have hE : 0 ≤ ∫ x,E x ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae (s := centralBand c C s S.scale t) pair.2.2.1.2.1] with x hx
    exact mul_nonneg (hW₀ x) ((pair.2.2.2 x hx).2.1.2.2.1 _)
  have hV : 0 ≤ ∫ x,W x*‖F.val x‖^2 ∂μ := integral_nonneg fun x => mul_nonneg (hW₀ x) (sq_nonneg _)
  have hBound' : |∫ x,W x*⟪wedgeRankThree (dH x) (complement A x),F.val x⟫_ℝ ∂μ| ≤
      2*Real.sqrt (∫ x,E x ∂μ)*Real.sqrt (∫ x,W x*‖F.val x‖^2 ∂μ) := hBound
  have hSq := pow_le_pow_left₀ (abs_nonneg _) hBound' 2
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt hE,Real.sq_sqrt hV] at hSq
  refine ⟨hi,hSq.trans ?_⟩
  have hTr := common_rank_three_trace B ht hh hsmall F hF
  convert (mul_le_mul_of_nonneg_left hTr (by positivity : 0 ≤ (2:ℝ)^2 * (∫ x,E x ∂μ))) using 1 <;> ring

end YauGap.Geometry
