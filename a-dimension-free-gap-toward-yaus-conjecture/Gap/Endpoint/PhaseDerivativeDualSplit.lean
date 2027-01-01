module

public import Gap.Endpoint.CommonWeakWedgeCharge
public import Gap.Endpoint.WeakChargeSum
public import Gap.Endpoint.PhaseDifferentiatedSource

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T t r : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 650000 in
/-- The tested normal wedge is an integrable physical linear functional
of the weak first derivative at each fixed stress and smooth test. -/
theorem phase_normal_wedge_integrable (pair : SmoothPair ρ A)
    {d : Amb n → Amb n} (hd : MemLp d 2 (round n))
    {Y : Amb n → RankThree n} (hY : Continuous Y) :
    Integrable (fun x => ρ x*⟪Y x,Geometry.wedgeRankThree (d x) (complement A x)⟫_ℝ) (round n) := by
  let μ := round n
  let V x := complement A x
  let W x := ρ x*⟪Y x,Geometry.wedgeRankThree (d x) (V x)⟫_ℝ
  let Q x := 2*(‖ρ x‖*‖Y x‖*Real.sqrt (hsSq (V x)))
  have hV : Continuous V := continuous_complement pair.2.1.continuous
  have hW : AEStronglyMeasurable W μ := pair.1.continuous.aestronglyMeasurable.mul
    (hY.aestronglyMeasurable.inner (continuous_wedgeRankThree.comp_aestronglyMeasurable
      (hd.aestronglyMeasurable.prodMk hV.aestronglyMeasurable)))
  have hQ : Continuous Q :=
    ((pair.1.continuous.norm.mul hY.norm).mul (Real.continuous_sqrt.comp
      (((tensorCoordinatesCLM n).continuous.comp hV).norm.pow 2))).const_mul 2
  have hQi : MemLp Q 2 μ := memLp_roundSupport (round_support n) hQ
  refine (hQi.integrable_mul hd.norm).mono' hW (Eventually.of_forall fun x => ?_)
  change |W x| ≤ Q x*‖d x‖
  unfold W Q
  rw [abs_mul,← Real.norm_eq_abs]
  calc
    _ ≤ ‖ρ x‖*(‖Y x‖*(2*‖d x‖*Real.sqrt (hsSq (V x)))) :=
      mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (wedgeRankThree_norm_le (d x) (V x)) (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

/-- The frequency-independent common trace is applied to the actual
amplitude derivative alone. The phase derivative is retained as a
separate projected normal-wedge dual cost. -/
theorem phase_split_normal_wedge_dual
    {S : CommonPhysicalSources hn p pair s ι} (B : Transport.Range S c C T)
    (ht : t ∈ Ioc 0 T) (hr : r ∈ Ioc 0 1) (hsmall : r*t ≤ 1)
    {d d₀ d₁ : Amb n → Amb n} (hSplit : d =ᵐ[round n] d₀+d₁)
    (h₀ : MemLp d₀ 2 (round n)) (h₁ : MemLp d₁ 2 (round n))
    (hTan : ∀ᵐ x ∂round n, ⟪d₀ x,x⟫_ℝ = 0)
    (hBand : ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s S.scale t → d₀ x = 0)
    (hZero : ∀ᵐ x ∂weighted ρ, S.weight x = 0 → d₀ x = 0)
    (hF : Integrable (currentFisher A d₀ S.weight) (weighted ρ))
    (Y : SmoothRankThreeFields n) (hY : TangentRankThree Y.val) :
    let K := (2*Components.traceConstant C)*s*r^(49/100:ℝ)
    let M := ‖rankThreeSobolevJet n (r*t) Y‖
    |∫ x,ρ x*⟪Y.val x,Geometry.wedgeRankThree (d x) (complement A x)⟫_ℝ ∂round n| ≤
      Real.sqrt (K*(∫ x,currentFisher A d₀ S.weight x ∂weighted ρ))*M+
        |∫ x,ρ x*⟪Y.val x,Geometry.wedgeRankThree (d₁ x) (complement A x)⟫_ℝ ∂round n| := by
  let μ := round n
  let P (v : Amb n → Amb n) x := ρ x*⟪Y.val x,Geometry.wedgeRankThree (v x) (complement A x)⟫_ℝ
  have h := common_weak_wedge_dual B ht hr hsmall h₀ hTan hBand hZero hF Y hY
  have hI₀ := phase_normal_wedge_integrable pair h₀ (smoothRankThree Y).continuous
  have hI₁ := phase_normal_wedge_integrable pair h₁ (smoothRankThree Y).continuous
  have hEq : (∫ x,P d x ∂μ) = (∫ x,P d₀ x ∂μ)+(∫ x,P d₁ x ∂μ) := by
    rw [← integral_add hI₀ hI₁]
    apply integral_congr_ae
    filter_upwards [hSplit] with x hx
    change P d x=P d₀ x+P d₁ x
    unfold P
    rw [hx,Pi.add_apply,show Geometry.wedgeRankThree (d₀ x+d₁ x) (complement A x)=
      Geometry.wedgeRankThree (d₀ x) (complement A x)+Geometry.wedgeRankThree (d₁ x) (complement A x) from
        (wedgeTensorFirstLinear (complement A x)).map_add _ _,inner_add_right,mul_add]
  change |∫ x,P d x ∂μ| ≤ _
  rw [hEq]
  exact (abs_add_le _ _).trans (add_le_add h le_rfl)

/-- The parallel current decomposition keeps the differentiated phase
out of the short-time Fisher factor. -/
theorem phase_split_current_dual {S : CommonPhysicalSources hn p pair s ι}
    (B : Transport.Range S c C T) (ht : t ∈ Ioc 0 T) (hr : r ∈ Ioc 0 1)
    {d d₀ d₁ : Amb n → Amb n} (hSplit : d =ᵐ[round n] d₀+d₁)
    (h₀ : MemLp d₀ 2 (round n)) (h₁ : MemLp d₁ 2 (round n))
    (hBand : ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s S.scale t → d₀ x = 0)
    (hZero : ∀ᵐ x ∂weighted ρ, S.weight x = 0 → d₀ x = 0)
    (hF : Integrable (currentFisher A d₀ S.weight) (weighted ρ))
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) :
    let K := Components.traceConstant C*s*r^(49/100:ℝ)
    |roundVectorPair n (weakChargeCurrent ρ A d) Y| ≤
      Real.sqrt (K*(∫ x,currentFisher A d₀ S.weight x ∂weighted ρ))*RankOne.hOne (r*t) Y+
        |roundVectorPair n (weakChargeCurrent ρ A d₁) Y| := by
  have hAC := Measure.absolutelyContinuous_of_le_smul p.weighted_le
  have h := common_weak_current_dual B ht hr (h₀.aestronglyMeasurable.mono_ac hAC) hBand hZero hF
    Y hY hTan
  have hEq : roundVectorPair n (weakChargeCurrent ρ A d) Y =
      roundVectorPair n (weakChargeCurrent ρ A d₀) Y+
      roundVectorPair n (weakChargeCurrent ρ A d₁) Y :=
    (integral_congr_ae (hSplit.mono fun x hx =>
      congrArg (fun q : Amb n => ⟪ρ x • A x q,Y x⟫_ℝ) hx)).trans
        (weakCurrentPair_add p pair h₀ h₁ hY.continuous)
  change |roundVectorPair n (weakChargeCurrent ρ A d) Y| ≤ _
  rw [hEq]
  exact (abs_add_le _ _).trans (add_le_add h le_rfl)

end YauGap.Endpoint
