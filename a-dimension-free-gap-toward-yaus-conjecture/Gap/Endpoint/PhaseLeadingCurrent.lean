module

public import Gap.Endpoint.WeakChargeSum
public import Gap.Geometry.CommonWeakCurrent

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T t r : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- The corrected leading current, with the exact weak derivative of
the normalized multiplier kept as a second physical source. -/
theorem phase_leading_current_corrected_bound
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    {l : ℝ} (hs : 0 ≤ s) (hl : 0 < l)
    {f ξ : Amb n → ℝ} {dm dξ : Amb n → Amb n}
    (hf : ContDiff ℝ ∞ f) (hξ : VolumeHOne ξ dξ)
    {N K : ℝ} (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hξB : ∀ᵐ x ∂round n, |ξ x| ≤ N)
    (y : RoundDomain n) (hCharge : ∀ᵐ x ∂round n, s*roundH2D n y x = ρ x*f x)
    (hGrad : ∀ᵐ x ∂round n, dm x-ξ x • gradS f x=f x • dξ x)
    (E : Set (Amb n)) (hE : MeasurableSet E)
    (hSupp : ∀ᵐ x ∂round n, x ∉ E → ξ x=0 ∧ dξ x=0)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0)
    (hMul : (∫ x,‖dξ x‖^2*‖Y x‖^2 ∂round n) ≤ K*roundFieldCost n l Y) :
    |roundVectorPair n (weakChargeCurrent ρ A dm) Y| ≤
      (Real.sqrt (2*(K+N^2))*Real.sqrt (∫ x in E,‖roundGraphCorrectedTensor A pair.2.1.continuous s y x‖^2 ∂round n)+
        s*N*Real.sqrt l*Real.sqrt (∫ x in E,‖roundH2Gradient y x‖^2 ∂round n))*
          Real.sqrt (roundFieldCost n l Y)+
        |roundVectorPair n (weakChargeCurrent ρ A (fun x => f x • dξ x)) Y| := by
  let μ := round n
  let d x := f x • dξ x
  let p₀ x := ξ x • gradS f x
  have hJet : VolumeHOne f (gradS f) := by
    refine ⟨memLp_roundSupport (round_support n) hf.continuous,
      memLp_roundSupport (round_support n) (contDiff_gradS hf).continuous,
      fun _ => f,fun _ => hf,?_ ,?_⟩ <;> simp
  have hFull := weak_graph_current_multiplier_local_cost hn pair hs hl hN hK y
    hJet hCharge hξ hξB E hE hSupp hY hTan hMul
  obtain ⟨Kf,hKf⟩ := norm_ae_bounded_round (round_support n) hf.continuous.continuousOn
  have hDf : MemLp d 2 μ := memLp_round_bdd_smul hf.continuous.aestronglyMeasurable hξ.2.1
    (hKf.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)
  have hPx : MemLp p₀ 2 μ := memLp_round_bdd_smul hξ.1.aestronglyMeasurable hJet.2.1 hξB
  have hA : dm =ᵐ[μ] p₀+d := hGrad.mono fun x hx => by
    change dm x = ξ x • gradS f x+f x • dξ x
    exact (sub_eq_iff_eq_add.mp hx).trans (add_comm _ _)
  have hSplit : roundVectorPair n (weakChargeCurrent ρ A dm) Y =
      roundVectorPair n (weakChargeCurrent ρ A p₀) Y + roundVectorPair n (weakChargeCurrent ρ A d) Y := by
    rw [← weakCurrentPair_add p pair hPx hDf hY.continuous]
    exact integral_congr_ae (hA.mono fun x hx =>
      congrArg (fun q : Amb n => ⟪ρ x • A x q,Y x⟫_ℝ) hx)
  have hMain : (roundVectorPair n (weakChargeCurrent ρ A p₀) Y) =
      (∫ x, ξ x*⟪ρ x • A x (gradS f x),Y x⟫_ℝ ∂μ) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change ⟪ρ x • A x (ξ x • gradS f x),Y x⟫_ℝ = _
      rw [map_smul,smul_comm,real_inner_smul_left]
  change |roundVectorPair n (weakChargeCurrent ρ A dm) Y| ≤ _
  rw [hSplit,hMain]
  exact (abs_add_le _ _).trans (add_le_add hFull le_rfl)

/-- The leading-source current bound with the common short-time
Fisher estimate on the whole differentiated multiplier. -/
theorem phase_leading_current_bound
    {S : CommonPhysicalSources hn p pair s ι} (B : Transport.Range S c C T)
    (ht : t ∈ Ioc 0 T) (hr : r ∈ Ioc 0 1)
    {f ξ : Amb n → ℝ} {dm dξ : Amb n → Amb n}
    (hf : ContDiff ℝ ∞ f) (hξ : VolumeHOne ξ dξ)
    {N K : ℝ} (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hξB : ∀ᵐ x ∂round n, |ξ x| ≤ N)
    (y : RoundDomain n) (hCharge : ∀ᵐ x ∂round n, s*roundH2D n y x = ρ x*f x)
    (hGrad : ∀ᵐ x ∂round n, dm x-ξ x • gradS f x=f x • dξ x)
    (E : Set (Amb n)) (hE : MeasurableSet E)
    (hSupp : ∀ᵐ x ∂round n, x ∉ E → ξ x=0 ∧ dξ x=0)
    (hBand : ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s S.scale t → f x • dξ x = 0)
    (hZero : ∀ᵐ x ∂weighted ρ, S.weight x = 0 → f x • dξ x = 0)
    (hBudget : Integrable (currentFisher A (fun x => f x • dξ x) S.weight) (weighted ρ))
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0)
    (hMul : (∫ x,‖dξ x‖^2*‖Y x‖^2 ∂round n) ≤ K*roundFieldCost n (r*t) Y) :
    let l := r*t
    let J := ∫ x,currentFisher A (fun x => f x • dξ x) S.weight x ∂weighted ρ
    |roundVectorPair n (weakChargeCurrent ρ A dm) Y| ≤
      (Real.sqrt (2*(K+N^2))*Real.sqrt (∫ x in E,‖roundGraphCorrectedTensor A pair.2.1.continuous s y x‖^2 ∂round n)+
        s*N*Real.sqrt l*Real.sqrt (∫ x in E,‖roundH2Gradient y x‖^2 ∂round n)+
        Real.sqrt (Components.traceConstant C*s*r^(49/100:ℝ)*J))*Real.sqrt (roundFieldCost n l Y) := by
  let μ := round n
  let l := r*t
  let d x := f x • dξ x
  let J := ∫ x,currentFisher A d S.weight x ∂weighted ρ
  have hMain := phase_leading_current_corrected_bound (pair := pair) hn p B.hs.le (mul_pos hr.1 ht.1)
    hf hξ hN hK hξB y hCharge hGrad E hE hSupp hY hTan hMul
  obtain ⟨Kf,hKf⟩ := norm_ae_bounded_round (round_support n) hf.continuous.continuousOn
  have hDf : MemLp d 2 μ := memLp_round_bdd_smul hf.continuous.aestronglyMeasurable hξ.2.1
    (hKf.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)
  have hAC := Measure.absolutelyContinuous_of_le_smul p.weighted_le
  have hRaw := common_weak_current_dual B ht hr (hDf.aestronglyMeasurable.mono_ac hAC) hBand hZero hBudget
  have hRank : RankOne.hOne l Y = Real.sqrt (roundFieldCost n l Y) := by
    unfold RankOne.hOne roundFieldCost
    have hYD : Integrable (fun x => hsSq (covD Y x)) μ := (isotropic_round_stress hn).integrable
      (RankOne.cont_hsSq hY)
    have hYI : Integrable (fun x => ‖Y x‖^2) μ := (isotropic_round_stress hn).integrable
      (hY.continuous.norm.pow 2)
    rw [integral_add (hYI.const_mul _) hYD,integral_const_mul,add_comm]
  have hRest := hRaw Y hY hTan
  change |roundVectorPair n (weakChargeCurrent ρ A d) Y| ≤
    Real.sqrt (Components.traceConstant C*s*r^(49/100:ℝ)*J)*RankOne.hOne l Y at hRest
  rw [hRank] at hRest
  exact hMain.trans ((add_le_add le_rfl hRest).trans_eq (by ring))

end YauGap.Endpoint
