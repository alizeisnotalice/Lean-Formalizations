module

public import Gap.Endpoint.ActualResidualWedgeCost
public import Gap.Geometry.CommonRankThreeTrace
public import Gap.Geometry.CommonWeakCurrent
public import Gap.Angular.WeakCurlProductRule

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T t r : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 950000 in
/-- The sampled normal wedge in the bare-source part of (P:26)
uses the actual common restricted law and its intrinsic Fisher
budget. The short heat exponent is independent of the input dimension. -/
theorem common_weak_wedge_dual
    {S : CommonPhysicalSources hn p pair s ι} (B : Transport.Range S c C T)
    (ht : t ∈ Ioc 0 T) (hr : r ∈ Ioc 0 1) (hsmall : r*t ≤ 1) {d : Amb n → Amb n}
    (hd : MemLp d 2 (round n))
    (hTang₀ : ∀ᵐ x ∂round n, ⟪d x,x⟫_ℝ = 0)
    (hSupp : ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s S.scale t → d x = 0)
    (hZero : ∀ᵐ x ∂weighted ρ, S.weight x = 0 → d x = 0)
    (hBudget : Integrable (currentFisher A d S.weight) (weighted ρ))
    (Y : SmoothRankThreeFields n) (hY : TangentRankThree Y.val) :
    |∫ x,ρ x*⟪Y.val x,Geometry.wedgeRankThree (d x) (complement A x)⟫_ℝ ∂round n| ≤
      Real.sqrt ((2*Components.traceConstant C)*s*r^(49/100:ℝ)*
        (∫ x,currentFisher A d S.weight x ∂weighted ρ))*‖rankThreeSobolevJet n (r*t) Y‖ := by
  let μ := round n
  let τ := weighted ρ
  let U := centralBand c C s S.scale t
  let J := (∫ x,currentFisher A d S.weight x ∂τ)
  let q x := Real.sqrt (2*currentFisher A d S.weight x)
  let ψ x := U.indicator (fun y => Real.sqrt (S.weight y)*‖Y.val y‖) x
  let L x := ⟪Y.val x,Geometry.wedgeRankThree (d x) (complement A x)⟫_ℝ
  let K := Components.traceConstant C*s*r^(49/100:ℝ)
  have hSupport := pair.2.2.1.2.1
  have hA := pair.2.2.1.2.2.2.1
  have hW := S.weight_bounded B.hs.le
  have hF₀ : ∀ᵐ x ∂τ, 0 ≤ currentFisher A d S.weight x := hA.mono fun x hx =>
    div_nonneg (hx.2.2.1 _) (hW.1 x)
  have hJ₀ : 0 ≤ J := integral_nonneg_of_ae hF₀
  have hq₂ : ∀ᵐ x ∂τ, q x^2=2*currentFisher A d S.weight x := hF₀.mono fun _ hx =>
    Real.sq_sqrt (mul_nonneg (by norm_num) hx)
  have hq : MemLp q 2 τ := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable (hBudget.aestronglyMeasurable.const_mul 2))).mpr
      ((hBudget.const_mul 2).congr (hq₂.mono fun _ hx => hx.symm))
  have hUM := Transport.band_measurable S B.hs.le c C t
  have hYc := (smoothRankThree Y).continuous
  have hVm : AEStronglyMeasurable ψ τ :=
    ((Real.continuous_sqrt.comp_aestronglyMeasurable hW.2.1).mul hYc.aestronglyMeasurable.norm).indicator hUM
  have hψ₂ : ∀ x, ψ x^2 = U.indicator (fun y => S.weight y*‖Y.val y‖^2) x := by
    intro x
    by_cases hx : x ∈ U
    · simp only [ψ,Set.indicator_of_mem hx,mul_pow,Real.sq_sqrt (hW.1 _)]
    · simp only [ψ,Set.indicator_of_notMem hx,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
  have hYi : Integrable (fun x => ‖Y.val x‖^2) τ := pair.2.2.1.integrable (hYc.norm.pow 2)
  have hψ : MemLp ψ 2 τ := by
    apply (memLp_two_iff_integrable_sq hVm).mpr
    have hm : ∀ᵐ x ∂τ, ‖S.weight x‖ ≤ ∑ i ∈ S.indices, S.c i*(S.component i).M^4 :=
      hW.2.2.mono fun x hx => by
        rw [Real.norm_of_nonneg (hW.1 x)]
        exact hx
    exact ((hYi.bdd_mul hW.2.1 hm).indicator hUM).congr (ae_of_all _ fun x => (hψ₂ x).symm)
  let hAC := Measure.absolutelyContinuous_of_le_smul p.weighted_le
  have hDm := (hd.aestronglyMeasurable.mono_ac hAC)
  have hTang : ∀ᵐ x ∂τ, ⟪d x,x⟫_ℝ = 0 := hAC.ae_le hTang₀
  have hWedgeZero (x : Amb n) : Geometry.wedgeRankThree 0 (complement A x) = 0 :=
    (wedgeTensorFirstLinear (complement A x)).map_zero
  have hDom : ∀ᵐ x ∂τ, |L x| ≤ q x*ψ x := by
    filter_upwards [hSupp,hZero,hSupport,hA,hTang] with x hOut hZ hx hxA hxT
    by_cases hxU : x ∈ U
    · have hW₀ := hW.1 x
      rcases hW₀.eq_or_lt with h0 | h0
      · have hz := hZ h0.symm
        simp [L,hz,hWedgeZero,ψ,Set.indicator_of_mem hxU,h0.symm]
      · have hw := Real.sqrt_le_sqrt (wedgeRankThree_complement_normSq_le hn hx hxT hxA)
        rw [Real.sqrt_sq (norm_nonneg _)] at hw
        refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans_eq ?_)
        change ‖Y.val x‖*Real.sqrt (2*⟪A x (d x),d x⟫_ℝ) =
          Real.sqrt (2*(⟪A x (d x),d x⟫_ℝ/S.weight x))*U.indicator (fun y => Real.sqrt (S.weight y)*‖Y.val y‖) x
        rw [Set.indicator_of_mem hxU,← mul_assoc,← Real.sqrt_mul
          (mul_nonneg (by norm_num) (div_nonneg (hxA.2.2.1 _) hW₀))]
        rw [show 2*(⟪A x (d x),d x⟫_ℝ/S.weight x)*S.weight x = 2*⟪A x (d x),d x⟫_ℝ by
          field_simp [h0.ne']]
        ring
    · have hz := hOut hxU
      simp [L,hz,hWedgeZero,ψ,Set.indicator_of_notMem hxU]
  have hLm : AEStronglyMeasurable L τ := hYc.aestronglyMeasurable.inner
    (continuous_wedgeRankThree.comp_aestronglyMeasurable
      (hDm.prodMk (continuous_complement pair.2.1.continuous).aestronglyMeasurable))
  have hqp : Integrable (fun x => q x*ψ x) τ := hq.integrable_mul hψ
  have hLI := hqp.mono' hLm (hDom.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)
  have hAbs : |∫ x,L x ∂τ| ≤ Real.sqrt (∫ x,q x^2 ∂τ)*Real.sqrt (∫ x,ψ x^2 ∂τ) := by
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae hLI.abs hqp hDom).trans ?_)
    have hq₀ (x : Amb n) : 0 ≤ q x := Real.sqrt_nonneg _
    have hψ₀ (x : Amb n) : 0 ≤ ψ x := Set.indicator_nonneg (fun x _ => by positivity) _
    simpa only [Pi.mul_apply,abs_of_nonneg (hq₀ _),abs_of_nonneg (hψ₀ _)] using integral_abs_mul_le_sqrt_mul_sqrt hq hψ
  have hEq₁ : (∫ x,q x^2 ∂τ) = 2*J := by
    rw [← integral_const_mul]
    exact integral_congr_ae hq₂
  have hEq₂ : (∫ x,ψ x^2 ∂τ) = ∫ x in U,S.weight x*‖Y.val x‖^2 ∂τ := by
    rw [← integral_indicator hUM]
    exact integral_congr_ae (ae_of_all _ hψ₂)
  have hEq₃ := weighted_integral_eq_mul pair L
  rw [hEq₁,hEq₂,hEq₃] at hAbs
  change _ ≤ _ at hAbs
  have hTrace := common_rank_three_trace B ht hr hsmall Y hY
  have hK : 0 ≤ K :=
    mul_nonneg (mul_nonneg (Components.traceConstant_nonneg (B.hc.trans_le B.hcc).le) B.hs.le)
      (Real.rpow_nonneg hr.1.le _)
  have hh := Real.sqrt_le_sqrt hTrace
  rw [Real.sqrt_mul hK,Real.sqrt_sq (norm_nonneg _)] at hh
  refine hAbs.trans ((mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [← mul_assoc,← Real.sqrt_mul (mul_nonneg (by norm_num) hJ₀)]
  unfold K
  congr 1
  congr 1
  ring

end YauGap.Endpoint
