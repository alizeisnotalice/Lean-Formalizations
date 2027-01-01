module

public import Gap.Endpoint.WeakRankThreeTrace
public import Gap.Recovery.PerturbationWedge
public import Gap.Angular.WeakSobolevTangency
public import Gap.Angular.LocalWedgePairing

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

set_option maxHeartbeats 750000 in
/-- The (e,dm) normal wedge in (P:26) is bounded by the
intrinsic derivative of the multiplier and the positive heat
primitive of the actual squared marker residual. -/
theorem actual_residual_normal_wedge_cost {n : ℕ} (hn : 0 < n)
    {ρ e m : Amb n → ℝ} {A : Amb n → End n} {dm : Amb n → Amb n}
    (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (he : MemLp e 2 (weighted ρ)) (hm : VolumeHOne m dm)
    (hE : Integrable (fun x => ⟪A x (dm x),dm x⟫_ℝ) (weighted ρ))
    {t B : ℝ} (ht : 0 < t) (hB : 0 ≤ B)
    (hHeat : ∀ᵐ x ∂round n, positiveHeatPrimitive n t (fun y => ρ y*e y^2) x ≤
      ENNReal.ofReal B)
    {Y : Amb n → RankThree n} (hY : ContDiff ℝ ∞ Y) (hTan : TangentRankThree Y) :
    |∫ x, (ρ x*e x)*⟪Y x,Geometry.wedgeRankThree (dm x) (complement A x)⟫_ℝ ∂round n| ≤
      Real.sqrt (2*∫ x,⟪A x (dm x),dm x⟫_ℝ ∂weighted ρ) *
        Real.sqrt ((B/(1-Real.exp (-1)))*
          ∫ x,t⁻¹*‖Y x‖^2+2*rankThreeGradientSq Y x ∂round n) := by
  let μ := round n
  let τ := weighted ρ
  let E x := ⟪A x (dm x),dm x⟫_ℝ
  let q x := Real.sqrt (2*E x)
  let U x := |e x| *‖Y x‖
  let R x := e x*⟪Y x,Geometry.wedgeRankThree (dm x) (complement A x)⟫_ℝ
  let P x := ρ x*e x^2
  let hAC := Measure.absolutelyContinuous_of_le_smul p.weighted_le
  have hsupp : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt n := hAC.ae_le (round_support n)
  have hAd := h.2.2.1.2.2.2.1
  have hE₀ : ∀ᵐ x ∂τ, 0 ≤ E x := hAd.mono fun x hx => hx.2.2.1 _
  have hq₂ : ∀ᵐ x ∂τ, q x^2=2*E x :=
    hE₀.mono fun x hx => Real.sq_sqrt (mul_nonneg (by norm_num) hx)
  have hq : MemLp q 2 τ :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      (hE.aestronglyMeasurable.const_mul 2))).mpr
      ((hE.const_mul 2).congr (hq₂.mono fun _ hx => hx.symm))
  obtain ⟨M,hM⟩ := norm_ae_bounded_round hsupp hY.continuous.continuousOn
  have hU : MemLp U 2 τ := by
    apply (he.norm.const_mul M).mono'
      ((continuous_abs.comp_aestronglyMeasurable he.aestronglyMeasurable).mul hY.continuous.aestronglyMeasurable.norm)
    filter_upwards [hM] with x hx
    change ‖|e x| *‖Y x‖‖ ≤ M*‖e x‖
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)),Real.norm_eq_abs (e x),mul_comm]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hTanM : ∀ᵐ x ∂τ, ⟪dm x,x⟫_ℝ = 0 :=
    hAC.ae_le (volumeHOne_gradient_tangent hn hm)
  have hDom : ∀ᵐ x ∂τ, |R x| ≤ q x*U x := by
    filter_upwards [hsupp,hAd,hTanM] with x hx hax hdx
    have hw := Real.sqrt_le_sqrt (wedgeRankThree_complement_normSq_le hn hx hdx hax)
    rw [Real.sqrt_sq (norm_nonneg _)] at hw
    change |e x*⟪Y x,Geometry.wedgeRankThree (dm x) (complement A x)⟫_ℝ| ≤ _
    rw [abs_mul]
    exact ((mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _)))
      (abs_nonneg _))).trans_eq (by unfold q U E; ring)
  have hRm : AEStronglyMeasurable R τ :=
    he.aestronglyMeasurable.mul (hY.continuous.aestronglyMeasurable.inner
      (continuous_wedgeRankThree.comp_aestronglyMeasurable
        ((hm.2.1.aestronglyMeasurable.mono_ac hAC).prodMk
          (continuous_complement h.2.1.continuous).aestronglyMeasurable)))
  have hqU := hq.integrable_mul hU
  have hRI : Integrable R τ := hqU.mono' hRm (hDom.mono fun x hx => Real.norm_eq_abs (R x) ▸ hx)
  have hRaw : |∫ x,R x ∂τ| ≤ Real.sqrt (∫ x,q x^2 ∂τ)*Real.sqrt (∫ x,U x^2 ∂τ) := by
    apply abs_integral_le_integral_abs.trans
    refine (integral_mono_ae hRI.abs hqU hDom).trans ?_
    have hh := integral_abs_mul_le_sqrt_mul_sqrt hq hU
    have hq₀ (x : Amb n) : 0 ≤ q x := Real.sqrt_nonneg _
    have hU₀ (x : Amb n) : 0 ≤ U x := mul_nonneg (abs_nonneg _) (norm_nonneg _)
    simpa only [abs_of_nonneg (hq₀ _),abs_of_nonneg (hU₀ _),Pi.mul_apply] using hh
  have hqEq : (∫ x,q x^2 ∂τ) = 2*∫ x,E x ∂τ := by
    rw [← integral_const_mul]
    exact integral_congr_ae hq₂
  have hUEq : (∫ x,U x^2 ∂τ) = ∫ x,P x*‖Y x‖^2 ∂μ := by
    rw [weighted_integral_eq_mul h]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    simp only [U,P,mul_pow,sq_abs,mul_assoc]
  have hREq : (∫ x,R x ∂τ) = ∫ x,(ρ x*e x)*⟪Y x,Geometry.wedgeRankThree (dm x) (complement A x)⟫_ℝ ∂μ := by
    rw [weighted_integral_eq_mul h]
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => by simp only [R,mul_assoc]
  have hP : Integrable P μ := by
    let _ : IsProbabilityMeasure τ := h.2.2.1.1
    have he' := he.integrable_sq
    have hp : Integrable (fun x => (ENNReal.ofReal (ρ x)).toReal • e x^2) μ :=
      (integrable_withDensity_iff_integrable_smul' ((h.1.continuous.measurable).ennreal_ofReal)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp he'
    refine hp.congr ((round_support n).mono fun x hx => ?_)
    change (ENNReal.ofReal (ρ x)).toReal*e x^2 = P x
    rw [ENNReal.toReal_ofReal (h.2.2.2 x hx).1.le]
  have hP₀ : ∀ᵐ x ∂μ, 0 ≤ P x := (round_support n).mono fun x hx =>
    mul_nonneg (h.2.2.2 x hx).1.le (sq_nonneg _)
  have hT := round_positive_trace_rankThree_integrable hn hP hP₀ ht hB hHeat hY hTan
  rw [hREq,hqEq,hUEq] at hRaw
  exact hRaw.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hT) (Real.sqrt_nonneg _))

end YauGap.Endpoint
