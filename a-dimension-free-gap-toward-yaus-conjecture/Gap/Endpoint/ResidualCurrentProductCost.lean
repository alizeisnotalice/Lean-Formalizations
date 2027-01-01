module

public import Gap.Endpoint.ActualResidualWedgeCost
public import Gap.Endpoint.TangentMultiplier

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

private theorem stress_inner_abs_le {n : ℕ} {x u v : Amb n} {A : End n}
    (hA : Admissible x A) :
    |⟪A u,v⟫_ℝ| ≤ Real.sqrt (⟪A u,u⟫_ℝ)*‖v‖ := by
  let a := ⟪A u,u⟫_ℝ
  let b := ⟪A u,v⟫_ℝ
  let c := ⟪A v,v⟫_ℝ
  have hq (r : ℝ) : 0 ≤ a*(r*r)+(2*b)*r+c := by
    have h := hA.2.2.1 (r • u+v)
    have he : ⟪A v,u⟫_ℝ = b := by
      rw [hA.2.1]
      exact real_inner_comm _ _
    simp only [map_add,map_smul,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,he] at h
    change 0 ≤ _ at h
    unfold a b c
    nlinarith only [h]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  have hb : |b| ≤ Real.sqrt a * Real.sqrt c := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt (hA.2.2.1 _),Real.sq_sqrt (hA.2.2.1 _)]
    nlinarith only [hd]
  have hv : c ≤ ‖v‖^2 := by
    have hAv : ‖A v‖ ≤ ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (by simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right (Smoothing.admissible_norm_le hA) (norm_nonneg v)))
    exact (le_abs_self c).trans ((abs_real_inner_le_norm _ _).trans
      (by rw [pow_two]; exact mul_le_mul_of_nonneg_right hAv (norm_nonneg _)))
  exact hb.trans (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt hv).trans_eq (Real.sqrt_sq (norm_nonneg _))) (Real.sqrt_nonneg _))

set_option maxHeartbeats 750000 in
/-- The second term in the weak current product in (P:26).
The positive primitive costs the actual squared residual,
with the intrinsic derivative paid only on the multiplier. -/
theorem residual_current_product_cost {n : ℕ} (hn : 0 < n)
    {ρ e m : Amb n → ℝ} {A : Amb n → End n} {dm : Amb n → Amb n}
    (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (he : MemLp e 2 (weighted ρ)) (hm : VolumeHOne m dm)
    (hE : Integrable (fun x => ⟪A x (dm x),dm x⟫_ℝ) (weighted ρ))
    {t B : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hB : 0 ≤ B)
    (hHeat : ∀ᵐ x ∂round n, positiveHeatPrimitive n t (fun y => ρ y*e y^2) x ≤
      ENNReal.ofReal B)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) :
    |∫ x, (ρ x*e x)*⟪A x (dm x),Y x⟫_ℝ ∂round n| ≤
      Real.sqrt (∫ x,⟪A x (dm x),dm x⟫_ℝ ∂weighted ρ) *
        Real.sqrt ((3*B/(1-Real.exp (-1)))*roundFieldCost n t Y) := by
  let μ := round n
  let τ := weighted ρ
  let E x := ⟪A x (dm x),dm x⟫_ℝ
  let q x := Real.sqrt (E x)
  let U x := |e x| * ‖Y x‖
  let R x := e x*⟪A x (dm x),Y x⟫_ℝ
  let P x := ρ x*e x^2
  let β := 1-Real.exp (-1)
  let hAC := Measure.absolutelyContinuous_of_le_smul p.weighted_le
  have hsupp : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt n := hAC.ae_le (round_support n)
  have hAd := h.2.2.1.2.2.2.1
  have hE₀ : ∀ᵐ x ∂τ, 0 ≤ E x := hAd.mono fun x hx => hx.2.2.1 _
  have hq₂ : ∀ᵐ x ∂τ, q x^2=E x := hE₀.mono fun _ hx => Real.sq_sqrt hx
  have hq : MemLp q 2 τ := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hE.aestronglyMeasurable)).mpr
      (hE.congr (hq₂.mono fun _ hx => hx.symm))
  obtain ⟨M,hM⟩ := norm_ae_bounded_round hsupp hY.continuous.continuousOn
  have hU : MemLp U 2 τ := by
    apply (he.norm.const_mul M).mono'
      ((continuous_abs.comp_aestronglyMeasurable he.aestronglyMeasurable).mul
        hY.continuous.aestronglyMeasurable.norm)
    filter_upwards [hM] with x hx
    change ‖|e x| * ‖Y x‖‖ ≤ M*‖e x‖
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)),Real.norm_eq_abs (e x),mul_comm]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hDom : ∀ᵐ x ∂τ, |R x| ≤ q x*U x := by
    filter_upwards [hAd] with x hx
    change |e x*⟪A x (dm x),Y x⟫_ℝ| ≤ _
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (stress_inner_abs_le hx) (abs_nonneg _)).trans_eq (by unfold q U E; ring)
  have hApply : Continuous (fun z : End n × Amb n => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hA : AEStronglyMeasurable A τ := h.2.1.continuous.aestronglyMeasurable
  have hRm : AEStronglyMeasurable R τ :=
    he.aestronglyMeasurable.mul ((hApply.comp_aestronglyMeasurable
      (hA.prodMk (hm.2.1.aestronglyMeasurable.mono_ac hAC))).inner hY.continuous.aestronglyMeasurable)
  have hqU : Integrable (fun x => q x*U x) τ := hq.integrable_mul hU
  have hRI : Integrable R τ := hqU.mono' hRm (hDom.mono fun x hx => Real.norm_eq_abs (R x) ▸ hx)
  have hRaw : |∫ x,R x ∂τ| ≤ Real.sqrt (∫ x,q x^2 ∂τ)*Real.sqrt (∫ x,U x^2 ∂τ) := by
    apply abs_integral_le_integral_abs.trans
    refine (integral_mono_ae hRI.abs hqU hDom).trans ?_
    have hq₀ (x : Amb n) : 0 ≤ q x := Real.sqrt_nonneg _
    have hU₀ (x : Amb n) : 0 ≤ U x := mul_nonneg (abs_nonneg _) (norm_nonneg _)
    simpa only [abs_of_nonneg (hq₀ _),abs_of_nonneg (hU₀ _)] using integral_abs_mul_le_sqrt_mul_sqrt hq hU
  have hqEq : (∫ x,q x^2 ∂τ) = ∫ x,E x ∂τ := integral_congr_ae hq₂
  have hUEq : (∫ x,U x^2 ∂τ) = ∫ x,P x*‖Y x‖^2 ∂μ := by
    rw [weighted_integral_eq_mul h]
    exact integral_congr_ae (Eventually.of_forall fun _ => by simp only [U,P,mul_pow,sq_abs,mul_assoc])
  have hREq : (∫ x,R x ∂τ) = ∫ x,(ρ x*e x)*⟪A x (dm x),Y x⟫_ℝ ∂μ := by
    rw [weighted_integral_eq_mul h]
    exact integral_congr_ae (Eventually.of_forall fun _ => by simp only [R,mul_assoc])
  have hP : Integrable P μ := by
    let _ : IsProbabilityMeasure τ := h.2.2.1.1
    have hp : Integrable (fun x => (ENNReal.ofReal (ρ x)).toReal • e x^2) μ :=
      (integrable_withDensity_iff_integrable_smul' ((h.1.continuous.measurable).ennreal_ofReal)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp he.integrable_sq
    exact hp.congr ((round_support n).mono fun x hx => by
      change (ENNReal.ofReal (ρ x)).toReal*e x^2 = P x
      rw [ENNReal.toReal_ofReal (h.2.2.2 x hx).1.le])
  have hP₀ : ∀ᵐ x ∂μ, 0 ≤ P x := (round_support n).mono fun x hx =>
    mul_nonneg (h.2.2.2 x hx).1.le (sq_nonneg _)
  have hβ : 0 < β := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hT := round_integrable_multiplier_to_tangent hn ht ht₁ (div_nonneg hB hβ.le) hP
    (fun q hq => round_positive_trace_integrable hn hP hP₀ hq ht hB hHeat) hY hTan
  rw [hREq,hqEq,hUEq] at hRaw
  have hT' : (∫ x,P x*‖Y x‖^2 ∂μ) ≤ (3*B/β)*roundFieldCost n t Y :=
    hT.trans_eq (by ring)
  exact hRaw.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hT') (Real.sqrt_nonneg _))

end YauGap.Endpoint
