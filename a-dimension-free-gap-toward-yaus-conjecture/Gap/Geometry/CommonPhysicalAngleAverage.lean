module

public import Gap.Geometry.CommonPhysicalEarlyScoreBudget

/-! # The averaged projected normal score of the actual common law -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Moving YauGap.Endpoint YauGap.Heat
open scoped ENNReal TensorProduct InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1700000 in
theorem actual_common_normal_angle_average (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {t L C : ℝ} (ht : 0 < t) (hC : 0 < C) (htL : t ≤ L) (hL : L ≤ 2*cutoffTime t)
    (htU : 2*t ≤ S.U) (hCut : 4*cutoffTime t ≤ S.U) (htSmall : C*(2^52 : ℝ)*t^48 ≤ 1)
    (hSmall : C*(2^196 : ℝ)*t^36 ≤ 1) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {e : Amb n ⊗[ℝ] Amb n} (he : ‖e‖ = 1) (hv : S.scale t x ≤ C*s) :
    let v l := S.scale l x
    let J := ∫ l in Ioc t L,movingHeatTimeDensity t l*weakMovingHeatedAngle n (weighted ρ) A S.weight l x e
    let β := t*deriv v t-(49/100 : ℝ)*v t
    0 ≤ J ∧ 0 ≤ β ∧ ‖averagedWeakNormal n (weighted ρ) A S.weight t L x e‖^2 ≤ J*β := by
  intro v J β
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let α l := weakMovingHeatedAngle n τ A S.weight l x e
  let N l := ∫ y,normalHeatScore A l x y*S.weight y ∂τ
  let N' l := ∫ y,normalHeatScore A l x y*(S.weight y+S.correction l y) ∂τ
  let w := movingHeatTimeDensity t
  let U := Ioc t L
  let Z l := (w l*l) • lineComplement e (normalScoreVector n τ A S.weight l x)
  let F l := w l*α l
  let B l := w l*(l^2*N l)
  let W := ∑ i ∈ S.indices,S.c i*(S.component i).M^4
  have hW : MemLp S.weight 2 τ := MemLp.of_bound (S.weight_bounded hs.le).2.1 W
    ((S.weight_bounded hs.le).2.2.mono fun y hy => by
      rw [Real.norm_of_nonneg ((S.weight_bounded hs.le).1 y)]
      exact hy)
  have hWi := hW.integrable (by norm_num)
  have hW₀ : 0 ≤ᵐ[τ] S.weight := ae_of_all _ (S.weight_bounded hs.le).1
  have hPos (l : ℝ) (hl : 0 < l) : ∀ᵐ y ∂τ, 0 ≤ normalHeatScore A l x y := by
    filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1] with y hy hA
    exact div_nonneg (complement_pos hn hy hA _) (kernel_positive hn hl hx hy).le
  have hN₀ (l : ℝ) (hl : 0 < l) : 0 ≤ N l :=
    integral_nonneg_of_ae ((hPos l hl).mono fun y hy => mul_nonneg hy ((S.weight_bounded hs.le).1 y))
  have hα₀ (l : ℝ) (hl : 0 < l) : 0 ≤ α l := by
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1] with y hy
    exact mul_nonneg (mul_nonneg (kernel_positive hn hl hx hy).le ((S.weight_bounded hs.le).1 y))
      (projectedLineGap_and_normal_CS hn pair hy he (gradS (kernel n l x) y)).1
  have hNle (l : ℝ) (hl : l ∈ U) : N l ≤ N' l := by
    have h₀ := ht.trans hl.1
    have hlU : l < S.U := by linarith only [h₀,hl.2,hL,hCut]
    have hI := actual_common_weight_normal_score S hs h₀ hlU hx
    apply integral_mono_ae (normalHeatScore_integrable_mul hn pair h₀ hx hWi) hI.2.1
    filter_upwards [hPos l h₀] with y hy
    have hR : 0 ≤ S.correction l y := by
      unfold CommonPhysicalSources.correction
      exact Finset.sum_nonneg fun i hi => mul_nonneg (S.positive i hi).le (by
        dsimp [auxiliaryQuartic,commonAuxiliaryCorrectionCoeff,obstacleWeight]
        positivity)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hR) hy
  have hc := weak_score_time_continuous hn pair (L := L) ht hx hW e
  have hw : ContinuousOn w (Icc t L) := by
    exact continuousOn_const.div (continuous_id.pow _).continuousOn (fun l hl => pow_ne_zero _ (ht.trans_le hl.1).ne')
  have hw₀ (l : ℝ) (hl : 0 < l) : 0 ≤ w l := by unfold w movingHeatTimeDensity; positivity
  have hFi : IntegrableOn F U := (hw.mul hc.1).integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  have hBi : IntegrableOn B U :=
    (hw.mul (continuous_id.pow 2 |>.continuousOn.mul hc.2.1)).integrableOn_compact isCompact_Icc
      |>.mono_set Ioc_subset_Icc_self
  have hZi : IntegrableOn Z U :=
    ((hw.mul continuousOn_id).smul ((lineComplement e).continuous.comp_continuousOn hc.2.2)).integrableOn_compact
      isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  have hae := ae_restrict_mem (μ := volume) (s := U) measurableSet_Ioc
  have hF₀ : 0 ≤ᵐ[volume.restrict U] F :=
    hae.mono fun l hl => mul_nonneg (hw₀ l (ht.trans hl.1)) (hα₀ l (ht.trans hl.1))
  have hB₀ : 0 ≤ᵐ[volume.restrict U] B :=
    hae.mono fun l hl => mul_nonneg (hw₀ l (ht.trans hl.1)) (mul_nonneg (sq_nonneg _) (hN₀ l (ht.trans hl.1)))
  have hPt : ∀ᵐ l ∂volume.restrict U, ‖Z l‖^2 ≤ F l*B l := by
    filter_upwards [hae] with l hl
    have hWL := weak_projected_normal_score hn pair (ht.trans hl.1) hx hWi hW₀ he
    change ‖(w l*l) • _‖^2 ≤ (w l*α l)*(w l*(l^2*N l))
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    refine (mul_le_mul_of_nonneg_left hWL (sq_nonneg (w l*l))).trans_eq ?_
    change (w l*l)^2*(α l*N l) = _
    ring
  have hLin := actual_common_central_early_linear S hs ht hC htU hCut htSmall hSmall hx hv
  have hLvl := (hLin t ⟨ht,htL.trans hL⟩).1
  have hTemp := S.temporal hs hx ht htU
  have hV := S.scale_hasDerivAt hs hx ht (by linarith only [ht,htU])
  change HasDerivAt v _ t at hV
  have hLog := (hTemp.2.2 hLvl).1
  change (49/100 : ℝ) ≤ t*deriv (fun l => Real.log (v l)) t at hLog
  rw [(hV.log hTemp.1.ne').deriv,← hV.deriv] at hLog
  have hβ : 0 ≤ β := by
    have h := (le_div_iff₀ hTemp.1).mp (show (49/100 : ℝ) ≤ (t*deriv v t)/v t by
      convert hLog using 1
      ring)
    dsimp only [β]
    linarith only [h]
  have hEarly := actual_common_central_early_score_budget S hs ht hC htL hL htU hCut htSmall hSmall hx hv
  change (∫⁻ l in U,ENNReal.ofReal (w l*(l^2*N' l))) ≤ ENNReal.ofReal β at hEarly
  have hBB : (∫ l in U,B l) ≤ β := by
    apply (ENNReal.ofReal_le_ofReal_iff hβ).mp
    rw [ofReal_integral_eq_lintegral_ofReal hBi hB₀]
    refine le_trans ?_ hEarly
    apply lintegral_mono_ae
    filter_upwards [hae] with l hl
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hNle l hl) (sq_nonneg _))
      (hw₀ l (ht.trans hl.1))
  have hFF := integral_nonneg_of_ae hF₀
  exact ⟨hFF,hβ,(integral_norm_sq_le_score_product hZi hFi hBi hF₀ hB₀ hPt).trans
    (mul_le_mul_of_nonneg_left hBB hFF)⟩

end YauGap.Geometry
