module

public import Gap.Geometry.CommonWeakTangential
public import Gap.Geometry.CommonPhysicalEarlyLinear
public import Gap.Moving.EarlyTangentBudget
public import Gap.Endpoint.CommonScaleVolumeDensity

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace TensorProduct YauGap.Selection YauGap.Moving
  YauGap.Endpoint YauGap.Heat
open scoped ContDiff Topology TensorProduct

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1400000 in
theorem common_early_tangential_budget (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {t L C₀ : ℝ} (ht : 0 < t) (hC : 0 < C₀) (hL : L ≤ 2*cutoffTime t)
    (htU : 2*t ≤ Q.U) (hCut : 4*cutoffTime t ≤ Q.U)
    (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {e : Amb n ⊗[ℝ] Amb n} (he : ‖e‖ = 1)
    (hv : Q.scale t x ≤ C₀*s) :
    let τ := weighted ρ
    let E := commonRelativeStrain Q
    ‖∫ l in Ioc t L,(movingHeatTimeDensity t l*l) • lineComplement e (commonTangentialHeat Q l x)‖^2 ≤
      C₀*s*(∫ l in Ioc t L,movingHeatTimeDensity t l*l*stressHeatApply τ E l x) := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let U := Q.U
  let d := Q.density
  let v := Q.scale
  let m := fun l => saturatedScale s U heatCutoff d l x
  let W := Q.weight
  let E := commonRelativeStrain Q
  let w := movingHeatTimeDensity t
  let D := fun l => w l*l
  let H := fun l => stressHeatApply τ W l x
  let B := fun l => stressHeatApply τ E l x
  let T := fun l => commonTangentialHeat Q l x
  let J := Ioc t L
  let Z := fun l => D l • lineComplement e (T l)
  let F := fun l => D l*H l
  let G := fun l => D l*B l
  change ‖∫ l in J, Z l‖^2 ≤ C₀*s*∫ l in J, G l
  have hWi := commonWeight_integrable Q hs.le
  obtain ⟨hEi,hE₀,_⟩ := common_relative_strain Q hs
  have hPos (l : ℝ) (hl : 0 < l) : 0 ≤ H l ∧ 0 ≤ B l :=
    ⟨stressHeatApply_nonneg hn hl hx pair.2.2.1.2.1 (ae_of_all _ (Q.weight_bounded hs.le).1),
      stressHeatApply_nonneg hn hl hx pair.2.2.1.2.1 hE₀⟩
  have hc (f : Amb n → ℝ) (hf : Integrable f τ) :
      ContinuousOn (fun l => stressHeatApply τ f l x) (Icc t L) :=
    fun l hl => (heat_integral_hasDerivAt hn (ht.trans_le hl.1) hx pair.2.2.1.2.1 hf).continuousAt.continuousWithinAt
  have hw : ContinuousOn w (Icc t L) := continuousOn_const.div (continuous_id.pow 97).continuousOn
    (fun l hl => pow_ne_zero _ (ht.trans_le hl.1).ne')
  have hD : ContinuousOn D (Icc t L) := hw.mul continuousOn_id
  have hF : IntegrableOn F J := ((hD.mul (hc W hWi)).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hG : IntegrableOn G J := ((hD.mul (hc E hEi)).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hCont := common_tangential_heat_continuous Q hs (L := L) ht hx
  have hZc : ContinuousOn Z (Icc t L) := hD.smul ((lineComplement e).continuous.comp_continuousOn hCont)
  have hZ : IntegrableOn Z J := (hZc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hav := ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioc
  have hDp (l : ℝ) (hl : 0 < l) : 0 ≤ D l := by unfold D w movingHeatTimeDensity; positivity
  have hF₀ : 0 ≤ᵐ[volume.restrict J] F := hav.mono fun l hl =>
    mul_nonneg (hDp l (ht.trans hl.1)) (hPos l (ht.trans hl.1)).1
  have hG₀ : 0 ≤ᵐ[volume.restrict J] G := hav.mono fun l hl =>
    mul_nonneg (hDp l (ht.trans hl.1)) (hPos l (ht.trans hl.1)).2
  have hPoint : ∀ᵐ l ∂volume.restrict J, ‖Z l‖^2 ≤ F l*G l := by
    filter_upwards [hav] with l hl
    have hh := common_tangential_heat_sq Q hs (ht.trans hl.1) hx
    change ‖T l‖^2 ≤ H l*B l at hh
    change ‖D l • lineComplement e (T l)‖^2 ≤ (D l*H l)*(D l*B l)
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,show (D l*H l)*(D l*B l)=D l^2*(H l*B l) by ring]
    exact mul_le_mul_of_nonneg_left ((show ‖lineComplement e (T l)‖^2 ≤ ‖T l‖^2 by
      rw [YauGap.Endpoint.norm_lineComplement_arbitrary_sq he]; exact sub_le_self _ (sq_nonneg _)).trans hh) (sq_nonneg _)
  have hFv : (∫ l in J, F l) ≤ v t x := by
    have hlin := actual_common_central_early_linear Q hs ht hC htU hCut htSmall hSmall hx hv
    obtain ⟨hdm,hdpos,_,_⟩ := Q.density_measurable_bounded hs hx
    have hmi := saturatedScale_integrable (U := U) hs hdpos hdm ht
    let P := fun l => (96*t^96)*(m l/l^97)
    have hPi : IntegrableOn P (Ioi t) := hmi.const_mul _
    have hP₀ : 0 ≤ᵐ[volume.restrict (Ioi t)] P := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
      have hl₀ := ht.trans hl
      have hm₀ : 0 ≤ m l := by
        by_cases hlU : l ≤ U
        · dsimp only [m]
          rw [saturatedScale,ite_eq_left hlU]
          exact mul_nonneg (scaleCeiling_pos hs hl₀).le
            (heatCutoff_nonneg (div_nonneg (mul_nonneg hl₀.le (hdpos l hl₀)) (scaleCeiling_pos hs hl₀).le))
        · dsimp only [m]
          rw [saturatedScale,ite_eq_right hlU]
          exact (scaleCeiling_pos hs hl₀).le
      exact mul_nonneg (by positivity) (div_nonneg hm₀ (pow_nonneg hl₀.le _))
    have hS : J ⊆ Ioi t := fun _ hl => hl.1
    have hh : (∫ l in J, F l) ≤ ∫ l in J, P l := by
      apply integral_mono_ae hF (hPi.mono_set hS)
      filter_upwards [hav] with l hl
      have hl₀ := ht.trans hl.1
      have hm := (hlin l ⟨hl₀,hl.2.trans hL⟩).2
      have hlU : l ∈ Ioc 0 Q.U := ⟨hl₀,by linarith only [hl.2,hL,hCut,hl₀]⟩
      obtain ⟨hRi,hR₀,_⟩ := Q.correction_integral_bound hlU
      have hHW : H l ≤ Q.density l x := by
        change stressHeatApply τ W l x ≤ _
        rw [Q.density_eq_stressHeat hs.le hlU]
        exact stressHeatApply_mono hn hl₀ hx pair.2.2.1.2.1 hWi (hWi.add hRi)
          (hR₀.mono fun y hy => le_add_of_nonneg_right hy)
      change w l*l*H l ≤ (96*t^96)*(m l/l^97)
      change m l = l*Q.density l x at hm
      rw [hm,show (96*t^96)*(l*Q.density l x/l^97)=
        w l*l*Q.density l x by unfold w movingHeatTimeDensity; ring]
      exact mul_le_mul_of_nonneg_left hHW (hDp l hl₀)
    refine hh.trans ((setIntegral_mono_set hPi hP₀ (ae_of_all _ hS)).trans_eq ?_)
    rw [integral_const_mul]
    rfl
  have hOut := integral_norm_sq_le_score_product hZ hF hG hF₀ hG₀ hPoint
  exact hOut.trans (mul_le_mul_of_nonneg_right (hFv.trans hv) (integral_nonneg_of_ae hG₀))

end YauGap.Geometry
