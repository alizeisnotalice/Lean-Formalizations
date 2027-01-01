module

public import Gap.Moving.TangentialHeatScore
public import Gap.Moving.WeakScoreContinuity
public import Gap.Moving.ActualScoreAngleBudget

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace TensorProduct
open scoped ContDiff ENNReal TensorProduct RealInnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

private theorem lineComplement_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e : H} (he : ‖e‖ = 1) (z : H) : ‖lineComplement e z‖^2 ≤ ‖z‖^2 := by
  rw [lineComplement_apply,norm_sub_sq_real,real_inner_smul_right,norm_smul,he,mul_one,
    Real.norm_eq_abs,sq_abs,real_inner_comm z e]
  nlinarith only [sq_nonneg (⟪e,z⟫_ℝ)]

/-- The weak tangential heat vector depends continuously on positive
heat time. No spatial regularity of the quartic representative is needed. -/
theorem weak_quartic_tangential_time_continuous (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {t L : ℝ} (ht : 0 < t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (u : RoundDomain n) (b M : ℝ) (hu : ∀ᵐ y ∂weighted ρ, weightedH2Value p u y ≤ M)
    (e : Amb n ⊗[ℝ] Amb n) :
    ContinuousOn (fun l => weakQuarticTangentialVector p A u b l x) (Icc t L) := by
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value p u)
  let H := fun l => stressHeatApply τ W l
  let hW := obstacleWeight_memLp p pair u b M hu
  let F := hW.toLp W
  have hMass (l : ℝ) : stressHeatApply τ (F : Amb n → ℝ) l = H l := by
    funext y
    apply integral_congr_ae
    exact hW.coeFn_toLp.mono fun z hz => by change _ * F z = _ * W z; rw [hz]
  have hc := moving_heat_spatial_jets hn pair (U := L) ht (F := fun _ => F) continuousOn_const
  have hD : ContinuousOn (fun l => fderiv ℝ (H l) x) (Icc t L) := by
    have hJ : ContinuousOn (fun l => fderiv ℝ (stressHeatApply τ (F : Amb n → ℝ) l) x) (Icc t L) :=
      hc.2.1.comp (continuous_const.prodMk continuous_id).continuousOn (fun l hl => ⟨mem_univ x,hl⟩)
    simpa only [hMass] using hJ
  let U := (proj x).comp ((toDual ℝ (Amb n)).symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hG : ContinuousOn (fun l => gradS (H l) x) (Icc t L) :=
    U.continuous.comp_continuousOn hD
  have hB : ContinuousOn (fun l => sphereBivector n x (gradS (H l) x)) (Icc t L) :=
    (sphereBivectorCLM n x).continuous.comp_continuousOn hG
  have hN := (weak_score_time_continuous hn pair (L := L) ht hx hW e).2.2
  apply (hB.sub hN).congr
  intro l hl
  have heq := stressHeatApply_quartic_bivector hn p pair (ht.trans_le hl.1) u b M hu x
  change sphereBivector n x (gradS (H l) x) =
    weakQuarticTangentialVector p A u b l x+normalScoreVector n τ A W l x at heq
  change _ = sphereBivector n x (gradS (H l) x)-normalScoreVector n τ A W l x
  rw [heq,add_sub_cancel_right]

set_option maxHeartbeats 850000 in
/-- The tangential part of the time error has the precise endpoint heat
source needed for the spatial and logarithmic-time estimate (W:9). -/
theorem actual_early_tangential_budget (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {t L C₀ : ℝ} (ht : 0 < t) (hC : 0 < C₀) (htL : t ≤ L) (hL : L ≤ 2*cutoffTime t)
    (htU : 2*t ≤ ε^2/32) (hCut : 4*cutoffTime t ≤ ε^2/32)
    (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {e : Amb n ⊗[ℝ] Amb n} (he : ‖e‖ = 1) :
    let τ := weighted ρ
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let E := obstacleRelativeEnergy b p A u
    v t x ≤ C₀*s →
      ‖∫ l in Ioc t L, (movingHeatTimeDensity t l*l) •
        lineComplement e (weakQuarticTangentialVector p A u b l x)‖^2 ≤
        C₀*s*(∫ l in Ioc t L, movingHeatTimeDensity t l*l*stressHeatApply τ E l x) := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let U := ε^2/32
  let d := actualScaleInput hn p pair hε b u q
  let v := movingScale s U heatCutoff d
  let m := fun l => saturatedScale s U heatCutoff d l x
  let W := obstacleWeight b (weightedH2Value p u)
  let E := obstacleRelativeEnergy b p A u
  let w := movingHeatTimeDensity t
  let D := fun l => w l*l
  let H := fun l => stressHeatApply τ W l x
  let B := fun l => stressHeatApply τ E l x
  let T := fun l => weakQuarticTangentialVector p A u b l x
  let J := Ioc t L
  let Z := fun l => D l • lineComplement e (T l)
  let F := fun l => D l*H l
  let G := fun l => D l*B l
  change v t x ≤ C₀*s → ‖∫ l in J, Z l‖^2 ≤ C₀*s*∫ l in J, G l
  intro hv
  have huM : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with y hy hz
    exact hy.trans ((le_abs_self _).trans hz)
  have hWi := obstacleWeight_integrable p pair u b M huM
  have hEi := obstacleRelativeEnergy_integrable p pair u b M huM
  have hPos (l : ℝ) (hl : 0 < l) : 0 ≤ H l ∧ 0 ≤ B l :=
    ⟨stressHeatApply_nonneg hn hl hx pair.2.2.1.2.1 (ae_of_all _ fun _ => obstacleWeight_nonneg _ _ _),
      stressHeatApply_nonneg hn hl hx pair.2.2.1.2.1 (obstacleRelativeEnergy_nonneg p pair u b)⟩
  have hc (f : Amb n → ℝ) (hf : Integrable f τ) :
      ContinuousOn (fun l => stressHeatApply τ f l x) (Icc t L) :=
    fun l hl => (heat_integral_hasDerivAt hn (ht.trans_le hl.1) hx pair.2.2.1.2.1 hf).continuousAt.continuousWithinAt
  have hw : ContinuousOn w (Icc t L) := continuousOn_const.div (continuous_id.pow 97).continuousOn
    (fun l hl => pow_ne_zero _ (ht.trans_le hl.1).ne')
  have hD : ContinuousOn D (Icc t L) := hw.mul continuousOn_id
  have hF : IntegrableOn F J := ((hD.mul (hc W hWi)).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hG : IntegrableOn G J := ((hD.mul (hc E hEi)).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hCont := weak_quartic_tangential_time_continuous hn p pair (L := L) ht hx u b M huM e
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
    have hh := weak_quartic_tangential_score hn p pair (ht.trans hl.1) hx u b M huM
    change ‖T l‖^2 ≤ H l*B l at hh
    change ‖D l • lineComplement e (T l)‖^2 ≤ (D l*H l)*(D l*B l)
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,show (D l*H l)*(D l*B l)=D l^2*(H l*B l) by ring]
    exact mul_le_mul_of_nonneg_left ((lineComplement_sq_le he _).trans hh) (sq_nonneg _)
  have hFv : (∫ l in J, F l) ≤ v t x := by
    have hlin := actual_central_early_linear hn p pair hs hε hb hM u q hq hq₀ hu
      ht hC htU hCut htSmall hSmall hx hv
    have hd (l : ℝ) (hl : l ∈ Ioc 0 U) :
        d l x = actualMovingDensity hn p pair hε b u q l x := actualScaleInput_eq hn p pair hε b u q hl
    have hdpos (l : ℝ) (hl : 0 < l) : 0 ≤ d l x := by
      by_cases hi : l ∈ Ioc 0 U
      · rw [hd l hi]
        exact (actualMovingDensity_positive hn p pair (b := b) hs.le hε hM u q hq hq₀ hu hl hx).le
      · exact le_of_eq (ite_eq_right hi).symm
    have hdm : Measurable (fun l => d l x) := by
      have hcont : ContinuousOn (fun l => actualMovingDensity hn p pair hε b u q l x) (Ioc 0 U) :=
        fun l hl => (actual_moving_normal_score hn p pair hs.le hε hb hM u q hq hu hl.1 hl.2 hx).1.1.continuousAt.continuousWithinAt
      exact hcont.measurable_piecewise continuous_const.continuousOn measurableSet_Ioc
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
      have hHW : H l ≤ actualMovingDensity hn p pair hε b u q l x := by
        let C := auxiliaryCorrectionCoeff ε
        let Q := intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) |weightedH2Value p q| l
        let R := auxiliaryQuartic C l p Q
        have hqψ : ∀ᵐ y ∂τ, (|weightedH2Value p q| : Lp ℝ 2 τ) y ≤ M := by
          filter_upwards [Lp.coeFn_abs (weightedH2Value p q),hq] with y hq₁ hq₂
          exact hq₁.trans_le hq₂
        have hQ := intrinsicAuxiliaryGraph_le_const hn p pair (pow_pos hε 2) l M hqψ
        have hRi : Integrable R τ := (obstacleWeight_integrable p pair Q 0 M hQ).const_mul (C*l^4)
        have hC₀ : 0 ≤ C := by unfold C auxiliaryCorrectionCoeff; positivity
        apply stressHeatApply_mono hn hl₀ hx pair.2.2.1.2.1 hWi (hWi.add hRi)
        exact ae_of_all _ fun y => le_add_of_nonneg_right (show 0 ≤ R y from
          mul_nonneg (mul_nonneg hC₀ (pow_nonneg hl₀.le _)) (obstacleWeight_nonneg _ _ _))
      change w l*l*H l ≤ (96*t^96)*(m l/l^97)
      change m l = l*actualMovingDensity hn p pair hε b u q l x at hm
      rw [hm,show (96*t^96)*(l*actualMovingDensity hn p pair hε b u q l x/l^97)=
        w l*l*actualMovingDensity hn p pair hε b u q l x by unfold w movingHeatTimeDensity; ring]
      exact mul_le_mul_of_nonneg_left hHW (hDp l hl₀)
    refine hh.trans ((setIntegral_mono_set hPi hP₀ (ae_of_all _ hS)).trans_eq ?_)
    rw [integral_const_mul]
    rfl
  have hOut := integral_norm_sq_le_score_product hZ hF hG hF₀ hG₀ hPoint
  exact hOut.trans (mul_le_mul_of_nonneg_right (hFv.trans hv) (integral_nonneg_of_ae hG₀))

end YauGap.Moving
