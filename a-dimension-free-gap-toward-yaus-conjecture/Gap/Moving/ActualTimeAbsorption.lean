module

public import Gap.Moving.MovingTimeContinuity
public import Gap.Moving.TimeAbsorptionSupport
public import Gap.Moving.ActualCentralProfileBand

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace Function TensorProduct
open scoped Topology InnerProductSpace TensorProduct ContDiff

namespace YauGap.Moving

open YauGap.Recovery YauGap.Geometry YauGap.Heat

/-- The original kept angular score and positive time-error reserve. -/
def movingTimePositiveScore {n : ℕ} (τ : Measure (Amb n)) (A : Amb n → End n)
    (W : Amb n → ℝ) (v : ℝ → Amb n → ℝ) (t : ℝ) (x : Amb n) (e : Amb n ⊗[ℝ] Amb n) : ℝ :=
  (∫ l in Ioc t (cutoffTime t), movingHeatTimeDensity t l*weakMovingHeatedAngle n τ A W l x e) +
    8*‖movingBivectorError n τ A W v t (cutoffTime t) x e‖^2/v t x

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3000 in
/-- Integrated W19 for the actual positive profile on its original
support, at one physical point and the fixed sample of its normal line. -/
theorem actual_positive_time_absorption (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {a b₀ c₀ C₀ : ℝ} (hab : a ≤ b₀) (hb₀ : Real.exp b₀ ≤ 1)
    (hbU : 2*Real.exp b₀ ≤ ε^2/32) (hbCut : 4*cutoffTime (Real.exp b₀) ≤ ε^2/32)
    (hc : 0 < c₀) (hcc : c₀ ≤ C₀)
    (hSmall₁ : (768*C₀)*(2^52:ℝ)*(Real.exp b₀)^48 ≤ 1)
    (hSmall₂ : (768*C₀)*(2^196:ℝ)*(Real.exp b₀)^36 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {e : Amb n ⊗[ℝ] Amb n} (he : ‖e‖ = 1) :
    let τ := weighted ρ
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let W := obstacleWeight b (weightedH2Value p u)
    let h := actualCentralProfile c₀ C₀
    let V := fun w => scalePrimitive v (Real.exp w) x
    let M := fun w => lineComplement e (sphereBivector n x (scalePrimitiveGradient v (Real.exp w) x))
    let f := fun w => v (Real.exp w) x
    let I := fun w => movingTimePositiveScore τ A W v (Real.exp w) x e
    h (V a/s) = 0 →
      (1/1600:ℝ)*(∫ w in a..b₀, h (V w/s)*(I w+‖M w‖^2/f w)) ≤
        ∫ w in a..b₀, h (V w/s)*I w+(deriv h (V w/s)/s)*‖M w‖^2 := by
  let τ := weighted ρ
  let U := ε^2/32
  let d := actualScaleInput hn p pair hε b u q
  let v := movingScale s U heatCutoff d
  let W := obstacleWeight b (weightedH2Value p u)
  let h := actualCentralProfile c₀ C₀
  let P := (lineComplement e).comp (sphereBivectorCLM n x)
  let V := fun w => scalePrimitive v (Real.exp w) x
  let Gm := fun w => P (scalePrimitiveGradient v (Real.exp w) x)
  let f := fun w => v (Real.exp w) x
  let H := actualMovingDensity hn p pair hε b u q
  let m := activeSaturation s H
  let I := fun w => movingTimePositiveScore τ A W v (Real.exp w) x e
  let Dv := fun w => 96*(f w-m (Real.exp w) x)
  let Dh := fun w => deriv h (V w/s)
  let DM := fun w => P (gradS (v (Real.exp w)) x)
  let J := Icc a b₀
  let J₀ := Icc (Real.exp a) (Real.exp b₀)
  let C' := 768*C₀
  change h (V a/s) = 0 →
      (1/1600:ℝ)*(∫ w in a..b₀, h (V w/s)*(I w+‖Gm w‖^2/f w)) ≤
        ∫ w in a..b₀, h (V w/s)*I w+(Dh w/s)*‖Gm w‖^2
  intro hBegin
  have hC' : 0 < C' := by unfold C'; have := hc.trans_le hcc; positivity
  have hT (t : ℝ) (ht : t ∈ J₀) : 0 < t := (Real.exp_pos _).trans_le ht.1
  have hTU (t : ℝ) (ht : t ∈ J₀) : 2*t ≤ U :=
    (mul_le_mul_of_nonneg_left ht.2 (by norm_num)).trans hbU
  have hTU' (t : ℝ) (ht : t ∈ J₀) : t < U := by have h := hT t ht; have hh := hTU t ht; linarith
  have hmJ : MapsTo Real.exp J J₀ := fun w hw => ⟨Real.exp_monotone hw.1,Real.exp_monotone hw.2⟩
  have hhSmooth : ContDiff ℝ ∞ h := movingCentralProfile_smooth _ _ _ _
  have hh₀ (r : ℝ) : 0 ≤ h r := (movingCentralProfile_bounds _ _ _ _ r).1
  have hpos (w : ℝ) (hw : w ∈ J) : 0 < f w :=
    (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu (Real.exp_pos w) (hTU _ (hmJ hw)) hx).1
  have hDf (w : ℝ) (hw : w ∈ J) : HasDerivAt f (Dv w) w := by
    let t := Real.exp w
    have ht := Real.exp_pos w
    have hv := actual_moving_scale_hasDerivAt hn p pair hs hε hb hM u q hq hu ht (hTU' t (hmJ hw)) hx
    have he : saturatedScale s U heatCutoff d t x = m t x := by
      rw [saturatedScale,ite_eq_left (hTU' t (hmJ hw)).le]
      have he₀ : d t x = H t x := actualScaleInput_eq hn p pair hε b u q ⟨ht,(hTU' t (hmJ hw)).le⟩
      rw [he₀]
      rfl
    change HasDerivAt (fun l => v l x) (96*(v t x-saturatedScale s U heatCutoff d t x)/t) t at hv
    rw [he] at hv
    have hw' := hv.comp w (Real.hasDerivAt_exp w)
    change HasDerivAt f ((96*(v t x-m t x)/t)*t) w at hw'
    rwa [div_mul_cancel₀ _ ht.ne'] at hw'
  have hDV (w : ℝ) (hw : w ∈ J) : HasDerivAt V (f w) w := by
    have ht := Real.exp_pos w
    have h := (actual_primitive_value_budget hn p pair hs hε hb hM u q hq hq₀ hu ht (hTU _ (hmJ hw)) hx).2.1
    have hr := h.comp w (Real.hasDerivAt_exp w)
    change HasDerivAt V ((f w/Real.exp w)*Real.exp w) w at hr
    rwa [div_mul_cancel₀ _ ht.ne'] at hr
  have hDM (w : ℝ) (hw : w ∈ J) : HasDerivAt Gm (DM w) w := by
    have ht := Real.exp_pos w
    have hh := (actual_primitive_gradient_hasDerivAt hn p pair hs hε hb hM u q hq hq₀ hu ht (hTU _ (hmJ hw)) hx).2
    have h : HasDerivAt (fun l => scalePrimitiveGradient v l x)
        ((Real.exp w)⁻¹ • gradS (v (Real.exp w)) x) (Real.exp w) := hh
    have hr := h.scomp w (Real.hasDerivAt_exp w)
    have hm := P.hasFDerivAt.comp_hasDerivAt w hr
    change HasDerivAt Gm (P ((Real.exp w) • ((Real.exp w)⁻¹ • gradS (v (Real.exp w)) x))) w at hm
    rwa [smul_smul,mul_inv_cancel₀ ht.ne',one_smul] at hm
  have hDh (w : ℝ) : HasDerivAt h (Dh w) (V w/s) :=
    (hhSmooth.differentiable (by simp) _).hasDerivAt
  have hVc : ContinuousOn V J := fun w hw => (hDV w hw).continuousAt.continuousWithinAt
  have hfc : ContinuousOn f J := fun w hw => (hDf w hw).continuousAt.continuousWithinAt
  have hMc : ContinuousOn Gm J := fun w hw => (hDM w hw).continuousAt.continuousWithinAt
  have hDVc : ContinuousOn (fun t => gradS (v t) x) J₀ := fun t ht =>
    (actual_moving_gradient_hasDerivAt hn p pair (b := b) hs hε hM u q hq hu
      (hT t ht) (hTU' t ht) x).continuousAt.continuousWithinAt
  have hDMc : ContinuousOn DM J := P.continuous.comp_continuousOn
    (hDVc.comp Real.continuous_exp.continuousOn hmJ)
  have hHc : ContinuousOn (fun t => H t x) J₀ := fun t ht =>
    ((actual_moving_normal_score hn p pair hs.le hε hb hM u q hq hu
      (hT t ht) (hTU' t ht).le hx).1.1.continuousAt).continuousWithinAt
  have hCeil : ContinuousOn (scaleCeiling s) J₀ :=
    continuousOn_const.div (continuous_id.pow 48).continuousOn
      (fun t ht => pow_ne_zero _ (hT t ht).ne')
  have hCeil₀ (t : ℝ) (ht : t ∈ J₀) : scaleCeiling s t ≠ 0 := (scaleCeiling_pos hs (hT t ht)).ne'
  have hmc : ContinuousOn (fun t => m t x) J₀ := by
    change ContinuousOn (fun t => scaleCeiling s t*
      heatCutoff (t*H t x/scaleCeiling s t)) J₀
    exact hCeil.mul (heatCutoff_smooth.continuous.comp_continuousOn
      ((continuousOn_id.mul hHc).div hCeil hCeil₀))
  have hDvc : ContinuousOn Dv J := (hfc.sub (hmc.comp Real.continuous_exp.continuousOn hmJ)).const_mul _
  have huM : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with y hy hz
    exact hy.trans ((le_abs_self _).trans hz)
  have hW := obstacleWeight_memLp p pair u b M huM
  have hExpab := Real.exp_monotone hab
  have hAng := weakMovingHeatedAngle_moving_continuousOn hn pair (Real.exp_pos a) hExpab hb₀ hW hx e
  have hN := averagedWeakNormal_moving_continuousOn hn pair (Real.exp_pos a) hExpab hb₀ hW hx e
  have hEr : ContinuousOn (fun t => movingBivectorError n τ A W v t (cutoffTime t) x e) J₀ :=
    (P.continuous.comp_continuousOn hDVc).sub hN
  have hIc : ContinuousOn I J := by
    have he := (hEr.comp Real.continuous_exp.continuousOn hmJ).norm.pow 2
    exact (hAng.comp Real.continuous_exp.continuousOn hmJ).add ((he.const_mul 8).div hfc
      (fun w hw => (hpos w hw).ne'))
  have hhC : ContinuousOn (fun w => h (V w/s)) J :=
    hhSmooth.continuous.comp_continuousOn (hVc.div_const s)
  have hDhC : ContinuousOn Dh J :=
    (hhSmooth.continuous_deriv (by simp)).comp_continuousOn (hVc.div_const s)
  have hIBase : ContinuousOn (fun w => h (V w/s)*I w+(Dh w/s)*‖Gm w‖^2) J :=
    (hhC.mul hIc).add ((hDhC.div_const s).mul (hMc.norm.pow 2))
  have hEnergy : ContinuousOn (fun w => h (V w/s)*(I w+‖Gm w‖^2/f w)) J :=
    hhC.mul (hIc.add ((hMc.norm.pow 2).div hfc (fun w hw => (hpos w hw).ne')))
  let Df := fun w => ((Dh w*(f w/s)*‖Gm w‖^2+h (V w/s)*(2*⟪Gm w,DM w⟫_ℝ))*f w-
    h (V w/s)*‖Gm w‖^2*Dv w)/(f w)^2
  have hFder (w : ℝ) (hw : w ∈ J) :
      deriv (fun l => h (V l/s)*‖Gm l‖^2/f l) w = Df w :=
    ((((hDh w).comp w ((hDV w hw).div_const s)).mul (hDM w hw).norm_sq).div (hDf w hw) (hpos w hw).ne').deriv
  have hDfc : ContinuousOn Df J := by
    have hNorm : ContinuousOn (fun w => ‖Gm w‖^2) J := hMc.norm.pow 2
    have hInn : ContinuousOn (fun w => ⟪Gm w,DM w⟫_ℝ) J := hMc.inner hDMc
    have hQ : ContinuousOn (fun w => Dh w*(f w/s)*‖Gm w‖^2) J :=
      (hDhC.mul (hfc.div_const s)).mul hNorm
    have hR : ContinuousOn (fun w => h (V w/s)*(2*⟪Gm w,DM w⟫_ℝ)) J :=
      hhC.mul (hInn.const_mul 2)
    have hS : ContinuousOn (fun w => h (V w/s)*‖Gm w‖^2*Dv w) J :=
      (hhC.mul hNorm).mul hDvc
    exact (((hQ.add hR).mul hfc).sub hS).div (hfc.pow 2) (fun w hw => pow_ne_zero _ (hpos w hw).ne')
  have hDer : ContinuousOn (fun w => deriv (fun l => h (V l/s)*‖Gm l‖^2/f l) w) J :=
    hDfc.congr hFder
  apply moving_time_absorption_on_positive_support hab hs.ne' hh₀
    (fun w hw => ⟨hpos w hw,hDf w hw,hDV w hw,hDh w,hDM w hw⟩) ?_ ?_
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab]))
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab]))
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab]))
  · intro w hw hh
    let t := Real.exp w
    have ht := Real.exp_pos w
    have ht₁ : t ≤ 1 := (hmJ hw).2.trans hb₀
    have htL : t ≤ cutoffTime t :=
      (Real.rpow_one t).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by norm_num : (11/12:ℝ) ≤ 1))
    have hL : cutoffTime t ≤ 2*cutoffTime t := by have := Real.rpow_pos_of_pos ht (11/12:ℝ); linarith
    have hSmallt₁ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le (hmJ hw).2 48)
      (show 0 ≤ C'*(2^52:ℝ) by positivity)).trans hSmall₁
    have hSmallt₂ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le (hmJ hw).2 36)
      (show 0 ≤ C'*(2^196:ℝ) by positivity)).trans hSmall₂
    have hCut : 4*cutoffTime t ≤ U := by
      have he := Real.rpow_le_rpow ht.le (hmJ hw).2 (by norm_num : 0 ≤ (11/12:ℝ))
      change cutoffTime t ≤ cutoffTime (Real.exp b₀) at he
      change 4*cutoffTime (Real.exp b₀) ≤ U at hbCut
      linarith only [he,hbCut]
    have hv := ((actual_central_profile_band hn p pair hs hε hb hM u q hq hq₀ hu ht (hTU t (hmJ hw))
      hc hcc hSmallt₁ hx).2 hh).2
    have hTime := actual_moving_time_identity hn p pair hs hε hb hM u q hq hq₀ hu ht hC' htL hL
      (hTU t (hmJ hw)) hCut hSmallt₁ hSmallt₂ hx he (h := h) (h' := deriv h) hv (hDh w)
    have hdv : Dv w = t*deriv (fun l => v l x) t := by
      have h := (actual_moving_scale_hasDerivAt hn p pair hs hε hb hM u q hq hu ht (hTU' t (hmJ hw)) hx).differentiableAt.hasDerivAt
      have h' := (h.comp w (Real.hasDerivAt_exp w)).deriv
      change deriv f w = deriv (fun l => v l x) t*t at h'
      rw [(hDf w hw).deriv] at h'
      exact h'.trans (mul_comm _ _)
    change 0 < t*deriv (fun l => v l x) t-v t x/8 ∧
      ‖DM w‖^2 ≤ I w*(t*deriv (fun l => v l x) t-v t x/8) ∧ _ at hTime
    have heD : Dv w-(1/8)*f w = t*deriv (fun l => v l x) t-v t x/8 := by rw [hdv]; unfold f; ring
    rw [heD]
    have hB : t*deriv (fun l => v l x) t-v t x/8 ≤ 96*f w := by
      have hTemp := actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht (hTU t (hmJ hw)) hx
      have hU := hTemp.2.1.2
      have hD : HasDerivAt (fun l => v l x) (deriv (fun l => v l x) t) t :=
        (actual_moving_scale_hasDerivAt hn p pair hs hε hb hM u q hq hu ht
          (hTU' t (hmJ hw)) hx).differentiableAt.hasDerivAt
      change t*deriv (fun l => Real.log (v l x)) t ≤ 96 at hU
      rw [(hD.log hTemp.1.ne').deriv,← mul_div_assoc] at hU
      have hu' := (div_le_iff₀ hTemp.1).mp hU
      change t*deriv (fun l => v l x) t-v t x/8 ≤ 96*v t x
      linarith only [hu',hTemp.1.le]
    exact ⟨hTime.1,hB,(div_le_iff₀ hTime.1).mpr hTime.2.1⟩
  · rw [hBegin,zero_mul,zero_div]
    exact div_nonneg (mul_nonneg (hh₀ _) (sq_nonneg _)) (hpos _ (right_mem_Icc.mpr hab)).le

end YauGap.Moving
