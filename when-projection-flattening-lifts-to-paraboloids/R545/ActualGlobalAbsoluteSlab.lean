module
public import R545.ActualAbsoluteSlabVolume
public import R545.ActualBallSmoothingEnergy
public import R545.ActualBallSmoothingLaw
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

theorem actual_slab_ball_neighborhood {d:ℕ}(e c:EVec d)(he:‖e‖=1)(b:ℝ)
    {h:ℝ}(hh:0 < h)(hh1:h ≤ 1){x:EVec d}(hx:x∈absoluteSlab e c b 1 h):
    closedBall x h⊆absoluteSlab e c b 2 (2*h):=by
  intro y hy
  refine ⟨?_,?_⟩
  · exact (dist_triangle y x c).trans (by have h1:dist y x ≤ h:=hy;have h2:dist x c ≤ 1:=hx.1;linarith)
  · have hdiff:|⟪e,y-x⟫|≤h:=by
      refine (abs_real_inner_le_norm e (y-x)).trans ?_
      rw[he,one_mul,←dist_eq_norm]
      exact hy
    have h0:|⟪e,y⟫-b|≤|⟪e,y-x⟫|+|⟪e,x⟫-b|:=by
      rw[show ⟪e,y⟫-b=⟪e,y-x⟫+(⟪e,x⟫-b) by rw[inner_sub_right];ring]
      exact abs_add_le _ _
    exact h0.trans (by have h:=hx.2;change |⟪e,x⟫-b|≤_ at h;linarith)

theorem actual_slab_enlarged_smoothing_mass {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ]
    (e c:EVec d)(he:‖e‖=1)(b:ℝ){h:ℝ}(hh:0 < h)(hh1:h ≤ 1):
    μ (absoluteSlab e c b 1 h)≤ballSmoothedMeasure μ h (absoluteSlab e c b 2 (2*h)):=by
  let S:=absoluteSlab e c b 1 h
  let T:=absoluteSlab e c b 2 (2*h)
  let V:=ballSmoothVolume d h
  have hS:MeasurableSet S:=absoluteSlab_measurable _ _ _ _ _
  have hT:MeasurableSet T:=absoluteSlab_measurable _ _ _ _ _
  let F:=T.indicator (fun _=>(1:ℝ≥0∞))
  have hF:Measurable F:=measurable_const.indicator hT
  have hSm:ballSmoothedMeasure μ h T=V⁻¹*(∫⁻x,∫⁻y in closedBall x h,F y∂volume∂μ):=by
    calc
      _=(∫⁻x in T,(1:ℝ≥0∞)∂ballSmoothedMeasure μ h):=(setLIntegral_one T).symm
      _=(∫⁻x,F x∂ballSmoothedMeasure μ h):=(lintegral_indicator hT (fun _=>(1:ℝ≥0∞))).symm
      _=_:=actual_ball_smoothing_test μ hh F hF
  change μ S≤ballSmoothedMeasure μ h T
  rw[hSm]
  have hRow(x:EVec d):V*S.indicator (fun _=>1) x≤∫⁻y in closedBall x h,F y:=by
    by_cases hx:x∈S
    · have hSub:closedBall x h⊆T:=actual_slab_ball_neighborhood e c he b hh hh1 hx
      rw[indicator_of_mem hx,mul_one]
      have H:(∫⁻y in closedBall x h,F y)=volume (closedBall x h):=by
        rw[←setLIntegral_one]
        apply lintegral_congr_ae
        filter_upwards[ae_restrict_mem (μ:=volume) measurableSet_closedBall] with y hy
        exact indicator_of_mem (hSub hy) _
      rw[H,ballSmoothVolume_center]
    · rw[indicator_of_notMem hx,mul_zero];exact bot_le
  have hInt:(∫⁻x,V*S.indicator (fun _=>1) x∂μ)=V*μ S:=by
    rw[lintegral_const_mul'' _ ((measurable_const : Measurable (fun _:EVec d=>(1:ℝ≥0∞))).indicator hS).aemeasurable,lintegral_indicator hS,setLIntegral_const,one_mul]
  have hI:=lintegral_mono (μ:=μ) hRow
  rw[hInt] at hI
  refine le_trans ?_ (mul_le_mul_right hI _)
  rw[←mul_assoc,ENNReal.inv_mul_cancel (ballSmoothVolume_pos hh).ne' (ballSmoothVolume_lt_top d h).ne,one_mul]

theorem actual_smoothed_set_mass_L2 {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ]
    {h:ℝ}(hh:0 < h)(S:Set (EVec d))(hS:MeasurableSet S):
    ballSmoothedMeasure μ h S≤
      (∫⁻x,(ballSmoothDensity μ h x)^2)^(1/2:ℝ)*(volume S)^(1/2:ℝ):=by
  let F:=ballSmoothDensity μ h
  let G:=S.indicator (fun _ : EVec d=>(1:ℝ≥0∞))
  have hF:Measurable F:=ballSmoothDensity_measurable μ h
  have hG:Measurable G:=measurable_const.indicator hS
  have H:=ENNReal.lintegral_mul_le_Lp_mul_Lq (volume:Measure (EVec d))
    (show (2:ℝ).HolderConjugate 2 from by norm_num[Real.holderConjugate_iff])
    hF.aemeasurable hG.aemeasurable
  have hG2:(fun x:EVec d=>G x^(2:ℝ))=G:=by
    funext x
    by_cases hx:x∈S <;> simp [G,hx]
  rw[hG2] at H
  simp only[ENNReal.rpow_two] at H
  rw[←setLIntegral_one,←lintegral_indicator hS,ballSmoothedMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hF hG]
  have hGmass:(∫⁻x,G x)=volume S:=by
    change (∫⁻x,S.indicator (fun _=>(1:ℝ≥0∞)) x)=volume S
    rw[lintegral_indicator hS,setLIntegral_const,one_mul]
  rw[hGmass] at H
  exact H

/-- Full projection second moment implies the true absolute unit-ball
plate bound with exponent one quarter, without any affine concentration
assumption. The proof uses the actual compact uniform ball smoothing. -/
theorem actual_global_absolute_slab {d:ℕ}(hd:0 < d)(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    (hM:fullProjectionSecondMoment μ):
    ∃C≥1,∀e:EVec d,‖e‖=1 → ∀c:EVec d,∀b:ℝ,∀h:ℝ,0 < h → h ≤ 1 → 
      μ (absoluteSlab e c b 1 h)≤ENNReal.ofReal (C*h^(1/4:ℝ)):=by
  obtain ⟨A,hA,HA⟩:=actual_ball_smoothing_L2 hd μ hM (η:=1/2) (by norm_num) (by norm_num)
  let B:ℝ:=(4:ℝ)^(d-1)*(4*(d:ℝ))
  let C:ℝ:=max 1 (A^(1/2:ℝ)*B^(1/2:ℝ))
  have hB:0 ≤ B:=by dsimp[B];positivity
  have hC:1 ≤ C:=le_max_left _ _
  refine ⟨C,hC,fun e he c b h hh hh1=>?_⟩
  let T:=absoluteSlab e c b 2 (2*h)
  let V:=volume T
  have hVol:V ≤ ENNReal.ofReal (B*h):=by
    refine (actual_absoluteSlab_volume hd e c he b 2 (2*h) (by norm_num) (by positivity)).trans_eq ?_
    apply congrArg ENNReal.ofReal
    dsimp[B];ring
  refine (actual_slab_enlarged_smoothing_mass μ e c he b hh hh1).trans ?_
  refine (actual_smoothed_set_mass_L2 μ hh T (absoluteSlab_measurable _ _ _ _ _)).trans ?_
  have h2:=HA h hh hh1 μ le_rfl
  refine (mul_le_mul (ENNReal.rpow_le_rpow h2 (by norm_num)) (ENNReal.rpow_le_rpow hVol (by norm_num)) bot_le bot_le).trans ?_
  rw[ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw[Real.mul_rpow hA (by positivity),Real.mul_rpow hB hh.le,←Real.rpow_mul hh.le]
  calc
    _=(A^(1/2:ℝ)*B^(1/2:ℝ))*(h^(-(1/2:ℝ)*(1/2:ℝ))*h^(1/2:ℝ)):=by ring
    _=(A^(1/2:ℝ)*B^(1/2:ℝ))*h^(1/4:ℝ):=by rw[←Real.rpow_add hh];norm_num
    _≤_:=mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end
end R545.Actual
