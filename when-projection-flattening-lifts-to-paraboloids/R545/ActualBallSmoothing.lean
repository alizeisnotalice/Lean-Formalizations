module
public import R545.ActualFullSecondMomentGaussian
public import R545.ActualUniformBallGeometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Group.LIntegral

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000


def ballSmoothIndicator {d:ℕ}(h:ℝ)(x y:EVec d):ℝ≥0∞:=
  (closedBall x h).indicator (fun _=>1) y
def ballSmoothDensity {d:ℕ}(μ:Measure (EVec d))(h:ℝ)(x:EVec d):ℝ≥0∞:=
  (ballSmoothVolume d h)⁻¹*μ (closedBall x h)
def ballSmoothedMeasure {d:ℕ}(μ:Measure (EVec d))(h:ℝ):Measure (EVec d):=
  volume.withDensity (ballSmoothDensity μ h)


theorem ballSmoothIndicator_measurable {d:ℕ}(h:ℝ):
    Measurable (Function.uncurry (ballSmoothIndicator (d:=d) h)):=by
  have hS:MeasurableSet {p:EVec d×EVec d|dist p.2 p.1 ≤ h}:=
    measurableSet_le (by fun_prop) measurable_const
  change Measurable (fun p:EVec d×EVec d=>(closedBall p.1 h).indicator (fun _=>1) p.2)
  convert (measurable_const : Measurable (fun _:EVec d×EVec d=>(1:ℝ≥0∞))).indicator hS using 1
  funext p
  by_cases hp:dist p.2 p.1 ≤ h <;> simp [hp,mem_closedBall]

theorem ballSmoothIndicator_row_measurable {d:ℕ}(h:ℝ)(x:EVec d):Measurable (ballSmoothIndicator h x):=by
  change Measurable ((closedBall x h).indicator (fun _:EVec d=>(1:ℝ≥0∞)))
  exact measurable_const.indicator measurableSet_closedBall

theorem ballSmoothIndicator_symm {d:ℕ}(h:ℝ)(x y:EVec d):
    ballSmoothIndicator h x y=ballSmoothIndicator h y x:=by
  unfold ballSmoothIndicator
  have he:y∈closedBall x h ↔ x∈closedBall y h:=by simp only[mem_closedBall,dist_comm y x]
  by_cases hx:y∈closedBall x h
  · rw[indicator_of_mem hx,indicator_of_mem (he.mp hx)]
  · rw[indicator_of_notMem hx,indicator_of_notMem (fun hy=>hx (he.mpr hy))]

theorem ballSmoothIndicator_lintegral {d:ℕ}(μ:Measure (EVec d))(h:ℝ)(x:EVec d):
    (∫⁻y,ballSmoothIndicator h x y∂μ)=μ (closedBall x h):=by
  change (∫⁻y,(closedBall x h).indicator (fun _=>(1:ℝ≥0∞)) y∂μ)=_
  rw[lintegral_indicator measurableSet_closedBall,setLIntegral_const,one_mul]

theorem ballSmoothDensity_measurable {d:ℕ}(μ:Measure (EVec d))[SFinite μ](h:ℝ):
    Measurable (ballSmoothDensity μ h):=by
  unfold ballSmoothDensity
  apply measurable_const.mul
  simp_rw[←ballSmoothIndicator_lintegral μ h]
  exact (ballSmoothIndicator_measurable h).lintegral_prod_right

theorem ballSmoothVolume_center {d:ℕ}(x:EVec d)(h:ℝ):
    volume (closedBall x h)=ballSmoothVolume d h:=by
  rw[←ballSmoothIndicator_lintegral volume h x]
  have he:(fun y=>ballSmoothIndicator h x y)=(fun y=>ballSmoothIndicator h (0:EVec d) (y-x)):=by
    funext y
    unfold ballSmoothIndicator
    have he:y∈closedBall x h ↔ y-x∈closedBall (0:EVec d) h:=by simp only[mem_closedBall,dist_eq_norm,sub_zero]
    by_cases hy:y∈closedBall x h
    · rw[indicator_of_mem hy,indicator_of_mem (he.mp hy)]
    · rw[indicator_of_notMem hy,indicator_of_notMem (fun hh=>hy (he.mpr hh))]
  rw[he,lintegral_sub_right_eq_self (ballSmoothIndicator h (0:EVec d)) x,ballSmoothIndicator_lintegral,ballSmoothVolume]

/-- Exact positive convolution by the normalized uniform ball, for every
nonnegative measurable test, with actual translation and Tonelli. -/
theorem actual_ball_smoothing_test {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ]
    {h:ℝ}(hh:0 < h)(F:EVec d → ℝ≥0∞)(hF:Measurable F):
    (∫⁻x,F x∂ballSmoothedMeasure μ h)=
      (ballSmoothVolume d h)⁻¹*∫⁻y,∫⁻x in closedBall y h,F x∂volume∂μ:=by
  let V:=ballSmoothVolume d h
  let K:=fun x y=>F x*ballSmoothIndicator h x y
  let U:=fun x:EVec d=>F x*μ (closedBall x h)
  have hK:Measurable (Function.uncurry K):=(hF.comp measurable_fst).mul (ballSmoothIndicator_measurable h)
  have hμ:Measurable (fun x:EVec d=>μ (closedBall x h)):=by
    simp_rw[←ballSmoothIndicator_lintegral μ h]
    exact (ballSmoothIndicator_measurable h).lintegral_prod_right
  have hU:Measurable U:=hF.mul hμ
  have hA:(∫⁻x,F x∂ballSmoothedMeasure μ h)=∫⁻x,ballSmoothDensity μ h x*F x:=
    lintegral_withDensity_eq_lintegral_mul _ (ballSmoothDensity_measurable μ h) hF
  have hB:(∫⁻x,ballSmoothDensity μ h x*F x)=V⁻¹*(∫⁻x,U x):=by
    rw[←lintegral_const_mul'' V⁻¹ hU.aemeasurable]
    apply lintegral_congr; intro x
    change V⁻¹*μ (closedBall x h)*F x=V⁻¹*(F x*μ (closedBall x h))
    ac_rfl
  have hC:(∫⁻x,U x)=(∫⁻x,∫⁻y,K x y∂μ):=by
    apply lintegral_congr;intro x
    have hMx:=ballSmoothIndicator_row_measurable h x
    change F x*μ (closedBall x h)=∫⁻y,F x*ballSmoothIndicator h x y∂μ
    rw[lintegral_const_mul'' (F x) hMx.aemeasurable,ballSmoothIndicator_lintegral]
  have hD:(∫⁻x,∫⁻y,K x y∂μ)=(∫⁻y,∫⁻x,K x y∂volume∂μ):=lintegral_lintegral_swap (μ:=volume) (ν:=μ) (f:=K) hK.aemeasurable
  have hE:(∫⁻y,∫⁻x,K x y∂volume∂μ)=(∫⁻y,∫⁻x in closedBall y h,F x∂volume∂μ):=by
    apply lintegral_congr; intro y
    rw[←lintegral_indicator measurableSet_closedBall]
    apply lintegral_congr;intro x
    change F x*ballSmoothIndicator h x y=(closedBall y h).indicator F x
    rw[ballSmoothIndicator_symm h x y]
    unfold ballSmoothIndicator
    by_cases hx:x∈closedBall y h
    · rw[indicator_of_mem hx,indicator_of_mem hx,mul_one]
    · rw[indicator_of_notMem hx,indicator_of_notMem hx,mul_zero]
  exact hA.trans (hB.trans (congrArg (fun a=>V⁻¹*a) (hC.trans (hD.trans hE))))

theorem actual_ball_smoothing_mass {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ]
    {h:ℝ}(hh:0 < h):ballSmoothedMeasure μ h univ=μ univ:=by
  have H:=actual_ball_smoothing_test μ hh (fun _=>1) measurable_const
  simp only[lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    ballSmoothVolume_center] at H
  rw[H,←mul_assoc,ENNReal.inv_mul_cancel (ballSmoothVolume_pos hh).ne' (ballSmoothVolume_lt_top d h).ne,one_mul]

theorem actual_ball_smoothing_density_le {d:ℕ}(μ ν:Measure (EVec d))(h:ℝ)(hν:ν≤μ)(x:EVec d):
    ballSmoothDensity ν h x ≤ ballSmoothDensity μ h x:=by
  unfold ballSmoothDensity;exact mul_le_mul_right (hν _) _

theorem actual_ball_smoothing_density_finite {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ]
    {h:ℝ}(hh:0 < h)(x:EVec d):ballSmoothDensity μ h x≠∞:=by
  unfold ballSmoothDensity
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ballSmoothVolume_pos hh).ne') (measure_ne_top _ _)

def ballSmoothPairKernel {d:ℕ}(h:ℝ)(x:EVec d)(p:EVec d×EVec d):ℝ≥0∞:=
  ballSmoothIndicator h x p.1*ballSmoothIndicator h x p.2

theorem ballSmoothPairKernel_measurable (d:ℕ)(h:ℝ):
    Measurable (Function.uncurry (ballSmoothPairKernel (d:=d) h)) := by
  let S1:Set (EVec d×(EVec d×EVec d)):={z|dist z.2.1 z.1≤h}
  let S2:Set (EVec d×(EVec d×EVec d)):={z|dist z.2.2 z.1≤h}
  have hS1:MeasurableSet S1:=measurableSet_le (by fun_prop) measurable_const
  have hS2:MeasurableSet S2:=measurableSet_le (by fun_prop) measurable_const
  have h1:(fun z:EVec d×(EVec d×EVec d)=>ballSmoothIndicator h z.1 z.2.1)=S1.indicator (fun _=>(1:ℝ≥0∞)):=by
    funext z
    unfold ballSmoothIndicator S1
    by_cases hz:dist z.2.1 z.1≤h
    · rw[indicator_of_mem (show z.2.1∈closedBall z.1 h from hz),indicator_of_mem (show z∈{z:EVec d×(EVec d×EVec d)|dist z.2.1 z.1≤h} from hz)]
    · rw[indicator_of_notMem (show z.2.1∉closedBall z.1 h from hz),indicator_of_notMem (show z∉{z:EVec d×(EVec d×EVec d)|dist z.2.1 z.1≤h} from hz)]
  have h2:(fun z:EVec d×(EVec d×EVec d)=>ballSmoothIndicator h z.1 z.2.2)=S2.indicator (fun _=>(1:ℝ≥0∞)):=by
    funext z
    unfold ballSmoothIndicator S2
    by_cases hz:dist z.2.2 z.1≤h
    · rw[indicator_of_mem (show z.2.2∈closedBall z.1 h from hz),indicator_of_mem (show z∈{z:EVec d×(EVec d×EVec d)|dist z.2.2 z.1≤h} from hz)]
    · rw[indicator_of_notMem (show z.2.2∉closedBall z.1 h from hz),indicator_of_notMem (show z∉{z:EVec d×(EVec d×EVec d)|dist z.2.2 z.1≤h} from hz)]
  have hK1:Measurable (fun z:EVec d×(EVec d×EVec d)=>ballSmoothIndicator h z.1 z.2.1):=h1.symm ▸ measurable_const.indicator hS1
  have hK2:Measurable (fun z:EVec d×(EVec d×EVec d)=>ballSmoothIndicator h z.1 z.2.2):=h2.symm ▸ measurable_const.indicator hS2
  exact hK1.mul hK2

theorem ballSmoothDensity_sq_pair {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ](h:ℝ)(x:EVec d):
    (ballSmoothDensity μ h x)^2=((ballSmoothVolume d h)⁻¹)^2*(∫⁻p,ballSmoothPairKernel h x p∂μ.prod μ):=by
  have hM:=ballSmoothIndicator_row_measurable h x
  have H:(∫⁻p,ballSmoothPairKernel h x p∂μ.prod μ)=(μ (closedBall x h))^2:=by
    change (∫⁻p,ballSmoothIndicator h x p.1*ballSmoothIndicator h x p.2∂μ.prod μ)=_
    rw[lintegral_prod_mul (hM.aemeasurable : AEMeasurable (ballSmoothIndicator h x) μ) hM.aemeasurable,
      ballSmoothIndicator_lintegral,pow_two]
  rw[H]
  change ((ballSmoothVolume d h)⁻¹*μ (closedBall x h))^2=((ballSmoothVolume d h)⁻¹)^2*(μ (closedBall x h))^2
  exact mul_pow _ _ _

theorem ballSmoothPairKernel_row {d:ℕ}(h:ℝ)(p:EVec d×EVec d):
    (∫⁻x,ballSmoothPairKernel h x p)≤(ballSmoothVolume d h)*({p:EVec d×EVec d|dist p.1 p.2≤2*h}:Set (EVec d×EVec d)).indicator (fun _=>1) p := by
  let S:Set (EVec d×EVec d):={p|dist p.1 p.2 ≤ 2*h}
  change (∫⁻x,ballSmoothPairKernel h x p)≤ballSmoothVolume d h*S.indicator (fun _=>1) p
  by_cases hp:p∈S
  · rw[indicator_of_mem hp,mul_one]
    have hh':∀x,ballSmoothPairKernel h x p ≤ ballSmoothIndicator h p.1 x:=by
      intro x
      unfold ballSmoothPairKernel
      rw[ballSmoothIndicator_symm h x p.1]
      apply mul_le_of_le_one_right (by positivity)
      unfold ballSmoothIndicator
      by_cases hx:p.2∈closedBall x h
      · rw[indicator_of_mem hx]
      · rw[indicator_of_notMem hx];exact bot_le
    exact (lintegral_mono hh').trans_eq (by rw[ballSmoothIndicator_lintegral,ballSmoothVolume_center])
  · rw[indicator_of_notMem hp,mul_zero]
    have hh':∀x,ballSmoothPairKernel h x p=0:=by
      intro x
      by_cases hx:p.1∈closedBall x h
      · have hy:p.2∉closedBall x h:=by
          intro hy
          apply hp
          change dist p.1 p.2 ≤ 2*h
          have H:=dist_triangle p.1 x p.2
          rw[dist_comm x p.2] at H
          have hx':dist p.1 x ≤ h:=hx
          have hy':dist p.2 x ≤ h:=hy
          linarith
        unfold ballSmoothPairKernel ballSmoothIndicator
        rw[indicator_of_notMem hy,mul_zero]
      · unfold ballSmoothPairKernel ballSmoothIndicator
        rw[indicator_of_notMem hx,zero_mul]
    rw[show (∫⁻x,ballSmoothPairKernel h x p)=∫⁻x,(0:ℝ≥0∞) from lintegral_congr hh',lintegral_zero]

theorem ballSmoothPairKernel_double_integral {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ](h:ℝ):
    (∫⁻x,(ballSmoothDensity μ h x)^2)=((ballSmoothVolume d h)⁻¹)^2*(∫⁻p,∫⁻x,ballSmoothPairKernel h x p∂volume∂μ.prod μ):=by
  let V:=ballSmoothVolume d h
  let K:=ballSmoothPairKernel (d:=d) h
  let W:=fun x=>∫⁻p,K x p∂μ.prod μ
  have hK:Measurable (Function.uncurry K):=ballSmoothPairKernel_measurable d h
  have hW:Measurable W:=hK.lintegral_prod_right
  have hSwap:(∫⁻x,W x)=(∫⁻p,∫⁻x,K x p∂volume∂μ.prod μ):=
    lintegral_lintegral_swap (μ:=volume) (ν:=μ.prod μ) (f:=K) hK.aemeasurable
  calc
    _=(∫⁻x,(V⁻¹)^2*W x):=lintegral_congr (ballSmoothDensity_sq_pair μ h)
    _=(V⁻¹)^2*(∫⁻x,W x):=lintegral_const_mul'' _ hW.aemeasurable
    _=_:=congrArg (fun a=>(V⁻¹)^2*a) hSwap

/-- Actual physical L² energy of a positive ball-smoothed measure is
bounded by the pair coincidence probability, with the correct h⁻ᵈ volume. -/
theorem actual_ball_smoothing_L2_pair {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ]
    {h:ℝ}(hh:0 < h):
    (∫⁻x,(ballSmoothDensity μ h x)^2)≤(ballSmoothVolume d h)⁻¹*
      (μ.prod μ) {p|dist p.1 p.2 ≤ 2*h}:=by
  let V:=ballSmoothVolume d h
  let S:Set (EVec d×EVec d):={p|dist p.1 p.2 ≤ 2*h}
  have hS:MeasurableSet S:=measurableSet_le (by fun_prop) measurable_const
  let W:=S.indicator (fun _=>(1:ℝ≥0∞))
  have hW:Measurable W:=measurable_const.indicator hS
  have hI:(∫⁻p,∫⁻x,ballSmoothPairKernel h x p∂volume∂μ.prod μ)≤V*(μ.prod μ) S:=by
    refine (lintegral_mono (ballSmoothPairKernel_row h)).trans_eq ?_
    change (∫⁻p,V*W p∂μ.prod μ)=V*(μ.prod μ) S
    rw[lintegral_const_mul'' V hW.aemeasurable]
    change V*(∫⁻p,S.indicator (fun _=>(1:ℝ≥0∞)) p∂μ.prod μ)=_
    rw[lintegral_indicator hS,setLIntegral_const,one_mul]
  rw[ballSmoothPairKernel_double_integral μ h]
  refine (mul_le_mul_right hI ((V⁻¹)^2)).trans_eq ?_
  rw[pow_two,←mul_assoc,mul_assoc V⁻¹ V⁻¹ V,
    ENNReal.inv_mul_cancel (ballSmoothVolume_pos hh).ne' (ballSmoothVolume_lt_top d h).ne,mul_one]

end
end R545.Actual
