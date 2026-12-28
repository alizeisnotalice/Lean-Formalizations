module
public import R552.ActualDiskStationaryMoments
public import R552.ActualDiskBoundaryTransform
public import R552.ActualDiskAnalyticZeros
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal ComplexConjugate BigOperators

theorem actual_circle_projection_eq (D:ℂ→ℂ){w:ℂ}(hw:‖w‖<1):
    annularCauchyProjection D 1 w=∫x:CirclePoint,D (circleCoord x)*diskKernel w (circleCoord x) ∂circleProbability:=by
  let f(z:ℂ):ℂ:=D z*diskKernel w z
  change annularCauchyProjection D 1 w=∫x,f (circleCoord x)∂circleProbability
  rw[←actual_circleAverage_haar f,Real.circleAverage_eq_circleIntegral (by norm_num : (1:ℝ)≠0)]
  unfold annularCauchyProjection
  congr 1
  apply circleIntegral.integral_congr (by norm_num)
  intro z hz
  have hZ:‖z‖=1:=by simpa[Metric.mem_sphere,dist_zero_right] using hz
  have hzn:z≠0:=by intro h;simp[h] at hZ
  have hzw:z-w≠0:=by intro h;rw[sub_eq_zero.mp h] at hZ;linarith
  have hU:z*conj z=1:=by rw[Complex.mul_conj,Complex.normSq_eq_norm_sq,hZ];norm_num
  change (z-w)⁻¹*D z=(z-0)⁻¹ • f z
  unfold f diskKernel
  rw[sub_zero,smul_eq_mul]
  field_simp [diskKernel_den_ne hw hZ,hzn,hzw]
  linear_combination -D z*w*hU

def diskConjRatio (t z:ℂ):ℂ:=conj z/(1-t*conj z)

theorem diskConjRatio_continuousOn {t:ℂ}(ht:‖t‖<1):
    ContinuousOn (diskConjRatio t) (Metric.sphere 0 1):=by
  unfold diskConjRatio
  apply Complex.continuous_conj.continuousOn.div (continuous_const.sub (continuous_const.mul Complex.continuous_conj)).continuousOn
  intro z hz
  exact diskKernel_den_ne ht (by simpa[Metric.mem_sphere,dist_zero_right] using hz)

theorem diskConjRatio_conj_eq (t z:ℂ):
    conj (z/(1-conj t*z))=diskConjRatio t z:=by simp[diskConjRatio]

/-- Actual conjugate moments follow from complex weighted stationarity. -/
theorem actual_conj_moment_zero {m:ℂ→ℝ}{t:ℂ}{j:ℕ}
    (h:(∫x:CirclePoint,(m (circleCoord x):ℂ)*(circleCoord x/(1-conj t*circleCoord x))^j∂circleProbability)=0):
    (∫x:CirclePoint,(m (circleCoord x):ℂ)*(diskConjRatio t (circleCoord x))^j ∂circleProbability)=0:=by
  have H:=congrArg (starRingEnd ℂ) h
  rw[←integral_conj,map_zero] at H
  simpa only [map_mul,map_pow,Complex.conj_ofReal,diskConjRatio_conj_eq] using H

def diskOrderRemainder (m:ℂ→ℝ)(t:ℂ)(j:ℕ)(w:ℂ):ℂ:=
  annularCauchyProjection (fun z=>(m z:ℂ)*(diskConjRatio t z)^j*conj z) 1 w

theorem diskOrderRemainder_analytic {m:ℂ→ℝ}(hm:ContinuousOn m (Metric.sphere 0 1)){t:ℂ}(ht:‖t‖<1)(j:ℕ):
    AnalyticOnNhd ℂ (diskOrderRemainder m t j) (Metric.ball 0 1):=
  annularCauchyProjection_analytic (((Complex.continuous_ofReal.comp_continuousOn hm).mul
    ((diskConjRatio_continuousOn ht).pow j)).mul Complex.continuous_conj.continuousOn) zero_lt_one

theorem diskOrderRemainder_eq (m:ℂ→ℝ)(t:ℂ)(j:ℕ){w:ℂ}(hw:‖w‖<1):
    diskOrderRemainder m t j w=
      ∫x:CirclePoint,(m (circleCoord x):ℂ)*(diskConjRatio t (circleCoord x))^j*conj (circleCoord x)*diskKernel w (circleCoord x) ∂circleProbability:=
  actual_circle_projection_eq _ hw

theorem actual_disk_remainder_start {m:ℂ→ℝ}(hm:ContinuousOn m (Metric.sphere 0 1))
    (hMass:(∫x:CirclePoint,(m (circleCoord x):ℂ)∂circleProbability)=1)(t:ℂ){w:ℂ}(hw:‖w‖<1):
    weightedCauchy (fun x=>m (circleCoord x)) w-1=w*diskOrderRemainder m t 0 w:=by
  have hc:Continuous (fun x:CirclePoint=>(m (circleCoord x):ℂ)):=
    (Complex.continuous_ofReal.comp_continuousOn hm).comp_continuous (continuous_induced_dom.comp AddCircle.continuous_toCircle)
      (fun x=>by rw[Metric.mem_sphere,dist_zero_right,Circle.norm_coe])
  have hK:=diskKernel_continuous_circle hw
  have hI:Integrable (fun x:CirclePoint=>(m (circleCoord x):ℂ)*diskKernel w (circleCoord x)) circleProbability:=
    (hc.mul hK).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ:Integrable (fun x:CirclePoint=>(m (circleCoord x):ℂ)) circleProbability:=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw[weightedCauchy,←hMass,←integral_sub hI hJ,diskOrderRemainder_eq m t 0 hw,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold diskKernel
  simp only [pow_zero,mul_one]
  field_simp [diskKernel_den_ne hw (Circle.norm_coe _)]
  ring

theorem actual_disk_remainder_step {m:ℂ→ℝ}(hm:ContinuousOn m (Metric.sphere 0 1)){t w:ℂ}
    (ht:‖t‖<1)(hw:‖w‖<1)(j:ℕ)
    (hzero:(∫x:CirclePoint,(m (circleCoord x):ℂ)*(diskConjRatio t (circleCoord x))^(j+1)∂circleProbability)=0):
    diskOrderRemainder m t j w=(w-t)*diskOrderRemainder m t (j+1) w:=by
  have hz:Continuous (fun x:CirclePoint=>circleCoord x):=continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hzs(x:CirclePoint):circleCoord x∈Metric.sphere (0:ℂ) 1:=by rw[Metric.mem_sphere,dist_zero_right,Circle.norm_coe]
  have hc:Continuous (fun x:CirclePoint=>(m (circleCoord x):ℂ)):=(Complex.continuous_ofReal.comp_continuousOn hm).comp_continuous hz hzs
  have htC:Continuous (fun x:CirclePoint=>diskConjRatio t (circleCoord x)):=(diskConjRatio_continuousOn ht).comp_continuous hz hzs
  have hwC:=diskKernel_continuous_circle hw
  let f(x:CirclePoint):ℂ:=(m (circleCoord x):ℂ)*(diskConjRatio t (circleCoord x))^(j+1)
  let g(x:CirclePoint):ℂ:=f x*conj (circleCoord x)*diskKernel w (circleCoord x)
  have hf:Integrable f circleProbability:=(hc.mul (htC.pow _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg:Integrable g circleProbability:=(((hc.mul (htC.pow _)).mul (Complex.continuous_conj.comp hz)).mul hwC).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw[diskOrderRemainder_eq m t j hw,diskOrderRemainder_eq m t (j+1) hw]
  calc
    _=∫x,f x+(w-t)*g x∂circleProbability:=by
      apply integral_congr_ae
      filter_upwards with x
      let z:=circleCoord x
      have hT:1-t*conj z≠0:=diskKernel_den_ne ht (Circle.norm_coe _)
      have hW:1-w*conj z≠0:=diskKernel_den_ne hw (Circle.norm_coe _)
      change (m z:ℂ)*diskConjRatio t z^j*conj z*diskKernel w z=
        (m z:ℂ)*diskConjRatio t z^(j+1)+(w-t)*((m z:ℂ)*diskConjRatio t z^(j+1)*conj z*diskKernel w z)
      have hrel:conj z*diskKernel w z=diskConjRatio t z+(w-t)*diskConjRatio t z*conj z*diskKernel w z:=by
        unfold diskConjRatio diskKernel
        have hT':1-conj z*t≠0:=by simpa [mul_comm] using hT
        have hW':1-conj z*w≠0:=by simpa [mul_comm] using hW
        field_simp [hT,hW,hT',hW'] <;> ring
      rw[pow_succ]
      calc
        _=(m z:ℂ)*diskConjRatio t z^j*(conj z*diskKernel w z):=by ring
        _=_:=by rw[hrel];ring
    _=(w-t)*∫x,g x∂circleProbability:=by rw[integral_add hf (hg.const_mul _),integral_const_mul,show (∫x,f x∂circleProbability)=0 from hzero,zero_add]
    _=_:=rfl

theorem actual_disk_remainder_iterate {m:ℂ→ℝ}(hm:ContinuousOn m (Metric.sphere 0 1)){t w:ℂ}(ht:‖t‖<1)(hw:‖w‖<1)
    (N:ℕ)(hZero:∀j:ℕ,0<j→j≤N→(∫x:CirclePoint,(m (circleCoord x):ℂ)*diskConjRatio t (circleCoord x)^j∂circleProbability)=0):
    diskOrderRemainder m t 0 w=(w-t)^N*diskOrderRemainder m t N w:=by
  induction N with
  | zero=>simp
  | succ N ih=>
    rw [ih (fun j hj hjN=>hZero j hj (by omega)),actual_disk_remainder_step hm ht hw N (hZero (N+1) (by omega) (le_refl _)),pow_succ,mul_assoc]

/-- Genuine stationary moment vanishings yield full analytic multiplicities,
with the extra forced zero at the origin. -/
theorem actual_disk_transform_order {m:ℂ→ℝ}(hm:ContinuousOn m (Metric.sphere 0 1))
    (hMass:(∫x:CirclePoint,(m (circleCoord x):ℂ)∂circleProbability)=1)
    {M:ℂ→ℂ}(hM:∀w:ℂ,‖w‖<1→M w=weightedCauchy (fun x=>m (circleCoord x)) w)
    {t:ℂ}(ht:‖t‖<1)(N:ℕ)
    (hZero:∀j:ℕ,0<j→j≤N→(∫x:CirclePoint,(m (circleCoord x):ℂ)*diskConjRatio t (circleCoord x)^j∂circleProbability)=0):
    ((N+(if t=0 then 1 else 0):ℕ):ℕ∞)≤analyticOrderAt (fun z=>M z-1) t:=by
  have htb:t∈Metric.ball (0:ℂ) 1:=by simpa[Metric.mem_ball,dist_zero_right] using ht
  have hEv:(fun z:ℂ=>M z-1)=ᶠ[𝓝 t] fun z=>z*((z-t)^N*diskOrderRemainder m t N z):=by
    filter_upwards[Metric.isOpen_ball.mem_nhds htb] with z hz
    have hZ:‖z‖<1:=by simpa[Metric.mem_ball,dist_zero_right] using hz
    rw[hM z hZ,actual_disk_remainder_start hm hMass t hZ,actual_disk_remainder_iterate hm ht hZ N hZero]
  have hr:=diskOrderRemainder_analytic hm ht N t htb
  have hZ:AnalyticAt ℂ (fun z:ℂ=>z) t:=analyticAt_id
  have ht':AnalyticAt ℂ (fun z:ℂ=>z-t) t:=hZ.sub analyticAt_const
  have hP:AnalyticAt ℂ (fun z:ℂ=>(z-t)^N) t:=ht'.pow N
  rw[analyticOrderAt_congr hEv]
  change _≤analyticOrderAt ((fun z:ℂ=>z)*((fun z:ℂ=>(z-t)^N)*diskOrderRemainder m t N)) t
  rw[analyticOrderAt_mul hZ (hP.mul hr),analyticOrderAt_mul hP hr]
  have hpow:analyticOrderAt (fun z:ℂ=>(z-t)^N) t=N:=by
    change analyticOrderAt ((fun z:ℂ=>z-t)^N) t=_
    rw[analyticOrderAt_pow ht',analyticOrderAt_id_sub_const_self]
    simp
  rw[hpow]
  by_cases h:t=0
  · subst t
    have hOne:analyticOrderAt (fun z:ℂ=>z) 0=1:=by
      simpa only [sub_zero] using (analyticOrderAt_id_sub_const_self (c:=(0:ℂ)))
    simp only [ite_true,Nat.cast_add,Nat.cast_one,hOne,←add_assoc]
    rw [add_comm 1 (N:ℕ∞)]
    exact le_add_of_nonneg_right bot_le
  · simp only[if_neg h,add_zero]
    exact (le_add_of_nonneg_right (bot_le): (N:ℕ∞)≤(N:ℕ∞)+analyticOrderAt (diskOrderRemainder m t N) t).trans
      (le_add_of_nonneg_left (bot_le))
end R552
