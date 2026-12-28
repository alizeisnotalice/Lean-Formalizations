module
public import R552.ActualUniformRadialRatio
public import R552.ActualRootArcControl
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def uniformForcing (p : ℝ) : ℂ := (p/2:ℝ)*(uniformMoment p:ℂ)
def uniformRegularCoeff (p : ℝ) (w : ℂ) : ℂ := (p/2:ℝ)*(w+1)/w
def uniformRootRatio (p : ℝ) (w : ℂ) : ℂ := uniformHerglotz p w/(w-1)
def uniformRootRatioLimit (p : ℝ) : ℂ := -(uniformBoundaryDerivative p 1:ℂ)

theorem uniformRegularCoeff_one (p : ℝ) : uniformRegularCoeff p 1=(p:ℂ) := by
  unfold uniformRegularCoeff
  push_cast
  ring

theorem uniformRegularCoeff_continuousAt (p : ℝ) : ContinuousAt (uniformRegularCoeff p) 1 := by
  unfold uniformRegularCoeff
  exact ((continuousAt_const.mul (continuousAt_id.add continuousAt_const)).div continuousAt_id one_ne_zero)

theorem actual_uniformRegularCoeff_eq {p : ℝ} {w : ℂ} (hw : ‖w‖<1) :
    uniformRegularCoeff p w=(w-1)*((p/2:ℝ)*toothKernel 1 w)/w := by
  have hw1 : w-1≠0 := sub_ne_zero.mpr (by intro h; rw [h,norm_one] at hw; linarith)
  unfold uniformRegularCoeff toothKernel
  congr 1
  field_simp [hw1]

theorem actual_uniformRootRatio_ode {p : ℝ} (hp : 1<p) {w : ℂ} (hw : ‖w‖<1) (hw0 : w≠0) :
    HasDerivAt (uniformRootRatio p)
      (((uniformRegularCoeff p w-1)*uniformRootRatio p w+uniformForcing p/w)/(w-1)) w := by
  have hws : w-1≠0 := sub_ne_zero.mpr (by intro h; rw [h,norm_one] at hw; linarith)
  let H := uniformHerglotz p
  have hH : HasDerivAt H (deriv H w) w := (uniformHerglotz_hasDerivAt (by linarith : 0<p) hw).differentiableAt.hasDerivAt
  have h := hH.div ((hasDerivAt_id w).sub_const 1) hws
  have hode := actual_uniform_Herglotz_ODE hp hw
  rw [actual_uniformRegularCoeff_eq hw]
  convert h using 1
  · rfl
  · unfold uniformRootRatio uniformForcing
    change _=(deriv H w*(w-1)-H w*1)/(w-1)^2
    field_simp [hws,hw0]
    linear_combination -(w-1)*hode

theorem actual_uniformRootRatio_radial {p : ℝ} (hp : 1<p) :
    Tendsto (fun r : ℝ => uniformRootRatio p (r:ℂ)) (𝓝[<] 1) (𝓝 (uniformRootRatioLimit p)) :=
  actual_uniform_radial_limit hp

theorem actual_uniformRootRatioLimit_equation {p : ℝ} (hp : 1<p) :
    ((p:ℂ)-1)*uniformRootRatioLimit p+uniformForcing p=0 := by
  let H := uniformHerglotz p
  let F (r : ℝ) := H (r:ℂ)
  let K := uniformRootRatioLimit p
  have hz : F 1=0 := by unfold F H; rw [Complex.ofReal_one,actual_uniform_seam_zero hp]
  have hnorm {r : ℝ} (hr : r∈Ioo 0 1) : ‖(r:ℂ)‖<1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1]; exact hr.2
  have hd (r : ℝ) (hr : r∈Ioo 0 1) : HasDerivAt F (deriv H (r:ℂ)) r := by
    exact ((uniformHerglotz_hasDerivAt (by linarith : 0<p) (hnorm hr)).differentiableAt.hasDerivAt).comp_ofReal
  have he (r : ℝ) (hr : r∈Ioo 0 1) :
      deriv F r=uniformRegularCoeff p (r:ℂ)*uniformRootRatio p (r:ℂ)+uniformForcing p/(r:ℂ) := by
    rw [(hd r hr).deriv,actual_uniformRegularCoeff_eq (hnorm hr)]
    unfold uniformRootRatio uniformForcing
    have hw0 : (r:ℂ)≠0 := by exact_mod_cast hr.1.ne'
    have hws : (r:ℂ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast hr.2.ne)
    have ho := actual_uniform_Herglotz_ODE hp (hnorm hr)
    change deriv (uniformHerglotz p) (r:ℂ)=_
    rw [show deriv (uniformHerglotz p) (r:ℂ)=(p/2:ℝ)*(toothKernel 1 (r:ℂ)*uniformHerglotz p (r:ℂ)+(uniformMoment p:ℂ))/(r:ℂ) from (eq_div_iff hw0).mpr (by rw [mul_comm]; exact ho)]
    field_simp [hw0,hws]
  have hr : Ioo (0:ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT (by norm_num)
  have hratio := actual_uniformRootRatio_radial hp
  have hcoef : Tendsto (fun r : ℝ => uniformRegularCoeff p (r:ℂ)) (𝓝[<] 1) (𝓝 (p:ℂ)) := by
    rw [←uniformRegularCoeff_one p]
    exact ((uniformRegularCoeff_continuousAt p).tendsto.comp (Complex.continuous_ofReal.continuousAt.tendsto (x:=1))).mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun r : ℝ => uniformForcing p/(r:ℂ)) (𝓝[<] 1) (𝓝 (uniformForcing p)) := by
    have H : ContinuousAt (fun r : ℝ => uniformForcing p/(r:ℂ)) 1 := continuousAt_const.div Complex.continuous_ofReal.continuousAt (by norm_num)
    simpa using H.tendsto.mono_left nhdsWithin_le_nhds
  have hdlim : Tendsto (deriv F) (𝓝[<] 1) (𝓝 ((p:ℂ)*K+uniformForcing p)) := by
    apply ((hcoef.mul hratio).add hinv).congr'
    filter_upwards [hr] with r hr
    exact (he r hr).symm
  have hFcont : ContinuousWithinAt F (Ioo 0 1) 1 := by
    have hlim := actual_uniform_radial_limit hp
    have hz' : Tendsto (fun r : ℝ => (r:ℂ)-1) (𝓝[<] 1) (𝓝 (0:ℂ)) := by
      have hj : ContinuousAt (fun r : ℝ => (r:ℂ)-1) 1 := (Complex.continuous_ofReal.sub continuous_const).continuousAt
      simpa using hj.tendsto.mono_left nhdsWithin_le_nhds
    have HH := hlim.mul hz'
    rw [mul_zero] at HH
    have H' : Tendsto F (𝓝[<] 1) (𝓝 (F 1)) := by
      rw [hz]
      apply HH.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr (by exact_mod_cast (ne_of_lt hr)))
    exact H'.mono_left (nhdsWithin_mono _ Ioo_subset_Iio_self)
  have hder := hasDerivWithinAt_Iic_of_tendsto_deriv (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    hFcont hr hdlim
  have hsl := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (1:ℝ))).mp (hder.mono Iio_subset_Iic_self)
  have hsl' : Tendsto (fun r : ℝ => H (r:ℂ)/((r:ℂ)-1)) (𝓝[<] 1) (𝓝 ((p:ℂ)*K+uniformForcing p)) := by
    apply hsl.congr'
    filter_upwards with r
    unfold slope
    rw [hz,vsub_eq_sub,sub_zero,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one]
    exact mul_comm _ _
  have hEq := tendsto_nhds_unique (actual_uniform_radial_limit hp) hsl'
  change K=(p:ℂ)*K+uniformForcing p at hEq
  change ((p:ℂ)-1)*K+uniformForcing p=0
  linear_combination -hEq


end R552
