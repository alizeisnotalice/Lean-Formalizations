module

public import R466.ActualBergmanPolar
public import R466.ActualProductPoissonReceiver
public import R466.ActualRectangleMaximal
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Banach

/-! ## R466.ActualBergmanSubmean -/

@[expose] public section
namespace R466
open MeasureTheory Metric Set Complex Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

theorem analytic_center_circle_submean (f:ℂ→ℂ) (r:ℝ) (hr:0<r)
    (hf:DifferentiableOn ℂ f (closedBall 0 r)) (s:ℝ) (hs:0<s):
    ‖f 0‖^s≤∫ ξ:Torus1,‖f ((↑r:ℂ)*circlePoint ξ)‖^s:=by
  have H:=actual_analytic_poisson_power f r hr 0 (by simpa using hr) hf s hs
  norm_num [poissonKernel,cauchyKernel] at H
  exact H

theorem analytic_center_disk_submean (f:ℂ→ℂ) (R:ℝ) (hR:0<R)
    (hf:DifferentiableOn ℂ f (closedBall 0 R)) (s:ℝ) (hs:0<s):
    (R^2)*‖f 0‖^s≤∫ w in closedBall 0 R,‖f w‖^s ∂areaMeasure:=by
  let g:ℂ→ℝ:= fun w=>‖f w‖^s
  have hg:ContinuousOn g (closedBall 0 R):=
    hf.continuousOn.norm.rpow_const (fun _ _=>Or.inr hs.le)
  rw [show (fun w=>‖f w‖^s)=g from rfl,disk_polar_integral g R hR hg]
  have hcont:ContinuousOn (fun r:ℝ=>(2*r) * (∫ ξ:Torus1,g ((↑r:ℂ)*circlePoint ξ))) (Icc 0 R):=by
    apply ContinuousOn.mul (by fun_prop)
    apply continuousOn_of_dominated
      (bound:=fun ξ:Torus1=>sSup (g '' closedBall (0:ℂ) R))
    · intro t ht
      apply Continuous.aestronglyMeasurable
      exact hg.comp_continuous (continuous_const.mul circlePoint_continuous) (fun ξ=>by
        simp [dist_zero_right,norm_mul,circlePoint_norm,abs_of_nonneg ht.1,ht.2])
    · intro t ht
      exact ae_of_all _ (fun ξ=>by
        have hw:(↑t:ℂ)*circlePoint ξ∈closedBall (0:ℂ) R:=by
          simp [dist_zero_right,norm_mul,circlePoint_norm,abs_of_nonneg ht.1,ht.2]
        rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact le_csSup ((isCompact_closedBall 0 R).image_of_continuousOn hg).bddAbove ⟨_,hw,rfl⟩)
    · exact integrable_const _
    · exact ae_of_all _ (fun ξ=>hg.comp (continuous_ofReal.mul continuous_const).continuousOn (fun t ht=>by
          simp [dist_zero_right,norm_mul,circlePoint_norm,abs_of_nonneg ht.1,ht.2]))

  have hI:IntegrableOn (fun r:ℝ=>(2*r) * (∫ ξ:Torus1,g ((↑r:ℂ)*circlePoint ξ))) (Ioo 0 R):=
    (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hL:IntegrableOn (fun r:ℝ=>(2*r)*‖f 0‖^s) (Ioo 0 R):=
    ((show Continuous (fun r:ℝ=>(2*r)*‖f 0‖^s) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hineq:=setIntegral_mono_on hL hI measurableSet_Ioo (fun r hr=>mul_le_mul_of_nonneg_left
    (analytic_center_circle_submean f r hr.1 (hf.mono (closedBall_subset_closedBall hr.2.le)) s hs)
    (by linarith [hr.1]))
  have hcalc:(∫ r in Ioo (0:ℝ) R,(2*r)*‖f 0‖^s)=R^2*‖f 0‖^s:=by
    rw [restrict_Ioo_eq_restrict_Ioc,←intervalIntegral.integral_of_le hR.le]
    simp_rw [mul_assoc,intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,integral_id]
    ring
  rw [hcalc] at hineq
  exact hineq

instance areaMeasure_finiteCompacts : IsFiniteMeasureOnCompacts areaMeasure := by
  unfold areaMeasure
  rw [ENNReal.ofReal_eq_coe_nnreal (by positivity : (0:ℝ)≤1/Real.pi)]
  rw [←ENNReal.smul_def]
  infer_instance

instance areaMeasure_addInvariant : areaMeasure.IsAddLeftInvariant := by
  unfold areaMeasure
  infer_instance

theorem analytic_disk_submean (f:ℂ→ℂ) (z:ℂ) (r:ℝ) (hr:0<r)
    (hf:DifferentiableOn ℂ f (closedBall z r)) (s:ℝ) (hs:0<s):
    ENNReal.ofReal (r^2)*ENNReal.ofReal (‖f z‖^s)≤
      ∫⁻ w in closedBall z r,ENNReal.ofReal (‖f w‖^s) ∂areaMeasure:=by
  let g:ℂ→ℂ:=fun w=>f (w+z)
  have hg:DifferentiableOn ℂ g (closedBall 0 r):=hf.comp (differentiableOn_id.add (differentiableOn_const z))
    (fun w hw=>by simpa [dist_eq_norm] using hw)
  have H:=analytic_center_disk_submean g r hr hg s hs
  have htrans:(∫ w in closedBall (0:ℂ) r,‖g w‖^s ∂areaMeasure)=
      ∫ w in closedBall z r,‖f w‖^s ∂areaMeasure:=by
    rw [←integral_indicator measurableSet_closedBall,←integral_indicator measurableSet_closedBall]
    rw [←integral_add_right_eq_self (μ:=areaMeasure) ((closedBall z r).indicator (fun w=>‖f w‖^s)) z]
    apply integral_congr_ae
    filter_upwards with w
    have he:w+z∈closedBall z r ↔ w∈closedBall (0:ℂ) r:=by simp [dist_eq_norm]
    by_cases hw:w∈closedBall (0:ℂ) r
    · rw [indicator_of_mem hw,indicator_of_mem (he.mpr hw)]
    · rw [indicator_of_notMem hw,indicator_of_notMem (fun h=>hw (he.mp h))]
  rw [htrans] at H
  have H':r^2*‖f z‖^s≤∫ w in closedBall z r,‖f w‖^s ∂areaMeasure:=by simpa [g] using H
  rw [←ENNReal.ofReal_mul (sq_nonneg r),←ofReal_integral_eq_lintegral_ofReal
    ((hf.continuousOn.norm.rpow_const (fun _ _=>Or.inr hs.le)).integrableOn_compact
      (isCompact_closedBall z r))
    (ae_of_all _ (fun _=>Real.rpow_nonneg (norm_nonneg _) _))]
  exact ENNReal.ofReal_le_ofReal H'

theorem polydiscAnalytic_measurable_zero {d:ℕ} (f:(Fin d→ℂ)→ℂ)
    (hf:PolydiscAnalytic f) (hzero:∀ x∉polydisc d 1,f x=0):Measurable f:=by
  have H:((polydisc d 1).piecewise f (fun _=>0))=f:=by
    funext x
    by_cases h:x∈polydisc d 1 <;> simp [h,hzero]
  rw [←H]
  exact hf.1.measurable_piecewise continuousOn_const (polydisc_isOpen d 1).measurableSet

theorem product_disk_submean {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f) (hm:Measurable f)
    (z:Fin d→ℂ) (r:Fin d→ℝ) (hr:∀ j,0<r j) (hzr:∀ j,‖z j‖+r j<1) (s:ℝ) (hs:0<s):
    (∏ j,areaMeasure (closedBall (z j) (r j)))*ENNReal.ofReal (‖f z‖^s) ≤
      ∫⁻ w in univ.pi (fun j=>closedBall (z j) (r j)),
        ENNReal.ofReal (‖f w‖^s) ∂bergmanMeasure d :=by
  induction d with
  | zero=>
    have hU:univ.pi (fun j:Fin 0=>closedBall (z j) (r j))=univ:=by ext x;simp
    simp only [hU,Measure.restrict_univ,Finset.univ_eq_empty,Finset.prod_empty,one_mul]
    have H:∀ w:Fin 0→ℂ,f w=f z:=fun w=>congrArg f (Subsingleton.elim _ _)
    simp [H,bergmanMeasure,Measure.pi_empty_univ]
  | succ n ih=>
    let zt:=Fin.tail z
    let rt:=Fin.tail r
    have hzt:zt∈polydisc n 1:=fun j=>by have H:=hzr j.succ; have H':=hr j.succ;dsimp [zt,Fin.tail];linarith
    let A:=∏ j:Fin n,areaMeasure (closedBall (zt j) (rt j))
    have hHead:DifferentiableOn ℂ (fun t=>f (Fin.cons t zt)) (closedBall (z 0) (r 0)):=by
      apply (analytic_slice_head f hf zt hzt).mono
      intro t ht
      have H:=norm_le_norm_add_norm_sub' t (z 0)
      have ht':‖t-z 0‖≤r 0:=by simpa [dist_eq_norm] using ht
      have K:=hzr 0
      simpa [dist_zero_right] using (show ‖t‖<1 by linarith)
    have H0:=analytic_disk_submean _ (z 0) (r 0) (hr 0) hHead s hs
    rw [←area_volume (z 0) (r 0) (hr 0).le,Fin.cons_self_tail] at H0
    unfold bergmanMeasure
    rw [Measure.restrict_pi_pi,lintegral_product_split _ _ (by fun_prop)]
    rw [Fin.prod_univ_succ]
    change areaMeasure (closedBall (z 0) (r 0))*A*ENNReal.ofReal (‖f z‖^s) ≤ _
    calc
      _=A*(areaMeasure (closedBall (z 0) (r 0))*ENNReal.ofReal (‖f z‖^s)):=by ac_rfl
      _≤A*(∫⁻ t in closedBall (z 0) (r 0),ENNReal.ofReal (‖f (Fin.cons t zt)‖^s) ∂areaMeasure):=mul_le_mul_right H0 _
      _=∫⁻ t in closedBall (z 0) (r 0),A*ENNReal.ofReal (‖f (Fin.cons t zt)‖^s) ∂areaMeasure:=by
        rw [lintegral_const_mul _]
        apply Measurable.ennreal_ofReal
        apply Measurable.pow_const
        apply Measurable.norm
        apply hm.comp
        exact measurable_cons.comp measurable_prodMk_right
      _≤_:=by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with t ht
        have H:=norm_le_norm_add_norm_sub' t (z 0)
        have ht':‖t-z 0‖≤r 0:=by simpa [dist_eq_norm] using ht
        have ht1:‖t‖<1:=by linarith [hzr 0]
        have Hm:Measurable (fun x:Fin n→ℂ=>f (Fin.cons t x)):=hm.comp (continuous_cons_const t).measurable
        have H':=ih (fun x=>f (Fin.cons t x)) (analytic_slice_tail f hf t ht1) Hm zt rt
          (fun j=>hr j.succ) (fun j=>hzr j.succ)
        unfold bergmanMeasure at H'
        rw [Measure.restrict_pi_pi] at H'
        exact H'
end
end R466

end

/-! ## R466.ActualBergmanReproduce -/

@[expose] public section
namespace R466
open MeasureTheory Metric Set Complex Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000

def oneBergmanConj (z w:ℂ):ℂ:=(1-z*(starRingEnd ℂ) w)⁻¹^2

theorem disk_den_ne (z w:ℂ) (hz:‖z‖<1) (hw:‖w‖≤1):1-z*(starRingEnd ℂ) w≠0:=by
  intro h
  have H:=congrArg norm (sub_eq_zero.mp h)
  rw [norm_one,norm_mul,Complex.norm_conj] at H
  nlinarith [norm_nonneg z,norm_nonneg w]

theorem oneBergmanConj_continuousOn (z:ℂ) (hz:‖z‖<1) :
    ContinuousOn (oneBergmanConj z) (closedBall 0 1):=by
  unfold oneBergmanConj
  apply ContinuousOn.pow
  apply ContinuousOn.inv₀
  · exact (continuous_const.sub (continuous_const.mul Complex.continuous_conj)).continuousOn
  · intro w hw
    exact disk_den_ne z w hz (by simpa [dist_zero_right] using hw)

theorem circle_radius_norm (r:ℝ) (hr:0≤r) (ξ:Torus1):
    ‖(↑r:ℂ)*circlePoint ξ‖=r:=by
  rw [norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]

theorem torus_circleIntegral (F:ℂ→ℂ) (r:ℝ):
    (∮ z:ℂ in C(0,r),F z)=(2*↑Real.pi*I) * (∫ ξ:Torus1,((↑r:ℂ)*circlePoint ξ)*F ((↑r:ℂ)*circlePoint ξ)):=by
  let G:ℝ→ℂ:=fun t=>circleMap 0 r t*F (circleMap 0 r t)
  have hG:(∮ z:ℂ in C(0,r),F z)=I*(∫ t in (0:ℝ)..2*Real.pi,G t):=by
    rw [circleIntegral,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    simp only [deriv_circleMap,smul_eq_mul,G]
    ring
  rw [hG]
  have htorus:(∫ ξ:Torus1,((↑r:ℂ)*circlePoint ξ)*F ((↑r:ℂ)*circlePoint ξ))=
      (∫ t in (0:ℝ)..1,G (2*Real.pi*t)):=by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    have He:=AddCircle.integral_preimage 1 (E:=ℂ) 0 (fun ξ:Torus1=>((↑r:ℂ)*circlePoint ξ)*F ((↑r:ℂ)*circlePoint ξ))
    simp only [zero_add,radial_circlePoint_coe] at He
    exact He.symm
  rw [htorus,intervalIntegral.integral_comp_mul_left G (by positivity : (2*Real.pi)≠0),mul_zero,mul_one,Complex.real_smul]
  push_cast
  have hpi':(2*↑Real.pi:ℂ)≠0:=by exact_mod_cast (show 2*Real.pi≠0 by positivity)
  field_simp <;> ring

theorem torus_inv_square_zero (r:ℝ) (a:ℂ):
    (∫ ξ:Torus1,((↑r:ℂ)*circlePoint ξ)*(((↑r:ℂ)*circlePoint ξ-a)⁻¹)^2)=0:=by
  have H:=circleIntegral.integral_sub_zpow_of_ne (n:=(-2:ℤ)) (by decide) (0:ℂ) a r
  rw [torus_circleIntegral] at H
  have H':(2*↑Real.pi*I:ℂ)≠0:=by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have H0: (∫ ξ:Torus1,((↑r:ℂ)*circlePoint ξ)*(((↑r:ℂ)*circlePoint ξ-a)^(-2:ℤ)))=0:=(mul_eq_zero.mp H).resolve_left H'
  convert H0 using 1
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [show (-2:ℤ)=-(2:ℤ) by norm_num,zpow_neg]
  change _=↑r*circlePoint ξ*(((↑r*circlePoint ξ-a)^ (2:ℕ))⁻¹)
  rw [inv_pow]

/-- Cauchy derivative receiver at arbitrary interior point, via the genuinely
holomorphic removable difference quotient and the exact zero contour integral. -/
theorem torus_cauchy_derivative (F:ℂ→ℂ) (r:ℝ) (hr:0<r) (a:ℂ) (ha:‖a‖<r)
    (hF:DifferentiableOn ℂ F (closedBall 0 r)):
    (∫ ξ:Torus1,((↑r:ℂ)*circlePoint ξ)*(((↑r:ℂ)*circlePoint ξ-a)⁻¹)^2*F ((↑r:ℂ)*circlePoint ξ))=deriv F a:=by
  let w:=fun ξ:Torus1=>(↑r:ℂ)*circlePoint ξ
  have hw:Continuous w:=continuous_const.mul circlePoint_continuous
  have hwa:∀ ξ,w ξ≠a:=fun ξ h=>by
    have hnorm:=congrArg norm h
    rw [circle_radius_norm r hr.le] at hnorm
    linarith
  have hFa:DifferentiableOn ℂ (dslope F a) (closedBall 0 r):=
    (Complex.differentiableOn_dslope (closedBall_mem_nhds_of_mem (by simpa [dist_zero_right] using ha))).mpr hF
  have H:=actual_cauchy_torus (dslope F a) r hr a ha hFa
  rw [dslope_same] at H
  have hK:Continuous (fun ξ=>w ξ*(w ξ-a)⁻¹^2):=
    hw.mul (((hw.sub continuous_const).inv₀ (fun ξ=>sub_ne_zero.mpr (hwa ξ))).pow 2)
  have hFw:Continuous (fun ξ=>F (w ξ)):=hF.continuousOn.comp_continuous hw (fun ξ=>by
    change dist (w ξ) 0≤r
    rw [dist_zero_right]
    change ‖(↑r:ℂ)*circlePoint ξ‖≤r
    rw [circle_radius_norm r hr.le])
  have hEq:(∫ ξ:Torus1,w ξ*(w ξ-a)⁻¹*(dslope F a) (w ξ))=
      (∫ ξ:Torus1,w ξ*(w ξ-a)⁻¹^2*F (w ξ))-(∫ ξ:Torus1,w ξ*(w ξ-a)⁻¹^2*F a):=by
    rw [←integral_sub (f:=fun ξ=>w ξ*(w ξ-a)⁻¹^2*F (w ξ))
      (g:=fun ξ=>w ξ*(w ξ-a)⁻¹^2*F a)
      (continuous_torus_integrable _ (hK.mul hFw)) (continuous_torus_integrable _ (hK.mul continuous_const))]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [dslope_of_ne _ (hwa ξ),slope_def_field]
    ring
  change (∫ ξ:Torus1,w ξ*(w ξ-a)⁻¹*(dslope F a) (w ξ))=deriv F a at H
  rw [hEq,integral_mul_const,show (∫ ξ:Torus1,w ξ*(w ξ-a)⁻¹^2)=0 from torus_inv_square_zero r a,zero_mul,sub_zero] at H
  exact H

theorem bergman_angular_derivative (f:ℂ→ℂ) (r:ℝ) (hr:0<r) (hr1:r≤1)
    (z:ℂ) (hz:‖z‖<1) (hf:DifferentiableOn ℂ f (closedBall 0 r)):
    (∫ ξ:Torus1,oneBergmanConj z ((↑r:ℂ)*circlePoint ξ)*f ((↑r:ℂ)*circlePoint ξ)) =
      deriv (fun w:ℂ=>w*f w) ((↑(r^2):ℂ)*z):=by
  let a:ℂ:=(↑(r^2):ℂ)*z
  have ha:‖a‖<r:=by
    unfold a
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)]
    nlinarith [norm_nonneg z,mul_lt_mul_of_pos_left hz (sq_pos_of_pos hr)]
  have H:=torus_cauchy_derivative (fun w=>w*f w) r hr a ha (differentiableOn_id.mul hf)
  rw [←H]
  apply integral_congr_ae
  filter_upwards with ξ
  let w:ℂ:=(↑r:ℂ)*circlePoint ξ
  have hw:‖w‖=r:=circle_radius_norm r hr.le ξ
  have hw0:w≠0:=norm_ne_zero_iff.mp (by rw [hw]; exact hr.ne')
  have hadd:w*(starRingEnd ℂ) w=(↑(r^2):ℂ):=by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hw]
  have hn:w-a≠0:=by intro h; have H:=congrArg norm (sub_eq_zero.mp h); rw [hw] at H;linarith
  have hden:1-z*(starRingEnd ℂ) w≠0:=disk_den_ne z w hz (hw.trans_le hr1)
  have he: w*(1-z*(starRingEnd ℂ) w)=w-a:=by
    dsimp [a]
    calc
      _=w-z*(w*(starRingEnd ℂ) w):=by ring
      _=_:=by rw [hadd];ring
  change oneBergmanConj z w*f w=w*(w-a)⁻¹^2*(w*f w)
  unfold oneBergmanConj
  field_simp [hden,hn]
  rw [←he]
  ring

/-- True interior closed-disk Bergman reproducing formula with exact mass R². -/
theorem actual_bergman_radius (f:ℂ→ℂ) (R:ℝ) (hR:0<R) (hR1:R<1)
    (z:ℂ) (hz:‖z‖<1) (hf:DifferentiableOn ℂ f (ball 0 1)):
    (∫ w in closedBall 0 R,oneBergmanConj z w*f w ∂areaMeasure) =
      (↑(R^2):ℂ)*f ((↑(R^2):ℂ)*z) := by
  have hfc:ContinuousOn f (closedBall 0 R):=hf.continuousOn.mono (fun w hw=>by
    exact lt_of_le_of_lt hw hR1)
  have hkc:ContinuousOn (oneBergmanConj z) (closedBall 0 R):=
    (oneBergmanConj_continuousOn z hz).mono (closedBall_subset_closedBall hR1.le)
  rw [disk_polar_integral (fun w=>oneBergmanConj z w*f w) R hR (hkc.mul hfc)]
  let G:ℂ→ℂ:=fun w=>w*f w
  let H:ℝ→ℂ:=fun t=>(↑(t^2):ℂ)*f ((↑(t^2):ℂ)*z)
  let D:ℝ→ℂ:=fun t=>(↑(2*t):ℂ)*deriv G ((↑(t^2):ℂ)*z)
  have hD:∀ t∈Icc (0:ℝ) R,HasDerivAt H (D t) t:=by
    intro t ht
    have ha:‖(↑(t^2):ℂ)*z‖<1:=by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t)]
      nlinarith [norm_nonneg z,ht.1,ht.2]
    have hfa := hf.differentiableAt (isOpen_ball.mem_nhds (show (↑(t^2):ℂ)*z∈ball 0 1 by simpa [dist_zero_right] using ha))
    have hG : HasDerivAt f (deriv f ((↑t:ℂ)^2*z)) ((↑t:ℂ)^2*z) := by exact_mod_cast hfa.hasDerivAt
    have htD := ((hasDerivAt_id (↑t:ℂ)).pow 2)
    have hs := htD.mul_const z
    have hcomp := hG.comp (↑t:ℂ) hs
    have hfinal := (htD.mul hcomp).comp_ofReal
    have hGderiv : deriv G ((↑(t^2):ℂ)*z)= f ((↑(t^2):ℂ)*z)+(↑(t^2):ℂ)*z*deriv f ((↑(t^2):ℂ)*z):=by
      have hh := (hasDerivAt_id' ((↑(t^2):ℂ)*z)).fun_mul hfa.hasDerivAt
      simpa [G] using hh.deriv
    convert hfinal using 1
    · funext y
      simp [H]
    · dsimp [D]
      rw [hGderiv]
      simp only [id_eq,Function.comp_apply,show (2-1:ℕ)=1 by norm_num, pow_one,mul_one]
      push_cast
      ring
  have hDc:ContinuousOn D (Icc 0 R):=by
    have hGdiff : DifferentiableOn ℂ G (ball 0 1):=differentiableOn_id.mul hf
    have hderiv : ContinuousOn (deriv G) (ball 0 1):=(hGdiff.deriv isOpen_ball).continuousOn
    apply ContinuousOn.mul (by fun_prop)
    apply hderiv.comp (by fun_prop)
    intro t ht
    change dist ((↑(t^2):ℂ)*z) 0<1
    rw [dist_zero_right]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t)]
    nlinarith [norm_nonneg z,ht.1,ht.2]
  have hInt:IntervalIntegrable D volume 0 R:= (show ContinuousOn D (uIcc 0 R) by rwa [uIcc_of_le hR.le]).intervalIntegrable
  have hFund:=intervalIntegral.integral_eq_sub_of_hasDerivAt (by rw [uIcc_of_le hR.le]; exact hD) hInt
  rw [intervalIntegral.integral_of_le hR.le,←restrict_Ioo_eq_restrict_Ioc] at hFund
  have heq:(∫ r in Ioo (0:ℝ) R,(2*r) • ∫ ξ:Torus1,oneBergmanConj z ((↑r:ℂ)*circlePoint ξ)*f ((↑r:ℂ)*circlePoint ξ))=
      (∫ r in Ioo (0:ℝ) R,D r):=by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    have hfr : DifferentiableOn ℂ f (closedBall 0 r):=hf.mono (fun w hw=>lt_of_le_of_lt hw (lt_trans hr.2 hR1))
    dsimp only
    rw [bergman_angular_derivative f r hr.1 (hr.2.trans hR1).le z hz hfr]
    rfl
  rw [heq,hFund]
  simp [H]
end
end R466

end

/-! ## R466.ActualBergmanProductRepro -/

@[expose] public section
namespace R466
open MeasureTheory Metric Set Complex Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000

def productBergmanConj {d:ℕ} (z w:Fin d→ℂ):ℂ:=∏ j,oneBergmanConj (z j) (w j)

theorem closedPolydisc_eq_pi (d:ℕ) (R:ℝ):closedPolydisc d R=univ.pi (fun _:Fin d=>closedBall (0:ℂ) R):=by
  ext x
  simp [closedPolydisc,Set.mem_pi,dist_zero_right]

theorem polydisc_eq_pi (d:ℕ) (R:ℝ):polydisc d R=univ.pi (fun _:Fin d=>ball (0:ℂ) R):=by
  ext x
  simp [polydisc,Set.mem_pi,dist_zero_right]

theorem closedPolydisc_compact (d:ℕ) (R:ℝ):IsCompact (closedPolydisc d R):=by
  rw [closedPolydisc_eq_pi]
  exact isCompact_univ_pi (fun _=>isCompact_closedBall _ _)

instance bergmanMeasure_finiteCompacts (d:ℕ):IsFiniteMeasureOnCompacts (bergmanMeasure d):=by
  unfold bergmanMeasure
  infer_instance

theorem productBergmanConj_continuousOn {d:ℕ} (z:Fin d→ℂ) (hz:z∈polydisc d 1) :
    ContinuousOn (productBergmanConj z) (closedPolydisc d 1):=by
  apply continuousOn_finsetProd _
  intro j hj
  exact (oneBergmanConj_continuousOn _ (hz j)).comp (continuous_apply j).continuousOn
    (fun w hw=>by simpa [dist_zero_right] using hw j)

theorem productBergmanConj_integrableOn {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f)
    (R:ℝ) (hR: R<1) (z:Fin d→ℂ) (hz:z∈polydisc d 1) :
    IntegrableOn (fun w=>productBergmanConj z w*f w) (closedPolydisc d R) (bergmanMeasure d):=by
  apply ContinuousOn.integrableOn_compact (closedPolydisc_compact d R)
  have h1:closedPolydisc d R⊆closedPolydisc d 1:=fun w hw j=>(hw j).trans hR.le
  have h2:closedPolydisc d R⊆polydisc d 1:=fun w hw j=>(hw j).trans_lt hR
  exact ((productBergmanConj_continuousOn z hz).mono h1).mul (hf.1.mono h2)

theorem integral_product_split {n:ℕ} (μs:Fin (n+1)→Measure ℂ) [∀ i,SigmaFinite (μs i)]
    (F:(Fin (n+1)→ℂ)→ℂ) (hf:Integrable F (Measure.pi μs)) :
    (∫ x,F x ∂Measure.pi μs) =
      ∫ a, (∫ y:Fin n→ℂ,F (Fin.cons a y) ∂Measure.pi (fun j=>μs j.succ)) ∂μs 0 := by
  let P := (measurePreserving_piFinSuccAbove μs 0).symm
  rw [←P.integral_comp']
  have hi := (P.integrable_comp hf.aestronglyMeasurable).mpr hf
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
    Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq] at hi ⊢
  exact integral_prod _ hi

/-- True closed product-disk area reproducing identity, not assumed from Hardy. -/
theorem actual_product_bergman_radius {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f)
    (R:ℝ) (hR:0<R) (hR1:R<1) (z:Fin d→ℂ) (hz:z∈polydisc d 1) :
    (∫ w in closedPolydisc d R,productBergmanConj z w*f w ∂bergmanMeasure d) =
      (↑(R^2):ℂ)^d*f (fun j=>(↑(R^2):ℂ)*z j) := by
  induction d with
  | zero=>
    have hU:closedPolydisc 0 R=univ:=by ext x;simp [closedPolydisc]
    have H:∀ w:Fin 0→ℂ,f w=f (fun j=>(↑(R^2):ℂ)*z j):=fun w=>congrArg f (Subsingleton.elim _ _)
    simp [hU,productBergmanConj,bergmanMeasure,H,Measure.pi_empty_univ,Measure.real]
  | succ n ih=>
    let F:=fun w=>productBergmanConj z w*f w
    let μs:Fin (n+1)→Measure ℂ:=fun _=>areaMeasure.restrict (closedBall 0 R)
    have hI:Integrable F (Measure.pi μs):=by
      have H:=productBergmanConj_integrableOn f hf R hR1 z hz
      rw [closedPolydisc_eq_pi,bergmanMeasure,IntegrableOn,Measure.restrict_pi_pi] at H
      exact H
    unfold bergmanMeasure
    rw [closedPolydisc_eq_pi,Measure.restrict_pi_pi,integral_product_split _ F hI]
    let zt:=Fin.tail z
    let aT:Fin n→ℂ:=fun j=>(↑(R^2):ℂ)*zt j
    have hAT:aT∈polydisc n 1:=by
      intro j
      have h:=hz j.succ
      unfold aT zt Fin.tail
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (z j.succ)]
    have hInner:∀ a∈closedBall (0:ℂ) R,
        (∫ y:Fin n→ℂ,F (Fin.cons a y) ∂Measure.pi (fun j=>μs j.succ)) =
          oneBergmanConj (z 0) a*((↑(R^2):ℂ)^n*f (Fin.cons a aT)):=by
      intro a ha
      have ha1:‖a‖<1:=lt_of_le_of_lt (by simpa [dist_zero_right] using ha) hR1
      have H:=ih (fun y=>f (Fin.cons a y)) (analytic_slice_tail f hf a ha1) zt (fun j=>hz j.succ)
      rw [closedPolydisc_eq_pi,bergmanMeasure,Measure.restrict_pi_pi] at H
      calc
        _=∫ y:Fin n→ℂ,oneBergmanConj (z 0) a*(productBergmanConj zt y*f (Fin.cons a y)) ∂Measure.pi (fun j=>μs j.succ):=by
          apply integral_congr_ae
          filter_upwards with y
          unfold F productBergmanConj zt
          rw [Fin.prod_univ_succ,Fin.cons_zero,mul_assoc]
          simp only [Fin.cons_succ,Fin.tail]
        _=_:=by rw [integral_const_mul]; exact congrArg (fun t=>oneBergmanConj (z 0) a*t) H
    have hOuter:(∫ a,(∫ y:Fin n→ℂ,F (Fin.cons a y) ∂Measure.pi (fun j=>μs j.succ)) ∂μs 0)=
       ∫ a in closedBall 0 R,oneBergmanConj (z 0) a*((↑(R^2):ℂ)^n*f (Fin.cons a aT)) ∂areaMeasure:=by
      apply setIntegral_congr_fun measurableSet_closedBall hInner
    rw [hOuter]
    have he:(∫ a in closedBall 0 R,oneBergmanConj (z 0) a*((↑(R^2):ℂ)^n*f (Fin.cons a aT)) ∂areaMeasure)=
      (↑(R^2):ℂ)^n*(∫ a in closedBall 0 R,oneBergmanConj (z 0) a*f (Fin.cons a aT) ∂areaMeasure):=by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with a
      ring
    rw [he,actual_bergman_radius (fun a=>f (Fin.cons a aT)) R hR hR1 (z 0) (hz 0)
      (analytic_slice_head f hf aT hAT),pow_succ (↑(R^2):ℂ) n,←mul_assoc]
    congr 2
    funext j
    cases j using Fin.cases <;> rfl

theorem productBergmanConj_bound {d:ℕ} (z:Fin d→ℂ) (hz:z∈polydisc d 1) :
    ∃ C:ℝ,0<C ∧ ∀ w∈polydisc d 1,‖productBergmanConj z w‖≤C:=by
  let C:=∏ j,((1-‖z j‖)⁻¹)^2
  have hC:0<C:=Finset.prod_pos (fun j _=>pow_pos (inv_pos.mpr (sub_pos.mpr (hz j))) _)
  refine ⟨C,hC,?_⟩
  intro w hw
  unfold C productBergmanConj
  rw [norm_prod]
  apply Finset.prod_le_prod₀ (fun j _=>norm_nonneg _)
  intro j hj
  have H:=norm_le_norm_add_norm_sub' (1:ℂ) (z j*(starRingEnd ℂ) (w j))
  rw [norm_one,norm_mul,Complex.norm_conj] at H
  have hD:1-‖z j‖≤‖1-z j*(starRingEnd ℂ) (w j)‖:=by
    have Hmul:‖z j‖*‖w j‖≤‖z j‖:=mul_le_of_le_one_right (norm_nonneg _) (hw j).le
    linarith
  unfold oneBergmanConj
  rw [norm_pow,norm_inv]
  exact pow_le_pow_left₀ (norm_nonneg _ |> inv_nonneg.mpr) ((inv_le_inv₀ (lt_of_lt_of_le (sub_pos.mpr (hz j)) hD)
    (sub_pos.mpr (hz j))).mpr hD) _

/-- Full actual product Bergman reproduction for every area-integrable
analytic f. Exhaust closed radii; no boundary regularity premise. -/
theorem actual_product_bergman {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f)
    (hi:IntegrableOn f (polydisc d 1) (bergmanMeasure d))
    (z:Fin d→ℂ) (hz:z∈polydisc d 1):
    (∫ w in polydisc d 1,productBergmanConj z w*f w ∂bergmanMeasure d)=f z:=by
  obtain ⟨C,hC,hB⟩:=productBergmanConj_bound z hz
  have hKI:IntegrableOn (fun w=>productBergmanConj z w*f w) (polydisc d 1) (bergmanMeasure d):=by
    apply (hi.norm.const_mul C).mono'
    · exact (((productBergmanConj_continuousOn z hz).mono (fun w hw j=>(hw j).le)).mul hf.1).aestronglyMeasurable
        (polydisc_isOpen d 1).measurableSet
    · filter_upwards [ae_restrict_mem (polydisc_isOpen d 1).measurableSet] with w hw
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB w hw) (norm_nonneg _)
  let R:ℕ→ℝ:=fun n=>1-(1/((n:ℝ)+2))
  have hR:∀ n,0<R n∧R n<1:=fun n=>by
    have H:0<((n:ℝ)+2):=by positivity
    have H1:1/((n:ℝ)+2)<1:=(div_lt_one H).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    exact ⟨by dsimp [R];linarith,by dsimp [R];linarith [one_div_pos.mpr H]⟩
  have hRt:Tendsto R atTop (nhds 1):=by
    have H:Tendsto (fun n:ℕ=>(n:ℝ)+2) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa [R,one_div] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp H)
  have hRm:Monotone R:=by
    intro m n h
    unfold R
    have hm:0<(m:ℝ)+2:=by positivity
    have hn:0<(n:ℝ)+2:=by positivity
    have H:=one_div_le_one_div_of_le hm (show (m:ℝ)+2≤(n:ℝ)+2 by exact add_le_add_left (by exact_mod_cast h) _)
    linarith
  have hUnion:(⋃ n,closedPolydisc d (R n))=polydisc d 1:=by
    ext w
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n,hn⟩ j
      exact (hn j).trans_lt (hR n).2
    · intro hw
      obtain ⟨s,hs0,hs1,hs⟩:=polydisc_member_uniform_radius w hw
      have ha:= (tendsto_order.mp hRt).1 s hs1
      obtain ⟨n,hn⟩:=ha.exists
      exact ⟨n,fun j=>(hs j).trans hn.le⟩
  have hsem:∀ n,MeasurableSet (closedPolydisc d (R n)):=fun n=>(closedPolydisc_compact d (R n)).measurableSet
  have hsm:Monotone (fun n=>closedPolydisc d (R n)):=fun m n hm w hw j=>(hw j).trans (hRm hm)
  have H:=tendsto_setIntegral_of_monotone hsem hsm (by rwa [hUnion])
  rw [hUnion] at H
  have he:∀ n,(∫ w in closedPolydisc d (R n),productBergmanConj z w*f w ∂bergmanMeasure d)=
    (↑((R n)^2):ℂ)^d*f (fun j=>(↑((R n)^2):ℂ)*z j):=
    fun n=>actual_product_bergman_radius f hf _ (hR n).1 (hR n).2 z hz
  simp_rw [he] at H
  have hza:∀ n,(fun j=>(↑((R n)^2):ℂ)*z j)∈polydisc d 1:=fun n j=>by
    change ‖(↑((R n)^2):ℂ)*z j‖<1
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [(hR n).1,(hR n).2,hz j,norm_nonneg (z j)]
  have hLimA:Tendsto (fun n:ℕ=>(↑((R n)^2):ℂ)) atTop (nhds 1):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp (hRt.pow 2)
  have hLimZ:Tendsto (fun n=>fun j=>(↑((R n)^2):ℂ)*z j) atTop (nhds z):=by
    apply tendsto_pi_nhds.mpr
    intro j
    simpa using hLimA.mul_const (z j)
  have hLimF:Tendsto (fun n=>f (fun j=>(↑((R n)^2):ℂ)*z j)) atTop (nhds (f z)):=
    hf.1.continuousAt ((polydisc_isOpen d 1).mem_nhds hz) |>.tendsto.comp hLimZ
  have hLim:Tendsto (fun n=>(↑((R n)^2):ℂ)^d*f (fun j=>(↑((R n)^2):ℂ)*z j)) atTop (nhds (f z)):=by
    simpa using (hLimA.pow d).mul hLimF
  exact tendsto_nhds_unique H hLim
end
end R466

end

/-! ## R466.ActualBergmanNorm -/

@[expose] public section
namespace R466
open MeasureTheory Metric Set Complex Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

def bergmanDiskMeasure (d:ℕ):Measure (Fin d→ℂ):=(bergmanMeasure d).restrict (polydisc d 1)

theorem area_unit_ball : areaMeasure (ball (0:ℂ) 1)=1:=by
  rw [areaMeasure,Measure.smul_apply,Complex.volume_ball,smul_eq_mul]
  simp only [ENNReal.ofReal_one,one_pow,one_mul]
  rw [show (↑NNReal.pi:ℝ≥0∞)=ENNReal.ofReal Real.pi by rw [ENNReal.coe_nnreal_eq];rfl,←ENNReal.ofReal_mul (by positivity)]
  rw [one_div_mul_cancel Real.pi_ne_zero,ENNReal.ofReal_one]

instance bergmanDiskMeasure_probability (d:ℕ):IsProbabilityMeasure (bergmanDiskMeasure d):=by
  constructor
  unfold bergmanDiskMeasure bergmanMeasure
  rw [Measure.restrict_apply_univ,polydisc_eq_pi,Measure.pi_pi]
  simp [area_unit_ball]

def bergmanENorm (d:ℕ) (p:ℝ) (f:(Fin d→ℂ)→ℂ):ℝ≥0∞:=
  paperELpNorm f (ENNReal.ofReal p) (bergmanDiskMeasure d)

theorem bergmanENorm_eq_new_of_measurable {d : ℕ} (p : ℝ)
    (f : (Fin d → ℂ) → ℂ) (hf : Measurable f) :
    bergmanENorm d p f = MeasureTheory.eLpNorm f (ENNReal.ofReal p) (bergmanDiskMeasure d) :=
  paperELpNorm_eq_new hf.aestronglyMeasurable _

theorem bergmanENorm_zero (d:ℕ) (p:ℝ):bergmanENorm d p 0=0:=by simp [bergmanENorm]

theorem bergmanENorm_add_le {d:ℕ} {p:ℝ} (hp:1≤p) (f g:(Fin d→ℂ)→ℂ)
    (hf:Measurable f) (hg:Measurable g):
    bergmanENorm d p (f+g)≤bergmanENorm d p f+bergmanENorm d p g:=
  paperELpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable (by exact_mod_cast ENNReal.ofReal_le_ofReal hp)

theorem bergmanENorm_neg {d:ℕ} (p:ℝ) (f:(Fin d→ℂ)→ℂ):bergmanENorm d p (-f)=bergmanENorm d p f:=
  paperELpNorm_neg f _ _

theorem bergmanENorm_smul {d:ℕ} (p:ℝ) (a:ℂ) (f:(Fin d→ℂ)→ℂ):
    bergmanENorm d p (a•f)=ENNReal.ofReal ‖a‖*bergmanENorm d p f:=by
  unfold bergmanENorm
  rw [ofReal_norm]
  exact paperELpNorm_const_smul a f _ _

theorem disk_local_eval_bound {d:ℕ} {p:ℝ} (hp:1≤p) (f:(Fin d→ℂ)→ℂ)
    (hf:PolydiscAnalytic f) (hm:Measurable f) (z:Fin d→ℂ)
    (t:ℝ) (ht0:0≤t) (ht1:t<1) (ht:∀ j,‖z j‖≤t):
    ENNReal.ofReal ‖f z‖≤ENNReal.ofReal (((((1-t)/2)^2)^d)⁻¹)*bergmanENorm d p f :=by
  let r:ℝ:=(1-t)/2
  have hr:0<r:=by dsimp [r];linarith
  let Q:=univ.pi (fun j:Fin d=>closedBall (z j) r)
  have hQ:Q⊆polydisc d 1:=by
    intro w hw j
    have H:‖w j-z j‖≤r:=by simpa [dist_eq_norm] using (Set.mem_pi.mp hw j (mem_univ j))
    have H':‖w j‖≤‖z j‖+‖w j-z j‖:=norm_le_norm_add_norm_sub' _ _
    linarith [ht j,hr,show t+r<1 by dsimp [r];linarith]
  have hsub:=product_disk_submean f hf hm z (fun _=>r) (fun _=>hr)
    (fun j=>lt_of_le_of_lt (add_le_add_left (ht j) _) (by dsimp [r];linarith)) 1 (by norm_num)
  simp only [Real.rpow_one,area_volume _ _ hr.le,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hsub
  rw [←ENNReal.ofReal_pow (sq_nonneg _)] at hsub
  change ENNReal.ofReal ((r^2)^d)*ENNReal.ofReal ‖f z‖≤
    ∫⁻ w in Q,ENNReal.ofReal ‖f w‖ ∂bergmanMeasure d at hsub
  have hVol:ENNReal.ofReal ((r^2)^d)≠0:=ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have H:ENNReal.ofReal ((r^2)^d)*ENNReal.ofReal ‖f z‖≤bergmanENorm d p f:=by
    calc
      _≤∫⁻ w in Q,ENNReal.ofReal ‖f w‖ ∂bergmanMeasure d:=hsub
      _≤∫⁻ w,ENNReal.ofReal ‖f w‖ ∂bergmanDiskMeasure d:=lintegral_mono' (Measure.restrict_mono hQ le_rfl) le_rfl
      _=paperELpNorm f 1 (bergmanDiskMeasure d):=by simp_rw [ofReal_norm,paperELpNorm_one_eq_lintegral_enorm]
      _≤_:=paperELpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast ENNReal.ofReal_le_ofReal hp) hm.aestronglyMeasurable
  have hh:= (ENNReal.le_div_iff_mul_le (Or.inl hVol) (Or.inl ENNReal.ofReal_ne_top)).mpr (by simpa [mul_comm] using H)
  rw [div_eq_mul_inv,←ENNReal.ofReal_inv_of_pos (by positivity : 0<(r^2)^d),mul_comm] at hh
  simpa only [ofReal_norm,r] using hh

theorem bergmanENorm_zero_eval {d:ℕ} {p:ℝ} (hp:1≤p) (f:(Fin d→ℂ)→ℂ)
    (hf:PolydiscAnalytic f) (hm:Measurable f) (hzero:bergmanENorm d p f=0):
    ∀ z∈polydisc d 1,f z=0:=by
  intro z hz
  obtain ⟨t,ht0,ht1,ht⟩:=polydisc_member_uniform_radius z hz
  have H:=disk_local_eval_bound hp f hf hm z t ht0 ht1 ht
  rw [hzero,mul_zero] at H
  have he:ENNReal.ofReal ‖f z‖=0:=le_antisymm H (by positivity)
  exact norm_eq_zero.mp ((ENNReal.ofReal_eq_zero.mp he).antisymm (norm_nonneg _))
end
end R466

end

/-! ## R466.ActualBergmanBanach -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

/-- Actual finite Bergman-norm separately analytic functions on the open disk.
Outside the open domain we choose zero extension solely for unique representatives. -/
def bergmanSubmodule (d:ℕ) (p:ℝ) [Fact (1≤p)]:Submodule ℂ ((Fin d→ℂ)→ℂ) where
  carrier:={f|PolydiscAnalytic f ∧ bergmanENorm d p f≠∞ ∧ ∀ z∉polydisc d 1,f z=0}
  zero_mem':=⟨PolydiscAnalytic.zero d,by rw [bergmanENorm_zero];exact ENNReal.zero_ne_top,fun z hz=>rfl⟩
  add_mem':=by
    intro f g hf hg
    refine ⟨hf.1.add hg.1,?_,fun z hz=>by change f z+g z=0;rw [hf.2.2 z hz,hg.2.2 z hz,add_zero]⟩
    exact ne_of_lt ((bergmanENorm_add_le Fact.out f g (polydiscAnalytic_measurable_zero f hf.1 hf.2.2) (polydiscAnalytic_measurable_zero g hg.1 hg.2.2)).trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hf.2.1,lt_top_iff_ne_top.mpr hg.2.1⟩))
  smul_mem':=by
    intro a f hf
    refine ⟨hf.1.smul a,?_,fun z hz=>by change a•f z=0;rw [hf.2.2 z hz,smul_zero]⟩
    rw [bergmanENorm_smul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2.1

def BergmanSpace (d:ℕ) (p:ℝ) [Fact (1≤p)]:Type:=↥(bergmanSubmodule d p)

variable {d:ℕ} {p:ℝ} [Fact (1≤p)]
instance bergmanAddCommGroup:AddCommGroup (BergmanSpace d p):=
  inferInstanceAs (AddCommGroup ↥(bergmanSubmodule d p))
instance bergmanModule:Module ℂ (BergmanSpace d p):=
  inferInstanceAs (Module ℂ ↥(bergmanSubmodule d p))

def BergmanSpace.val (f:BergmanSpace d p):(Fin d→ℂ)→ℂ:=
  (show ↥(bergmanSubmodule d p) from f).val
theorem BergmanSpace.property (f:BergmanSpace d p):PolydiscAnalytic f.val ∧ bergmanENorm d p f.val≠∞ ∧
    ∀ z∉polydisc d 1,f.val z=0:=
  (show ↥(bergmanSubmodule d p) from f).property

def bergmanGroupNorm : AddGroupNorm (BergmanSpace d p) where
  toFun f:=(bergmanENorm d p f.val).toReal
  map_zero':=by change (bergmanENorm d p 0).toReal=0;rw [bergmanENorm_zero,ENNReal.toReal_zero]
  add_le':=by
    intro f g
    change (bergmanENorm d p (f.val+g.val)).toReal≤_
    have h:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨f.property.2.1,g.property.2.1⟩)
      (bergmanENorm_add_le Fact.out f.val g.val (polydiscAnalytic_measurable_zero f.val f.property.1 f.property.2.2) (polydiscAnalytic_measurable_zero g.val g.property.1 g.property.2.2))
    rw [ENNReal.toReal_add f.property.2.1 g.property.2.1] at h
    exact h
  neg':=fun f=>by change (bergmanENorm d p (-f.val)).toReal=_;rw [bergmanENorm_neg]
  eq_zero_of_map_eq_zero':=by
    intro f hf
    have H:bergmanENorm d p f.val=0:=(ENNReal.toReal_eq_zero_iff _).mp hf |>.resolve_right f.property.2.1
    change (show ↥(bergmanSubmodule d p) from f)=(0:↥(bergmanSubmodule d p))
    apply Subtype.ext
    funext z
    by_cases hz:z∈polydisc d 1
    · exact bergmanENorm_zero_eval Fact.out _ f.property.1 (polydiscAnalytic_measurable_zero f.val f.property.1 f.property.2.2) H z hz
    · exact f.property.2.2 z hz

instance bergmanNormedGroup:NormedAddCommGroup (BergmanSpace d p):=
  bergmanGroupNorm.toNormedAddCommGroup

theorem bergmanNorm_def (f:BergmanSpace d p):‖f‖=(bergmanENorm d p f.val).toReal:=rfl
theorem bergmanNorm_ennreal (f:BergmanSpace d p):ENNReal.ofReal ‖f‖=bergmanENorm d p f.val:=
  ENNReal.ofReal_toReal f.property.2.1

instance bergmanNormedSpace:NormedSpace ℂ (BergmanSpace d p):=by
  constructor
  intro a f
  change (bergmanENorm d p (a•f.val)).toReal≤‖a‖*(bergmanENorm d p f.val).toReal
  rw [bergmanENorm_smul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg _)]

theorem BergmanSpace.measurable (f:BergmanSpace d p):Measurable f.val:=
  polydiscAnalytic_measurable_zero f.val f.property.1 f.property.2.2

theorem bergman_eval_real_bound (f:BergmanSpace d p) (z:Fin d→ℂ)
    (t:ℝ) (ht0:0≤t) (ht1:t<1) (ht:∀ j,‖z j‖≤t):
    ‖f.val z‖≤((((1-t)/2)^2)^d)⁻¹*‖f‖:=by
  have H:=disk_local_eval_bound (Fact.out : 1≤p) f.val f.property.1 f.measurable z t ht0 ht1 ht
  rw [←bergmanNorm_ennreal f,←ENNReal.ofReal_mul (by positivity)] at H
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp H

/-- Actual evaluation is a continuous linear map for every node of the polydisc. -/
def bergmanEvaluation (z:Fin d→ℂ) (hz:z∈polydisc d 1):BergmanSpace d p→L[ℂ]ℂ:=by
  let L:BergmanSpace d p→ₗ[ℂ]ℂ:=
    { toFun:=fun f=>f.val z
      map_add':=fun f g=>rfl
      map_smul':=fun a f=>rfl }
  let t:=Classical.choose (polydisc_member_uniform_radius z hz)
  have ht0:0≤t:=(Classical.choose_spec (polydisc_member_uniform_radius z hz)).1
  have ht1:t<1:=(Classical.choose_spec (polydisc_member_uniform_radius z hz)).2.1
  have ht:∀ j,‖z j‖≤t:=(Classical.choose_spec (polydisc_member_uniform_radius z hz)).2.2
  exact L.mkContinuous ((((1-t)/2)^2)^d)⁻¹ (fun f=>bergman_eval_real_bound f z t ht0 ht1 ht)

theorem bergmanEvaluation_apply (z:Fin d→ℂ) (hz:z∈polydisc d 1) (f:BergmanSpace d p):
    bergmanEvaluation z hz f=f.val z:=rfl
theorem bergman_cauchy_uniform_on_small (u:ℕ→BergmanSpace d p) (hu:CauchySeq u)
    (r:ℝ) (hr:0≤r) (hr1:r<1) (ε:ℝ) (hε:0<ε):
    ∃ N:ℕ,∀ m≥N,∀ n≥N,∀ z∈closedPolydisc d r,dist ((u m).val z) ((u n).val z)<ε:=by
  let K:ℝ:=((((1-r)/2)^2)^d)⁻¹
  have hK:0<K:=by
    have H:0<(1-r)/2:=by linarith
    dsimp [K]
    positivity
  obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hu (ε/K) (div_pos hε hK)
  refine ⟨N,?_⟩
  intro m hm n hn z hz
  have H:=bergman_eval_real_bound (u m-u n) z r hr hr1 hz
  change ‖(u m).val z-(u n).val z‖≤K*‖u m-u n‖ at H
  rw [←dist_eq_norm,←dist_eq_norm] at H
  have H':K*dist (u m) (u n)<ε:=by
    have E:=hN m hm n hn
    have E':dist (u m) (u n)*K<ε:=(lt_div_iff₀ hK).mp E
    rwa [mul_comm] at E'
  exact H.trans_lt H'

theorem bergman_cauchy_pointwise (u:ℕ→BergmanSpace d p) (hu:CauchySeq u) (z:Fin d→ℂ):
    CauchySeq (fun n=>(u n).val z):=by
  by_cases hz:z∈polydisc d 1
  · obtain ⟨r,hr,hr1,hzr⟩:=polydisc_member_uniform_radius z hz
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩:=bergman_cauchy_uniform_on_small u hu r hr hr1 ε hε
    exact ⟨N,fun m hm n hn=>hN m hm n hn z hzr⟩
  · have H:∀ n,(u n).val z=0:=fun n=>(u n).property.2.2 z hz
    simp [H,cauchySeq_const]

theorem bergman_cauchy_locally_uniform (u:ℕ→BergmanSpace d p) (hu:CauchySeq u)
    (f:(Fin d→ℂ)→ℂ) (hf:∀ z,Tendsto (fun n=>(u n).val z) atTop (nhds (f z))):
    TendstoLocallyUniformlyOn (fun n=>(u n).val) f atTop (polydisc d 1):=by
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε z hz
  obtain ⟨t,ht0,ht1,ht⟩:=polydisc_member_uniform_radius z hz
  let r:ℝ:=(1+t)/2
  have hr:0≤r:=by unfold r;linarith
  have hr1:r<1:=by unfold r;linarith
  have hzr:z∈polydisc d r:=fun j=>lt_of_le_of_lt (ht j) (by unfold r;linarith)
  refine ⟨polydisc d r,mem_nhdsWithin_of_mem_nhds ((polydisc_isOpen d r).mem_nhds hzr),?_⟩
  obtain ⟨N,hN⟩:=bergman_cauchy_uniform_on_small u hu r hr hr1 (ε/2) (by linarith)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro y hy
  have hy':y∈closedPolydisc d r:=fun j=>(hy j).le
  have Hlim: Tendsto (fun m=>dist ((u m).val y) ((u n).val y)) atTop (nhds (dist (f y) ((u n).val y))):=
    (hf y).dist tendsto_const_nhds
  have Hbd:dist (f y) ((u n).val y)≤ε/2:=le_of_tendsto Hlim (by
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (hN m hm n hn y hy').le)
  exact lt_of_le_of_lt Hbd (by linarith)

theorem bergman_locally_uniform_analytic (u:ℕ→BergmanSpace d p) (f:(Fin d→ℂ)→ℂ)
    (hf:TendstoLocallyUniformlyOn (fun n=>(u n).val) f atTop (polydisc d 1)):
    PolydiscAnalytic f:=by
  refine ⟨hf.continuousOn (Eventually.of_forall (fun n=>(u n).property.1.1)).frequently,?_⟩
  intro z hz j
  let g:ℂ→Fin d→ℂ:=fun w=>Function.update z j w
  have hg:MapsTo g (ball 0 1) (polydisc d 1):=by
    intro w hw i
    have hw':‖w‖<1:=by simpa [dist_zero_right] using hw
    by_cases h:i=j
    · subst i
      simpa only [g,Function.update_self] using hw'
    · simpa only [g,Function.update_of_ne h] using hz i
  exact (hf.comp g hg (polydisc_update_continuous z j).continuousOn).differentiableOn
    (Eventually.of_forall (fun n=>(u n).property.1.2 z hz j)) isOpen_ball

theorem bergman_cauchy_limit_norm (u:ℕ→BergmanSpace d p) (hu:CauchySeq u)
    (f:(Fin d→ℂ)→ℂ) (hf:∀ z,Tendsto (fun n=>(u n).val z) atTop (nhds (f z)))
    (ε:ℝ) (hε:0<ε):
    ∃ N:ℕ,∀ n≥N,bergmanENorm d p ((u n).val-f)≤ENNReal.ofReal ε:=by
  obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hu ε hε
  refine ⟨N,?_⟩
  intro n hn
  have Hmeas:∀ m:ℕ,AEStronglyMeasurable
      (fun ξ:Fin d→ℂ=>(u n).val ξ-(u m).val ξ) (bergmanDiskMeasure d):=
    fun m=>((u n).measurable.sub (u m).measurable).aestronglyMeasurable
  have Hlim:∀ᵐ ξ:Fin d→ℂ ∂bergmanDiskMeasure d,Tendsto
      (fun m:ℕ=>(u n).val ξ-(u m).val ξ) atTop (nhds ((u n).val ξ-f ξ)) :=
    ae_of_all _ (fun ξ=>tendsto_const_nhds.sub (hf _))
  have H:=paperELpNorm_lim_le_liminf_eLpNorm (p:=ENNReal.ofReal p) Hmeas _ Hlim
  apply H.trans
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop N] with m hm
  have hb:bergmanENorm d p ((u n).val-(u m).val)≤ENNReal.ofReal ε:=by
    rw [←show (u n-u m).val=(u n).val-(u m).val from rfl,←bergmanNorm_ennreal]
    exact ENNReal.ofReal_le_ofReal (by rw [←dist_eq_norm];exact (hN n hn m hm).le)
  exact hb

/-- Actual completeness of the Bergman area norm (for p≥1), via the true
Cauchy formula, locally uniform holomorphic limits, and Fatou. -/
instance bergmanCompleteSpace:CompleteSpace (BergmanSpace d p):=by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have H:∀ z:Fin d→ℂ,∃ a:ℂ,Tendsto (fun n=>(u n).val z) atTop (nhds a):=
    fun z=>cauchySeq_tendsto_of_complete (bergman_cauchy_pointwise u hu z)
  choose f hf using H
  have hfA:PolydiscAnalytic f:=bergman_locally_uniform_analytic u f (bergman_cauchy_locally_uniform u hu f hf)
  have hfZero:∀ z∉polydisc d 1,f z=0:=by
    intro z hz
    have H0:Tendsto (fun n=>(u n).val z) atTop (nhds (0:ℂ)):=tendsto_nhds_of_eventually_eq
      (Eventually.of_forall (fun n=>(u n).property.2.2 z hz))
    exact tendsto_nhds_unique (hf z) H0
  obtain ⟨N,hN⟩:=bergman_cauchy_limit_norm u hu f hf 1 (by norm_num)
  have hdiff:bergmanENorm d p ((u N).val-f)≠∞:=ne_of_lt ((hN N le_rfl).trans_lt ENNReal.ofReal_lt_top)
  have hdiffA:PolydiscAnalytic ((u N).val-f):=by
    simpa only [sub_eq_add_neg] using (u N).property.1.add hfA.neg
  have hfFin:bergmanENorm d p f≠∞:=by
    have H:=bergmanENorm_add_le (Fact.out : 1≤p) (u N).val (-((u N).val-f)) (u N).measurable ((u N).measurable.sub (polydiscAnalytic_measurable_zero f hfA hfZero)).neg
    rw [show (u N).val+-((u N).val-f)=f by abel,bergmanENorm_neg] at H
    exact ne_of_lt (H.trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (u N).property.2.1,lt_top_iff_ne_top.mpr hdiff⟩))
  let F:BergmanSpace d p:= (show ↥(bergmanSubmodule d p) from ⟨f,hfA,hfFin,hfZero⟩)
  refine ⟨F,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨M,hM⟩:=bergman_cauchy_limit_norm u hu f hf (ε/2) (by linarith)
  filter_upwards [eventually_ge_atTop M] with n hn
  rw [dist_eq_norm,bergmanNorm_def]
  change (bergmanENorm d p ((u n).val-f)).toReal<ε
  have Hb:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (hM n hn)
  rw [ENNReal.toReal_ofReal (by linarith : 0≤ε/2)] at Hb
  linarith
end
end R466

end

/-! ## R466.ActualBergmanSI -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

variable {d:ℕ} {p:ℝ} [Fact (1≤p)] {ι:Type u}

def bergmanWeight (z:Fin d→ℂ):ℝ:=∏ j,(oneWeight (z j))^2
theorem bergmanWeight_pos (z:Fin d→ℂ) (hz:z∈polydisc d 1):0<bergmanWeight z:=
  Finset.prod_pos (fun j _=>pow_pos (oneWeight_pos _ (hz j)) _)
def bergmanTraceCoordinate (z:Fin d→ℂ) (f:BergmanSpace d p):ℂ:=
  (↑(bergmanWeight z^(1/p)):ℂ)*f.val z

/-- Actual simple interpolation. Crucially, this does NOT assert that every
Hardy function has an l^p trace. -/
def BergmanSimplyInterpolating (z:ι→Fin d→ℂ):Prop:=
  ∀ b:TraceLp ι p,∃ f:BergmanSpace d p,∀ i,b i=bergmanTraceCoordinate (z i) f

def bergmanTraceGraph (z:ι→Fin d→ℂ):Submodule ℂ (BergmanSpace d p×TraceLp ι p) where
  carrier:={v|∀ i,v.2 i=bergmanTraceCoordinate (z i) v.1}
  zero_mem':=by intro i;change (0:ℂ)=_*0;rw [mul_zero]
  add_mem':=by
    intro a b ha hb i
    change a.2 i+b.2 i=↑(bergmanWeight (z i)^(1/p))*(a.1.val (z i)+b.1.val (z i))
    rw [ha i,hb i,bergmanTraceCoordinate,bergmanTraceCoordinate,mul_add]
  smul_mem':=by
    intro a v hv i
    change a*v.2 i=↑(bergmanWeight (z i)^(1/p))*(a*v.1.val (z i))
    rw [hv i,bergmanTraceCoordinate]
    ring

theorem bergmanTraceCoordinate_continuous (z:Fin d→ℂ) (hz:z∈polydisc d 1):
    Continuous (bergmanTraceCoordinate (p:=p) z):=continuous_const.mul (bergmanEvaluation z hz).continuous

theorem bergmanTraceGraph_isClosed (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1):
    IsClosed (bergmanTraceGraph (p:=p) z :Set (BergmanSpace d p×TraceLp ι p)):=by
  have H:(bergmanTraceGraph (p:=p) z :Set (BergmanSpace d p×TraceLp ι p))=
      ⋂ i,{v|v.2 i=bergmanTraceCoordinate (z i) v.1}:=by ext v;simp [bergmanTraceGraph]
  rw [H]
  apply isClosed_iInter
  intro i
  apply isClosed_eq
  · exact (continuous_apply i).comp (lp.uniformContinuous_coe.continuous.comp continuous_snd)
  · exact (bergmanTraceCoordinate_continuous (z i) (hz i)).comp continuous_fst

def bergmanTraceGraphProjection (z:ι→Fin d→ℂ):bergmanTraceGraph (p:=p) z→L[ℂ]TraceLp ι p:=
  (ContinuousLinearMap.snd ℂ (BergmanSpace d p) (TraceLp ι p)).comp (bergmanTraceGraph z).subtypeL

theorem bergmanGraphProjection_surjective (z:ι→Fin d→ℂ) (hSI:BergmanSimplyInterpolating (p:=p) z):
    Function.Surjective (bergmanTraceGraphProjection (p:=p) z):=by
  intro b
  obtain ⟨f,hf⟩:=hSI b
  exact ⟨⟨(f,b),hf⟩,rfl⟩

/-- First half of Version 3 Lemma 2.1: actual open-mapping uniform cost
on the graph domain, proved without assuming bounded trace on all H^p. -/
theorem bergman_simple_interpolation_uniform_cost (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hSI:BergmanSimplyInterpolating (p:=p) z):
    ∃ C:ℝ,0<C ∧ ∀ b:TraceLp ι p,∃ f:BergmanSpace d p,
      (∀ i,b i=bergmanTraceCoordinate (z i) f) ∧ ‖f‖≤C*‖b‖:=by
  letI:CompleteSpace ↥(bergmanTraceGraph (p:=p) z):=(bergmanTraceGraph_isClosed z hz).completeSpace_coe
  obtain ⟨C,hC,H⟩:=(bergmanTraceGraphProjection (p:=p) z).exists_preimage_norm_le (bergmanGraphProjection_surjective z hSI)
  refine ⟨C,hC,?_⟩
  intro b
  obtain ⟨v,hv,hNorm⟩:=H b
  have hv':v.val.2=b:=hv
  refine ⟨v.val.1,?_,(norm_fst_le v.val).trans hNorm⟩
  intro i
  rw [←hv']
  exact v.property i
end
end R466

end

/-! ## R466.ActualBergmanSynthesis -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Complex Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
universe u

def areaBergmanKernel {d:ℕ} (z w:Fin d→ℂ):ℂ:=
   (polydisc d 1).indicator (fun w=>(starRingEnd ℂ) (productBergmanConj z w)) w

theorem areaBergmanKernel_measurable {d:ℕ} (z:Fin d→ℂ) (hz:z∈polydisc d 1):
    Measurable (areaBergmanKernel z):=by
  unfold areaBergmanKernel
  apply (ContinuousOn.measurable_piecewise (f:=fun w=>(starRingEnd ℂ) (productBergmanConj z w))
    (g:=fun _=>0) ?_ continuousOn_const (polydisc_isOpen d 1).measurableSet)
  exact Complex.continuous_conj.continuousOn.comp ((productBergmanConj_continuousOn z hz).mono
    (fun w hw j=>(hw j).le)) (fun _ _=>mem_univ _)

theorem areaBergmanKernel_bound {d:ℕ} (z:Fin d→ℂ) (hz:z∈polydisc d 1):
    ∃ C:ℝ,0<C ∧ ∀ w,‖areaBergmanKernel z w‖≤C:=by
  obtain ⟨C,hC,H⟩:=productBergmanConj_bound z hz
  refine ⟨C,hC,?_⟩
  intro w
  by_cases hw:w∈polydisc d 1
  · simpa [areaBergmanKernel,hw] using H w hw
  · simp [areaBergmanKernel,hw,hC.le]

theorem areaBergmanNormalized {d:ℕ} (z w:Fin d→ℂ):
    bergmanNormalizedKernel z w=(↑(bergmanWeight z):ℂ)*areaBergmanKernel z w:=by
  by_cases hw:w∈polydisc d 1
  · rw [areaBergmanKernel,indicator_of_mem hw,productBergmanConj,map_prod]
    unfold bergmanNormalizedKernel bergmanWeight
    have hball:∀ j,w j∈ball (0:ℂ) 1:=fun j=>by simpa [dist_zero_right] using hw j
    simp only [indicator_of_mem (hball _),oneNormalizedKernel,oneBergmanConj,div_eq_mul_inv,mul_pow,
      Complex.ofReal_prod,Complex.ofReal_pow,map_pow,map_inv₀,map_sub,map_one,map_mul,Complex.conj_conj]
    rw [Finset.prod_mul_distrib]
    rfl
  · rw [areaBergmanKernel,indicator_of_notMem hw,mul_zero]
    have H:∃ j,¬‖w j‖<1:=by simpa [polydisc] using hw
    obtain ⟨j,hj⟩:=H
    unfold bergmanNormalizedKernel
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [indicator_of_notMem (by simpa [dist_zero_right] using hj)]

theorem BergmanSpace.memLp {d:ℕ} {p:ℝ} [Fact (1≤p)] (f:BergmanSpace d p):
    MemLp f.val (ENNReal.ofReal p) (bergmanDiskMeasure d):=
  paperELpNorm_finite_memLp
    (ENNReal.ofReal_ne_zero_iff.mpr (lt_of_lt_of_le zero_lt_one (Fact.out : 1≤p)))
    f.measurable.aestronglyMeasurable (lt_top_iff_ne_top.mpr f.property.2.1)

theorem BergmanSpace.integrable {d:ℕ} {p:ℝ} [Fact (1≤p)] (f:BergmanSpace d p):
    Integrable f.val (bergmanDiskMeasure d):=
  f.memLp.integrable (by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal Fact.out)

theorem actual_areaBergman_pair {d:ℕ} {p:ℝ} [Fact (1≤p)] (f:BergmanSpace d p)
    (z:Fin d→ℂ) (hz:z∈polydisc d 1):
    (∫ w,(starRingEnd ℂ) (areaBergmanKernel z w)*f.val w ∂bergmanDiskMeasure d)=f.val z:=by
  rw [←actual_product_bergman f.val f.property.1 f.integrable z hz]
  apply setIntegral_congr_fun (polydisc_isOpen d 1).measurableSet
  intro w hw
  simp [areaBergmanKernel,hw]

def finiteBergmanSynthesis {ι:Type u} [Fintype ι] {d:ℕ} (p:ℝ) (z:ι→Fin d→ℂ)
    (c:ι→ℂ) (w:Fin d→ℂ):ℂ:=
  ∑ i,c i*(↑(bergmanWeight (z i)^(1/p)):ℂ)*areaBergmanKernel (z i) w

def finiteBergmanPair {ι:Type u} [Fintype ι] {d:ℕ} (z:ι→Fin d→ℂ) (a:ι→ℂ) (w:Fin d→ℂ):ℂ:=
  ∑ i,a i*(starRingEnd ℂ) (areaBergmanKernel (z i) w)

theorem finiteBergmanPair_bound {ι:Type u} [Fintype ι] {d:ℕ} (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (a:ι→ℂ):∃ C:ℝ,0≤C ∧ ∀ w,‖finiteBergmanPair z a w‖≤C:=by
  choose B hB HB using (fun i=>areaBergmanKernel_bound (z i) (hz i))
  refine ⟨∑ i,‖a i‖*B i,Finset.sum_nonneg (fun i _=>mul_nonneg (norm_nonneg _) (hB i).le),?_⟩
  intro w
  unfold finiteBergmanPair
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _=>by
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (HB i w) (norm_nonneg _)))

theorem finiteBergmanPair_measurable {ι:Type u} [Fintype ι] {d:ℕ} (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (a:ι→ℂ):Measurable (finiteBergmanPair z a):=
  Finset.measurable_sum _ (fun i _=>measurable_const.mul (Complex.continuous_conj.measurable.comp (areaBergmanKernel_measurable _ (hz i))))

theorem finiteBergmanPair_exact {ι:Type u} [Fintype ι] {d:ℕ} {p:ℝ} [Fact (1≤p)]
    (f:BergmanSpace d p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (a:ι→ℂ):
    (∫ w,finiteBergmanPair z a w*f.val w ∂bergmanDiskMeasure d)=∑ i,a i*f.val (z i):=by
  unfold finiteBergmanPair
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul,actual_areaBergman_pair f _ (hz i)]
  · intro i _
    obtain ⟨C,hC,HB⟩:=areaBergmanKernel_bound (z i) (hz i)
    apply Integrable.const_mul
    apply (f.integrable.norm.const_mul C).mono'
    · exact (Complex.continuous_conj.measurable.comp (areaBergmanKernel_measurable _ (hz i))).mul f.measurable |>.aestronglyMeasurable
    · exact ae_of_all _ (fun w=>by rw [norm_mul,Complex.norm_conj];exact mul_le_mul_of_nonneg_right (HB w) (norm_nonneg _))

theorem actual_finite_bergman_holder {ι:Type u} [Fintype ι] {d:ℕ} {p q:ℝ} [Fact (1≤p)]
    (hpq:p.HolderConjugate q) (f:BergmanSpace d p)
    (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (a:ι→ℂ):
    ‖∑ i,a i*f.val (z i)‖≤‖f‖*
      (∫ w,‖finiteBergmanPair z a w‖^q ∂bergmanMeasure d)^(1/q):=by
  let G:=finiteBergmanPair z a
  obtain ⟨C,hC,HB⟩:=finiteBergmanPair_bound z hz a
  have hG:=finiteBergmanPair_measurable z hz a
  have hGmem:MemLp (fun w=>‖G w‖) (ENNReal.ofReal q) (bergmanDiskMeasure d):=
    MemLp.of_bound hG.norm.aestronglyMeasurable C (ae_of_all _ (fun w=>by simpa using HB w))
  have hFmem := f.memLp.norm
  have hnorm:(∫ w,‖f.val w‖^p ∂bergmanDiskMeasure d)^(1/p)=‖f‖:=by
    rw [←eLpNorm_real_power _ _ f.measurable hpq.pos]
    rfl
  have hGpow: (fun w=>‖G w‖^q)=(polydisc d 1).indicator (fun w=>‖G w‖^q):=by
    funext w
    by_cases hw:w∈polydisc d 1
    · simp [hw]
    · have hzero:G w=0:=by unfold G finiteBergmanPair;simp [areaBergmanKernel,hw]
      simp [hzero,hw,Real.zero_rpow hpq.symm.pos.ne']
  rw [←finiteBergmanPair_exact f z hz a]
  calc
    _≤∫ w,‖G w*f.val w‖ ∂bergmanDiskMeasure d:=norm_integral_le_integral_norm _
    _=∫ w,‖f.val w‖*‖G w‖ ∂bergmanDiskMeasure d:=by simp [norm_mul,mul_comm]
    _≤(∫ w,‖f.val w‖^p ∂bergmanDiskMeasure d)^(1/p)*(∫ w,‖G w‖^q ∂bergmanDiskMeasure d)^(1/q):=
      integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ (fun _=>norm_nonneg _))
        (ae_of_all _ (fun _=>norm_nonneg _)) hFmem hGmem
    _=_:=by
      rw [hnorm]
      unfold bergmanDiskMeasure
      rw [←integral_indicator (polydisc_isOpen d 1).measurableSet,←hGpow]

theorem finiteBergmanPair_conj {ι:Type u} [Fintype ι] {d:ℕ} (p:ℝ) (z:ι→Fin d→ℂ)
    (c:ι→ℂ) (w:Fin d→ℂ):
    finiteBergmanPair z (fun i=>(starRingEnd ℂ) (c i)*(↑(bergmanWeight (z i)^(1/p)):ℂ)) w=
      (starRingEnd ℂ) (finiteBergmanSynthesis p z c w):=by
  rw [finiteBergmanPair,finiteBergmanSynthesis,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_mul,Complex.conj_ofReal]

theorem bergman_uniform_cost_synthesis_lower {ι:Type u} {d:ℕ} {p q:ℝ} [Fact (1≤p)]
    (hpq:p.HolderConjugate q) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (C:ℝ) (hC:0<C)
    (hcost:∀ b:TraceLp ι p,∃ f:BergmanSpace d p,(∀ i,b i=bergmanTraceCoordinate (z i) f) ∧ ‖f‖≤C*‖b‖)
    (J:Finset ι) (c:↥J→ℂ):
    C⁻¹*(∑ i:↥J,‖c i‖^q)^(1/q)≤
      (∫ w,‖finiteBergmanSynthesis p (fun i:↥J=>z i.val) c w‖^q ∂bergmanMeasure d)^(1/q):=by
  obtain ⟨hp,hq,hPQ,hInv⟩:=holder_exponents hpq
  let S:ℝ:=∑ i:↥J,‖c i‖^q
  have hS0:0≤S:=Finset.sum_nonneg (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _)
  by_cases hS:S=0
  · rw [show (∑ i:↥J,‖c i‖^q)=0 from hS,Real.zero_rpow (by positivity),mul_zero]
    exact Real.rpow_nonneg (integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)) _
  · have hSpos:0<S:=lt_of_le_of_ne hS0 (Ne.symm hS)
    let b:=finiteDualLp J hpq c
    obtain ⟨f,hf,hfNorm⟩:=hcost b
    have hfN:‖f‖≤C*S^(1/p):=hfNorm.trans_eq (by congr 1;exact finiteDualLp_norm J hpq c)
    let a:↥J→ℂ:=fun i=>(starRingEnd ℂ) (c i)*(↑(bergmanWeight (z i.val)^(1/p)):ℂ)
    have hpair:∑ i:↥J,a i*f.val (z i.val)=(↑S:ℂ):=by
      unfold a S
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc,←show bergmanTraceCoordinate (z i.val) f=(↑(bergmanWeight (z i.val)^(1/p)):ℂ)*f.val (z i.val) from rfl,
        ←hf i.val,finiteDualLp_apply,dualDatum_pair q hq]
    have Hbound:=actual_finite_bergman_holder hpq f (fun i:↥J=>z i.val) (fun i=>hz i.val) a
    rw [hpair,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hS0] at Hbound
    have Hbound':S≤C*S^(1/p)*(∫ w,‖finiteBergmanPair (fun i:↥J=>z i.val) a w‖^q ∂bergmanMeasure d)^(1/q):=
      Hbound.trans (mul_le_mul_of_nonneg_right hfN
        (Real.rpow_nonneg (integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)) _))
    have he:S^(1/p)*S^(1/q)=S:=by rw [←Real.rpow_add hSpos,hInv,Real.rpow_one]
    have hfac:= (le_of_mul_le_mul_left (show S^(1/p)*S^(1/q)≤S^(1/p)*(C*(∫ w,‖finiteBergmanPair (fun i:↥J=>z i.val) a w‖^q ∂bergmanMeasure d)^(1/q)) by
      rw [he,←mul_assoc,mul_comm (S^(1/p)) C];exact Hbound') (Real.rpow_pos_of_pos hSpos _))
    rw [←div_eq_inv_mul]
    apply (div_le_iff₀ hC).mpr
    rw [mul_comm]
    convert hfac using 2
    congr 1
    apply integral_congr_ae
    filter_upwards with w
    unfold a
    rw [finiteBergmanPair_conj,Complex.norm_conj]

theorem bergman_signed_coeff_norm_power {ι:Type u} {d:ℕ} (q:ℝ) (hq:0<q) (z:ι→Fin d→ℂ)
    (hz:∀ i,z i∈polydisc d 1) (ε:SignFamily ι) (i:ι):
    ‖(↑(signValue ε i):ℂ)*(↑(bergmanWeight (z i)^(1/q)):ℂ)‖^q=bergmanWeight (z i):=by
  have hsign:‖(↑(signValue ε i):ℂ)‖=1:=by rw [Complex.norm_real,Real.norm_eq_abs];unfold signValue;split<;>norm_num
  rw [norm_mul,hsign,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (Real.rpow_nonneg (bergmanWeight_pos _ (hz i)).le _),←Real.rpow_mul (bergmanWeight_pos _ (hz i)).le,
    one_div_mul_cancel hq.ne',Real.rpow_one]

theorem bergman_signed_synthesis_from_dual {ι:Type u} [Fintype ι] {d:ℕ} {p q:ℝ}
    (hpq:p.HolderConjugate q) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (ε:SignFamily ι)
    (w:Fin d→ℂ):
    finiteBergmanSynthesis p z (fun i=>(↑(signValue ε i):ℂ)*(↑(bergmanWeight (z i)^(1/q)):ℂ)) w=
      signedSynthesis (fun i=>bergmanNormalizedKernel (z i) w) ε:=by
  obtain ⟨hp,hq,hPQ,hInv⟩:=holder_exponents hpq
  rw [finiteBergmanSynthesis,signedSynthesis]
  apply Finset.sum_congr rfl
  intro i _
  rw [areaBergmanNormalized]
  have H: (↑(bergmanWeight (z i)^(1/q)):ℂ)*(↑(bergmanWeight (z i)^(1/p)):ℂ)=(↑(bergmanWeight (z i)):ℂ):=by
    rw [←Complex.ofReal_mul,←Real.rpow_add (bergmanWeight_pos _ (hz i)),add_comm,hInv,Real.rpow_one]
  rw [mul_assoc (↑(signValue ε i):ℂ),H,mul_assoc]

theorem bergman_signed_lower_from_dual {ι:Type u} {d:ℕ} {p q:ℝ}
    (hpq:p.HolderConjugate q) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (C:ℝ) (hC:0<C)
    (hDual:∀ (J:Finset ι) (c:↥J→ℂ),
      C⁻¹*(∑ i:↥J,‖c i‖^q)^(1/q)≤
        (∫ w,‖finiteBergmanSynthesis p (fun i:↥J=>z i.val) c w‖^q ∂bergmanMeasure d)^(1/q))
    (J:Finset ι):
    C^(-q)*(∑ i:↥J,bergmanWeight (z i.val))≤signAverage
      (fun ε=>∫ w,‖signedSynthesis (fun i:↥J=>bergmanNormalizedKernel (z i.val) w) ε‖^q ∂bergmanMeasure d):=by
  have hq:0<q:=by linarith [(holder_exponents hpq).2.1]
  have hpoint:∀ ε:SignFamily ↥J,C^(-q)*(∑ i:↥J,bergmanWeight (z i.val))≤
      ∫ w,‖signedSynthesis (fun i:↥J=>bergmanNormalizedKernel (z i.val) w) ε‖^q ∂bergmanMeasure d:=by
    intro ε
    have H:=hDual J (fun i=>(↑(signValue ε i):ℂ)*(↑(bergmanWeight (z i.val)^(1/q)):ℂ))
    simp only [bergman_signed_coeff_norm_power q hq (fun i:↥J=>z i.val) (fun i=>hz i.val) ε,
      bergman_signed_synthesis_from_dual hpq (fun i:↥J=>z i.val) (fun i=>hz i.val) ε] at H
    have hA:0≤∑ i:↥J,bergmanWeight (z i.val):=Finset.sum_nonneg (fun i _=>(bergmanWeight_pos _ (hz i.val)).le)
    have H':=(Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hC.le) (Real.rpow_nonneg hA _)) H hq.le)
    rw [Real.mul_rpow (inv_nonneg.mpr hC.le) (Real.rpow_nonneg hA _),Real.inv_rpow hC.le,←Real.rpow_neg hC.le,
      ←Real.rpow_mul hA,one_div_mul_cancel hq.ne',Real.rpow_one,
      ←Real.rpow_mul (integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)),one_div_mul_cancel hq.ne',Real.rpow_one] at H'
    exact H'
  exact signAverage_ge_const _ _ hpoint
end
end R466

end

/-! ## R466.ActualBergmanPacking -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Complex Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

def bergmanReceiver {d:ℕ} (N:ℕ) (z:Fin d→ℂ):Set (Fin d→ℂ):=
  univ.pi (fun j=>closedBall (z j) ((2:ℝ)^N*(1-‖z j‖)))

/-- Actual lower synthesis and genuine product area packing for every finite
subfamily of a single original simply interpolating sequence. -/
theorem bergmanSI_receiver_packing {ι:Type u} {d:ℕ} (hd:0<d) {p:ℝ} [Fact (1≤p)]
    (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hSI:BergmanSimplyInterpolating (p:=p) z):
    ∃ N:ℕ,∃ P:ℝ,0<P∧∀ J:Finset ι,
      ENNReal.ofReal (∑ i∈J,bergmanWeight (z i))≤ENNReal.ofReal P*
        bergmanMeasure d (⋃ i∈J,bergmanReceiver N (z i)):=by
  let q:=p/(p-1)
  obtain ⟨hpq,hq,hq2⟩:=holder_dual_gt2 p hp
  obtain ⟨C,hC,hcost⟩:=bergman_simple_interpolation_uniform_cost z hz hSI
  have hDual:=bergman_uniform_cost_synthesis_lower hpq z hz C hC hcost
  have hc:0<C^(-q):=Real.rpow_pos_of_pos hC _
  obtain ⟨N,P,hP,hPack⟩:=bergman_uniform_kernel_packing.{u} d hd hq hq2 hc
  refine ⟨N,P,hP,?_⟩
  intro J
  by_cases hJ:J.Nonempty
  · haveI :Nonempty ↥J:=hJ.coe_sort
    have H:=hPack ↥J (fun i=>z i.val) (fun i j=>hz i.val j)
      (bergman_signed_lower_from_dual hpq z hz C hC hDual J)
    change ENNReal.ofReal (∑ i:↥J,bergmanWeight (z i.val))≤ENNReal.ofReal P*
      bergmanMeasure d (⋃ i:↥J,bergmanReceiver N (z i.val)) at H
    have Hsum:(∑ i:↥J,bergmanWeight (z i.val))=(∑ i∈J,bergmanWeight (z i)):=by
      change (∑ i∈J.attach,bergmanWeight (z i.val))=_
      exact Finset.sum_attach J (fun i=>bergmanWeight (z i))
    rw [Hsum] at H
    have He:(⋃ i:↥J,bergmanReceiver N (z i.val))=
        ⋃ i∈J,bergmanReceiver N (z i):=by ext x;simp
    rw [He] at H
    exact H
  · simp [Finset.not_nonempty_iff_eq_empty.mp hJ]

end
end R466

end

/-! ## R466.ActualBergmanEmbedding -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Complex Filter TopologicalSpace
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
universe u

def bergmanPowerIntegral (d:ℕ) (s:ℝ) (f:(Fin d→ℂ)→ℂ):ℝ≥0∞:=
  ∫⁻ x,ENNReal.ofReal (‖f x‖^s) ∂bergmanDiskMeasure d

def analyticZeroExt {d:ℕ} (f:(Fin d→ℂ)→ℂ):=(polydisc d 1).indicator f

theorem analyticZeroExt_analytic {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f):
    PolydiscAnalytic (analyticZeroExt f):=by
  refine ⟨hf.1.congr (fun x hx=>indicator_of_mem hx f),?_⟩
  intro z hz j
  apply (hf.2 z hz j).congr
  intro w hw
  unfold analyticZeroExt
  apply indicator_of_mem
  intro k
  by_cases h:k=j
  · subst k
    simpa [dist_zero_right] using hw
  · simpa [Function.update_of_ne h] using hz k

theorem analyticZeroExt_zero {d:ℕ} (f:(Fin d→ℂ)→ℂ):
    ∀ x∉polydisc d 1,analyticZeroExt f x=0:=fun x hx=>indicator_of_notMem hx f

theorem analyticZeroExt_measurable {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f):
    Measurable (analyticZeroExt f):=polydiscAnalytic_measurable_zero _ (analyticZeroExt_analytic f hf) (analyticZeroExt_zero f)

theorem analyticZeroExt_power {d:ℕ} (f:(Fin d→ℂ)→ℂ) (s:ℝ) (hs:0<s):
    (∫⁻ x,ENNReal.ofReal (‖analyticZeroExt f x‖^s) ∂bergmanMeasure d)=bergmanPowerIntegral d s f:=by
  unfold bergmanPowerIntegral bergmanDiskMeasure
  rw [←lintegral_indicator (polydisc_isOpen d 1).measurableSet]
  apply lintegral_congr
  intro x
  by_cases hx:x∈polydisc d 1
  · simp [analyticZeroExt,hx]
  · simp [analyticZeroExt,hx,Real.zero_rpow hs.ne']

def smallBergmanRadius (z:ℂ):ℝ:=(1-‖z‖)/2
def bigBergmanRadius (N:ℕ) (z:ℂ):ℝ:=(2:ℝ)^N*(1-‖z‖)

theorem smallBergmanRadius_pos (z:ℂ) (hz:‖z‖<1):0<smallBergmanRadius z:=by
  unfold smallBergmanRadius;linarith

theorem bigBergmanRadius_pos (N:ℕ) (z:ℂ) (hz:‖z‖<1):0<bigBergmanRadius N z:=by
  unfold bigBergmanRadius; exact mul_pos (pow_pos (by norm_num) _) (sub_pos.mpr hz)

theorem small_big_Bergman (N:ℕ) (z:ℂ) (hz:‖z‖<1):
    smallBergmanRadius z≤bigBergmanRadius N z:=by
  unfold bigBergmanRadius smallBergmanRadius
  have H:1≤(2:ℝ)^N:=one_le_pow₀ (by norm_num)
  nlinarith

theorem bergman_volume_ratio {d:ℕ} (N:ℕ) (z:Fin d→ℂ) (hz:z∈polydisc d 1):
    (∏ j,areaMeasure (closedBall (z j) (bigBergmanRadius N (z j))))=
       (ENNReal.ofReal ((2*(2:ℝ)^N)^2))^d*
       (∏ j,areaMeasure (closedBall (z j) (smallBergmanRadius (z j)))) :=by
  have he:∀ j,areaMeasure (closedBall (z j) (bigBergmanRadius N (z j)))=
      ENNReal.ofReal ((2*(2:ℝ)^N)^2)*areaMeasure (closedBall (z j) (smallBergmanRadius (z j))) :=by
    intro j
    rw [area_volume _ _ (bigBergmanRadius_pos N _ (hz j)).le,
        area_volume _ _ (smallBergmanRadius_pos _ (hz j)).le,←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    unfold bigBergmanRadius smallBergmanRadius
    ring
  simp_rw [he,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

def areaProductMax (d:ℕ) (F:(Fin d→ℂ)→ℝ≥0∞): (Fin d→ℂ)→ℝ≥0∞ :=
   productBallMax areaMeasure (denseBallCenter (X:=ℂ)) denseBallRadius d F

def bergmanMaxFactor (N d:ℕ):ℝ≥0∞:=((16:ℝ≥0∞)^2)^d*(ENNReal.ofReal ((2*(2:ℝ)^N)^2))^d

/-- True full area pointwise receiver. On a fixed chosen compact submean
rectangle the truncation equals the original s/2 power exactly. -/
theorem bergman_point_receiver {d:ℕ} (N:ℕ) (z:Fin d→ℂ) (hz:z∈polydisc d 1)
    (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f) (hm:Measurable f) (s:ℝ) (hs:0<s)
    (F:(Fin d→ℂ)→ℝ≥0∞) (hF:Measurable F)
    (hEq:∀ x∈univ.pi (fun j=>closedBall (z j) (smallBergmanRadius (z j))),
      F x=ENNReal.ofReal (‖f x‖^(s/2))) :
    ∀ w∈bergmanReceiver N z,ENNReal.ofReal (‖f z‖^s)≤
      (bergmanMaxFactor N d*areaProductMax d F w)^2 :=by
  intro w hw
  let r:=fun j=>smallBergmanRadius (z j)
  let R:=fun j=>bigBergmanRadius N (z j)
  let V:=∏ j,areaMeasure (closedBall (z j) (r j))
  let Q:=univ.pi (fun j=>closedBall (z j) (r j))
  let Q':=univ.pi (fun j=>closedBall (z j) (R j))
  have hr:∀ j,0<r j:=fun j=>smallBergmanRadius_pos _ (hz j)
  have hR:∀ j,0<R j:=fun j=>bigBergmanRadius_pos N _ (hz j)
  have hrz:∀ j,‖z j‖+r j<1:=fun j=>by dsimp [r,smallBergmanRadius];linarith [hz j]
  have hV:V≠0:=Finset.prod_ne_zero_iff.mpr (fun j _=>disk_area_pos _ _ (hr j))
  have hVfin:V≠∞:=ENNReal.prod_ne_top (fun j _=>disk_area_fin _ _ (hr j))
  have hsub:=product_disk_submean f hf hm z r hr hrz (s/2) (by positivity)
  have hQ:MeasurableSet Q:=MeasurableSet.pi (Set.to_countable univ) (fun _ _=>measurableSet_closedBall)
  have heq:(∫⁻ x in Q,ENNReal.ofReal (‖f x‖^(s/2)) ∂bergmanMeasure d)=∫⁻ x in Q,F x ∂bergmanMeasure d:=by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hQ] with x hx
    exact (hEq x hx).symm
  rw [heq] at hsub
  have hQQ':Q⊆Q':=fun x hx=>Set.mem_pi.mpr (fun j hj=>closedBall_subset_closedBall (small_big_Bergman N _ (hz j)) (Set.mem_pi.mp hx j hj))
  have hmax:=arbitrary_rectangle_integral_bound areaMeasure 16 (fun a b hb=>(area_volume_doubling a b hb).le)
    disk_area_pos disk_area_fin d F hF z R hR w (fun j=>Set.mem_pi.mp hw j (mem_univ j))
  have H:V*ENNReal.ofReal (‖f z‖^(s/2))≤V*(bergmanMaxFactor N d*areaProductMax d F w):=by
    calc
      _≤∫⁻ x in Q,F x ∂bergmanMeasure d:=hsub
      _≤∫⁻ x in Q',F x ∂bergmanMeasure d:=lintegral_mono' (Measure.restrict_mono hQQ' le_rfl) le_rfl
      _≤((16:ℝ≥0∞)^2)^d*(∏ j,areaMeasure (closedBall (z j) (R j)))*areaProductMax d F w:=hmax
      _=_:=by
        unfold R areaProductMax bergmanMaxFactor V r
        rw [bergman_volume_ratio N z hz]
        ac_rfl
  have H':ENNReal.ofReal (‖f z‖^(s/2))≤bergmanMaxFactor N d*areaProductMax d F w:=
    (ENNReal.mul_le_mul_iff_right hV hVfin).mp H
  have HH:=pow_le_pow_left₀ (by positivity) H' 2
  rw [←ENNReal.ofReal_pow (Real.rpow_nonneg (norm_nonneg _) _),←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _),
    show s/2*(↑(2:ℕ):ℝ)=s by push_cast;ring] at HH
  exact HH

/-- For each finite family, choose a single finite truncation above every
compact submean rectangle, then use the actual bounded product maximal.
Uniform constant is independent of chosen truncation and finite family. -/
theorem bergman_embedding_from_packing {ι:Type u} {d:ℕ} (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (N:ℕ) (P:ℝ≥0∞) (hPack:∀ J:Finset ι,ENNReal.ofReal (∑ i∈J,bergmanWeight (z i))≤
      P*bergmanMeasure d (⋃ i∈J,bergmanReceiver N (z i)))
    (s:ℝ) (hs:0<s) (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f):
    (∑' i,ENNReal.ofReal (bergmanWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤
      P*(bergmanMaxFactor N d)^2*(128:ℝ≥0∞)^d*bergmanPowerIntegral d s f:=by
  let a:=fun i=>ENNReal.ofReal (bergmanWeight (z i))
  have hPack':∀ J:Finset ι,∑ i∈J,a i≤P*bergmanMeasure d (⋃ i∈J,bergmanReceiver N (z i)):=
    packing_real_to_ennreal _ _ (fun i=>(bergmanWeight_pos _ (hz i)).le) _ P hPack
  let g:=analyticZeroExt f
  have hg:=analyticZeroExt_analytic f hf
  have hgm:=analyticZeroExt_measurable f hf
  let U:=(fun x=>ENNReal.ofReal (‖g x‖^(s/2)))
  have hU:Measurable U:=(hgm.norm.pow_const (s/2)).ennreal_ofReal
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro J
  obtain ⟨t,ht0,ht1,ht⟩:=finite_nodes_radius (fun i:↥J=>z i.val) (fun i j=>hz i.val j)
  let R:ℝ:=(1+t)/2
  have hR:R<1:=by dsimp [R];linarith
  have hR0:0<R:=by dsimp [R];linarith
  let V:=closedPolydisc d R
  have hVsub:V⊆polydisc d 1:=fun x hx j=>(hx j).trans_lt hR
  have hVc:ContinuousOn (fun x=>‖g x‖^(s/2)) V:=
    (hg.1.mono hVsub).norm.rpow_const
      (fun _ _=>Or.inr (by positivity))
  obtain ⟨B,hB⟩:=(closedPolydisc_compact d R).exists_bound_of_continuousOn hVc
  let K:=ENNReal.ofReal (|B|+1)
  let F:=fun x=>min (U x) K
  have hF:Measurable F:=hU.min measurable_const
  have hK:K≠∞:=ENNReal.ofReal_ne_top
  have hFK:∀ x,F x≤K:=fun _=>min_le_right _ _
  have hSmall:∀ i∈J,univ.pi (fun j=>closedBall (z i j) (smallBergmanRadius (z i j)))⊆V:=by
    intro i hi x hx j
    have hdist:‖x j-z i j‖≤smallBergmanRadius (z i j):=by simpa [dist_eq_norm] using (Set.mem_pi.mp hx j (mem_univ j))
    have htri:‖x j‖≤‖z i j‖+‖x j-z i j‖:=norm_le_norm_add_norm_sub' _ _
    have H:=ht ⟨i,hi⟩ j
    unfold smallBergmanRadius at hdist
    dsimp [R]
    linarith
  have hEq:∀ i∈J,∀ x∈univ.pi (fun j=>closedBall (z i j) (smallBergmanRadius (z i j))),F x=U x:=by
    intro i hi x hx
    have H:=hB x (hSmall i hi hx)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at H
    exact min_eq_left (ENNReal.ofReal_le_ofReal (H.trans (by linarith [le_abs_self B])))
  let M:=areaProductMax d F
  have hM:Measurable M:=productBallMax_measurable areaMeasure denseBallCenter denseBallRadius d F hF
  have hMcap:∀ x,M x≤K:=productBallMax_bound areaMeasure denseBallCenter denseBallRadius
    (fun i=>disk_area_pos _ _ (denseBallRadius_pos i))
    (fun i=>disk_area_fin _ _ (denseBallRadius_pos i)) d F K hFK
  let D:=bergmanMaxFactor N d
  have hD:D≠∞:=by
    unfold D bergmanMaxFactor
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.pow_ne_top (by norm_num))) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  let G:=fun x=>(D*M x)^2
  have hG:Measurable G:=(measurable_const.mul hM).pow_const _
  have hGfin:∀ x,G x≠∞:=fun x=>ENNReal.pow_ne_top (ENNReal.mul_ne_top hD (ne_of_lt ((hMcap x).trans_lt (lt_top_iff_ne_top.mpr hK))))
  let b:ι→ℝ:=fun i=>if i∈J then ‖f (z i)‖^s else 0
  have hb:∀ i,0≤b i:=fun i=>by unfold b;split<;>positivity
  have hDom:∀ i x,x∈bergmanReceiver N (z i)→ENNReal.ofReal (b i)≤G x:=by
    intro i x hx
    by_cases hi:i∈J
    · simp only [b,if_pos hi]
      have H:=bergman_point_receiver N (z i) (hz i) g hg hgm s hs F hF (hEq i hi) x hx
      simpa [g,analyticZeroExt,hz i] using H
    · simp [b,hi]
  have hTrans:=packing_layercake_transfer (bergmanMeasure d) a (fun i=>bergmanReceiver N (z i)) P
    hPack' b hb G hG hGfin hDom
  rw [tsum_eq_sum (s:=J) (fun i hi=>by simp [b,hi])] at hTrans
  have hStrong:=productBallMax_strong_bounded areaMeasure 16
    (fun c r hr=>(area_volume_doubling c r hr).le) denseBallCenter denseBallRadius
    (fun i=>(denseBallRadius_pos i).le) (fun i=>disk_area_pos _ _ (denseBallRadius_pos i))
    (fun i=>disk_area_fin _ _ (denseBallRadius_pos i)) (p:=2) (by norm_num) d F hF K hK hFK
  have hStrong':(∫⁻ x,(M x)^2 ∂bergmanMeasure d)≤(128:ℝ≥0∞)^d*(∫⁻ x,(F x)^2 ∂bergmanMeasure d):=by
    simp only [ENNReal.rpow_natCast] at hStrong
    norm_num at hStrong
    exact hStrong
  have hForce:(∫⁻ x,(F x)^2 ∂bergmanMeasure d)≤bergmanPowerIntegral d s f:=by
    calc
      _≤∫⁻ x,(U x)^2 ∂bergmanMeasure d:=lintegral_mono (fun x=>pow_le_pow_left₀ (by positivity) (min_le_left _ _) _)
      _=∫⁻ x,ENNReal.ofReal (‖g x‖^s) ∂bergmanMeasure d:=by
        apply lintegral_congr
        intro x
        unfold U
        rw [←ENNReal.ofReal_pow (Real.rpow_nonneg (norm_nonneg _) _),←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _),
          show s/2*(↑(2:ℕ):ℝ)=s by push_cast;ring]
      _=_:=analyticZeroExt_power f s hs
  have hEqSum:(∑ i∈J,a i*ENNReal.ofReal (‖f (z i)‖^s))=∑ i∈J,a i*ENNReal.ofReal (b i):=by
    apply Finset.sum_congr rfl
    intro i hi
    simp [b,hi]
  rw [hEqSum]
  calc
    _≤P*(∫⁻ x,G x ∂bergmanMeasure d):=hTrans
    _=P*(D^2*(∫⁻ x,(M x)^2 ∂bergmanMeasure d)):=by
      unfold G
      simp_rw [mul_pow]
      rw [lintegral_const_mul _ (hM.pow_const _)]
    _≤P*(D^2*((128:ℝ≥0∞)^d*(∫⁻ x,(F x)^2 ∂bergmanMeasure d))):=
      mul_le_mul_right (mul_le_mul_right hStrong' _) _
    _≤_:=by
      rw [←mul_assoc,←mul_assoc]
      exact mul_le_mul_right hForce _

end
end R466

end

/-! ## R466.ActualBergmanFinal -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000
universe u

theorem bergmanPowerIntegral_eq_norm_power {d:ℕ} (f:(Fin d→ℂ)→ℂ) {p:ℝ} (hp:0<p):
    bergmanPowerIntegral d p f=(bergmanENorm d p f)^p:=by
  unfold bergmanPowerIntegral bergmanENorm
  rw [paperELpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le,←ENNReal.rpow_mul,one_div_mul_cancel hp.ne',ENNReal.rpow_one]
  apply lintegral_congr
  intro x
  rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

theorem bergmanTraceCoordinate_power {d:ℕ} {p:ℝ} [Fact (1≤p)] (z:Fin d→ℂ) (hz:z∈polydisc d 1)
    (f:BergmanSpace d p):
    ‖bergmanTraceCoordinate z f‖^p=bergmanWeight z*‖f.val z‖^p:=by
  have hp:0<p:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (Fact.out : 1≤p)
  have ha:0<bergmanWeight z:=bergmanWeight_pos _ hz
  unfold bergmanTraceCoordinate
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg ha.le _),
    Real.mul_rpow (Real.rpow_nonneg ha.le _) (norm_nonneg _),←Real.rpow_mul ha.le,one_div_mul_cancel hp.ne',Real.rpow_one]

/-- Actual bounded trace into l^p, including construction of the trace as
an l^p member rather than assuming this in the domain. -/
theorem bergman_embedding_bounded_trace {ι:Type u} {d:ℕ} {p:ℝ} [Fact (1≤p)]
    (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (C:ℝ≥0∞) (hC:C≠∞)
    (hEmbed:∀ f:BergmanSpace d p,
      (∑' i,ENNReal.ofReal (bergmanWeight (z i))*ENNReal.ofReal (‖f.val (z i)‖^p))≤C*bergmanPowerIntegral d p f.val):
    ∀ f:BergmanSpace d p,∃ b:TraceLp ι p,(∀ i,b i=bergmanTraceCoordinate (z i) f)∧‖b‖≤C.toReal^(1/p)*‖f‖:=by
  intro f
  have hp:0<p:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (Fact.out : 1≤p)
  let E:ℝ≥0∞:=C*(bergmanENorm d p f.val)^p
  have hE:E≠∞:=ENNReal.mul_ne_top hC (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg hp.le f.property.2.1))
  have H:∀ J:Finset ι,∑ i∈J,‖bergmanTraceCoordinate (z i) f‖^p≤E.toReal:=by
    intro J
    have H':ENNReal.ofReal (∑ i∈J,‖bergmanTraceCoordinate (z i) f‖^p)≤E:=by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>Real.rpow_nonneg (norm_nonneg _) _)]
      calc
        _=∑ i∈J,ENNReal.ofReal (bergmanWeight (z i))*ENNReal.ofReal (‖f.val (z i)‖^p):=by
          apply Finset.sum_congr rfl
          intro i _
          rw [bergmanTraceCoordinate_power (z i) (hz i),ENNReal.ofReal_mul (bergmanWeight_pos _ (hz i)).le]
        _≤_:=ENNReal.sum_le_tsum _
        _≤_:=hEmbed f
        _≤_:=mul_le_mul_right ((bergmanPowerIntegral_eq_norm_power f.val hp).le) _
    have Hreal:=ENNReal.toReal_mono hE H'
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _=>Real.rpow_nonneg (norm_nonneg _) _))] at Hreal
  have hmem:Memℓp (fun i=>bergmanTraceCoordinate (z i) f) (ENNReal.ofReal p):=
    memℓp_gen' (fun J=>by rw [ENNReal.toReal_ofReal hp.le];exact H J)
  let b:TraceLp ι p:=⟨fun i=>bergmanTraceCoordinate (z i) f,hmem⟩
  refine ⟨b,fun i=>rfl,?_⟩
  have hp':0<(ENNReal.ofReal p).toReal:=by rw [ENNReal.toReal_ofReal hp.le];exact hp
  rw [lp.norm_eq_tsum_rpow hp',ENNReal.toReal_ofReal hp.le]
  calc
    _≤E.toReal^(1/p):=Real.rpow_le_rpow (tsum_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _))
      ((by
        have Hsum:=hmem.summable hp'
        rw [ENNReal.toReal_ofReal hp.le] at Hsum
        exact Hsum.tsum_le_of_sum_le H)) (by positivity)
    _=_:=by
      unfold E
      rw [ENNReal.toReal_mul,←ENNReal.toReal_rpow,←bergmanNorm_def,
        Real.mul_rpow ENNReal.toReal_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ←Real.rpow_mul (norm_nonneg _),mul_one_div_cancel hp.ne',Real.rpow_one]

def BergmanUniversallyInterpolating {ι:Type u} {d:ℕ} {p:ℝ} [Fact (1≤p)]
    (z:ι→Fin d→ℂ):Prop:=
  BergmanSimplyInterpolating (p:=p) z ∧
  ∃ C:ℝ,0≤C∧∀ f:BergmanSpace d p,∃ b:TraceLp ι p,(∀ i,b i=bergmanTraceCoordinate (z i) f)∧‖b‖≤C*‖f‖


/-- Proposition 6.1 of paper R466, literal actual product Bergman area spaces:
all d≥1, all finite real p>2, actual simple interpolation not assumed bounded
on all A^p before proof; positive all-s embeddings and universally interpolating
trace at original exponent. -/
theorem paper_R466_bergman_prop {ι:Type u} {d:ℕ} (hd:0<d) {p:ℝ} [Fact (1≤p)]
    (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hSI:BergmanSimplyInterpolating (p:=p) z):
    (∃ C:ℝ≥0∞,C≠∞∧∀ s:ℝ,0<s→∀ f:(Fin d→ℂ)→ℂ,PolydiscAnalytic f→
      (∑' i,ENNReal.ofReal (bergmanWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤
        C*bergmanPowerIntegral d s f) ∧ BergmanUniversallyInterpolating (p:=p) z:=by
  obtain ⟨N,P,hP,hPack⟩:=bergmanSI_receiver_packing hd hp z hz hSI
  let C:ℝ≥0∞:=ENNReal.ofReal P*(bergmanMaxFactor N d)^2*(128:ℝ≥0∞)^d
  have hF:bergmanMaxFactor N d≠∞:=by
    unfold bergmanMaxFactor
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.pow_ne_top (by norm_num))) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hC:C≠∞:=ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hF))
      (ENNReal.pow_ne_top (by norm_num))
  have H:∀ s:ℝ,0<s→∀ f:(Fin d→ℂ)→ℂ,PolydiscAnalytic f→
      (∑' i,ENNReal.ofReal (bergmanWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤
        C*bergmanPowerIntegral d s f:=fun s hs f hf=>bergman_embedding_from_packing z hz N (ENNReal.ofReal P) hPack s hs f hf
  refine ⟨⟨C,hC,H⟩,hSI,C.toReal^(1/p),Real.rpow_nonneg ENNReal.toReal_nonneg _,?_⟩
  exact bergman_embedding_bounded_trace z hz C hC (fun f=>H p (by linarith) f.val f.property.1)
end
end R466

end

/-! ## R466.ActualClassicalBridge -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

/-- Every ordinarily (complex Fréchet) holomorphic function on the genuine
polydisc belongs to the separately holomorphic analytic class used in the proof. -/
theorem classical_holomorphic_is_polydiscAnalytic {d:ℕ} (f:(Fin d→ℂ)→ℂ)
    (hf:DifferentiableOn ℂ f (polydisc d 1)):PolydiscAnalytic f:=by
  refine ⟨hf.continuousOn,?_⟩
  intro z hz j
  have H:Differentiable ℂ (fun a:ℂ=>Function.update z j a):=by
    rw [differentiable_pi]
    intro k
    by_cases h:k=j
    · subst k
      simp only [Function.update_self]
      fun_prop
    · simpa only [Function.update_of_ne h] using (differentiable_const (𝕜:=ℂ) (c:=z k))
  exact hf.comp H.differentiableOn (fun a ha k=>by
    by_cases he:k=j
    · subst k
      simpa [Function.update_self,mem_ball,dist_zero_right] using ha
    · simpa [Function.update_of_ne he] using hz k)

theorem hardy_norm_finite_of_power_integral {d:ℕ} {p:ℝ} (hp:0<p)
    (f:(Fin d→ℂ)→ℂ) (h:hardyPowerIntegral d p f≠∞):hardyENorm d p f≠∞:=by
  have H:hardyENorm d p f≤(hardyPowerIntegral d p f)^(1/p):=by
    apply iSup_le
    intro R
    have hR:(paperELpNorm (fun ξ=>f (radialPoint R.val ξ)) (ENNReal.ofReal p) (torusMeasure d))^p≤hardyPowerIntegral d p f:=by
      rw [←radial_norm_power_eq f p hp R]
      exact le_iSup (fun R:HardyRadius=>∫⁻ ξ,ENNReal.ofReal (‖f (radialPoint R.val ξ)‖^p) ∂torusMeasure d) R
    have H:=ENNReal.rpow_le_rpow hR (by positivity : 0≤1/p)
    rwa [←ENNReal.rpow_mul,mul_one_div_cancel hp.ne',ENNReal.rpow_one] at H
  exact ne_top_of_le_ne_top (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by positivity) h)) H

/-- Every actual Hardy analytic function with finite power-integral has its
zero-extended representative in the Banach realization. -/
theorem hardy_class_has_hardySpace_representative {d:ℕ} {p:ℝ} [Fact (1≤p)]
    (g:(Fin d→ℂ)→ℂ) (hg:HardyClass p g):
    ∃ f:HardySpace d p,∀ z∈polydisc d 1,f.val z=g z:=by
  let F:(Fin d→ℂ)→ℂ:=fun z=>if z∈polydisc d 1 then g z else 0
  have he:∀ z∈polydisc d 1,F z=g z:=fun z hz=>if_pos hz
  have hF:PolydiscAnalytic F:=by
    refine ⟨hg.1.1.congr he,?_⟩
    intro z hz j
    apply (hg.1.2 z hz j).congr
    intro w hw
    apply he
    intro k
    by_cases h:k=j
    · subst k
      simpa [Function.update_self,mem_ball,dist_zero_right] using hw
    · simpa [Function.update_of_ne h] using hz k
  have hNorm:hardyENorm d p F=hardyENorm d p g:=by
    unfold hardyENorm
    congr 1
    funext R
    exact paperELpNorm_congr_ae (ae_of_all _ (fun ξ=>he _ (radialPoint_mem _ R.2.1.le R.2.2 ξ)))
  let f:HardySpace d p:=⟨F,⟨hF,by rw [hNorm];exact hardy_norm_finite_of_power_integral (by linarith [(Fact.out : 1≤p)]) g hg.2,
    fun z hz=>if_neg hz⟩⟩
  exact ⟨f,he⟩

theorem actual_SI_iff_raw_SI {ι:Type u} {d:ℕ} {p:ℝ} [Fact (1≤p)]
    (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1):
    SimplyInterpolating (p:=p) z↔RawSimplyInterpolating p z:=by
  refine ⟨actual_SI_implies_raw_SI z,?_⟩
  intro h b
  obtain ⟨g,hg,hinterp⟩:=h b.val b.property
  obtain ⟨f,hf⟩:=hardy_class_has_hardySpace_representative g hg
  exact ⟨f,fun i=>by rw [traceCoordinate,hf _ (hz i)];exact hinterp i⟩

/-- Source-level theorem from the usual complex Fréchet differentiability
convention for every actual H^p interpolant, instead of a separate-slice
representation. The output applies even to the larger separately analytic
class; the original jointly holomorphic onto property is already the premise. -/
theorem R466_V5_theorem_1_1_classical_analytic {ι:Type u} [Countable ι] {d:ℕ} (hd:0<d)
    {p:ℝ} [Fact (1≤p)] (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hinj:Function.Injective z)
    (hSI:∀ b:ι→ℂ,Memℓp b (ENNReal.ofReal p)→∃ f:(Fin d→ℂ)→ℂ,
      DifferentiableOn ℂ f (polydisc d 1)∧hardyPowerIntegral d p f≠∞∧
        ∀ i,b i=(↑(hardyWeight (z i)^(1/p)):ℂ)*f (z i)):
    HardyCarlesonConclusionsV5 z∧UniversallyInterpolating (p:=p) z:=by
  apply R466_V5_theorem_1_1 hd hp z hz hinj
  apply (actual_SI_iff_raw_SI z hz).mpr
  intro b hb
  obtain ⟨f,hf,hN,hD⟩:=hSI b hb
  exact ⟨f,⟨classical_holomorphic_is_polydiscAnalytic f hf,hN⟩,hD⟩

/-- Canonical manuscript-labelled Proposition 6.1, the exact actual
normalized-area Bergman theorem for every finite/countable sequence. -/
theorem R466_V5_proposition_6_1 {ι:Type u} [Countable ι] {d:ℕ} (hd:0<d)
    {p:ℝ} [Fact (1≤p)] (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hinj:Function.Injective z)
    (hSI:BergmanSimplyInterpolating (p:=p) z):
    (∃ C:ℝ≥0∞,C≠∞∧∀ s:ℝ,0<s→∀ f:(Fin d→ℂ)→ℂ,PolydiscAnalytic f→
      (∑' i,ENNReal.ofReal (bergmanWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤
        C*bergmanPowerIntegral d s f)∧BergmanUniversallyInterpolating (p:=p) z:=
  paper_R466_bergman_prop hd hp z hz hSI
/-- Actual finite-area classical analytic functions have the same zero-
extended Banach representative, with no norm or interpolation assumption
beyond the finite source integral. -/
theorem bergman_class_has_banach_representative {d:ℕ} {p:ℝ} [Fact (1≤p)]
    (g:(Fin d→ℂ)→ℂ) (hg:PolydiscAnalytic g) (hN:bergmanPowerIntegral d p g≠∞):
    ∃ f:BergmanSpace d p,∀ z∈polydisc d 1,f.val z=g z:=by
  let F:(Fin d→ℂ)→ℂ:=fun z=>if z∈polydisc d 1 then g z else 0
  have he:∀ z∈polydisc d 1,F z=g z:=fun z hz=>if_pos hz
  have hF:PolydiscAnalytic F:=by
    refine ⟨hg.1.congr he,?_⟩
    intro z hz j
    apply (hg.2 z hz j).congr
    intro w hw
    apply he
    intro k
    by_cases h:k=j
    · subst k
      simpa [Function.update_self,mem_ball,dist_zero_right] using hw
    · simpa [Function.update_of_ne h] using hz k
  have hNorm:bergmanENorm d p F=bergmanENorm d p g:=by
    unfold bergmanENorm bergmanDiskMeasure
    apply paperELpNorm_congr_ae
    exact ae_restrict_of_forall_mem (polydisc_isOpen d 1).measurableSet he
  have hp:0<p:=by linarith [(Fact.out : 1≤p)]
  have hgN:bergmanENorm d p g≠∞:=by
    intro hgTop
    rw [bergmanPowerIntegral_eq_norm_power g hp,hgTop,ENNReal.top_rpow_of_pos hp] at hN
    exact hN rfl
  let f:BergmanSpace d p:=⟨F,⟨hF,by rw [hNorm];exact hgN,fun z hz=>if_neg hz⟩⟩
  exact ⟨f,he⟩

/-- Original Prop. 6.1 from ordinary joint complex holomorphicity and the
actual area integrals, with the stronger all-separately-holomorphic output. -/
theorem R466_V5_proposition_6_1_classical_analytic {ι:Type u} [Countable ι] {d:ℕ} (hd:0<d)
    {p:ℝ} [Fact (1≤p)] (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hinj:Function.Injective z)
    (hSI:∀ b:ι→ℂ,Memℓp b (ENNReal.ofReal p)→∃ f:(Fin d→ℂ)→ℂ,
      DifferentiableOn ℂ f (polydisc d 1)∧bergmanPowerIntegral d p f≠∞∧
        ∀ i,b i=(↑(bergmanWeight (z i)^(1/p)):ℂ)*f (z i)):
    (∃ C:ℝ≥0∞,C≠∞∧∀ s:ℝ,0<s→∀ f:(Fin d→ℂ)→ℂ,PolydiscAnalytic f→
      (∑' i,ENNReal.ofReal (bergmanWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤
        C*bergmanPowerIntegral d s f)∧BergmanUniversallyInterpolating (p:=p) z:=by
  apply R466_V5_proposition_6_1 hd hp z hz hinj
  intro b
  obtain ⟨g,hg,hN,hD⟩:=hSI b.val b.property
  obtain ⟨f,hf⟩:=bergman_class_has_banach_representative g (classical_holomorphic_is_polydiscAnalytic g hg) hN
  exact ⟨f,fun i=>by rw [bergmanTraceCoordinate,hf _ (hz i)];exact hD i⟩
end
end R466

end
