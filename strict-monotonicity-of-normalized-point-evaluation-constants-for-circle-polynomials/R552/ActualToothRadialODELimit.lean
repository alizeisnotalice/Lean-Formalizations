module
public import R552.ActualToothSingularCoefficient
public import Mathlib.Analysis.Calculus.FDeriv.Extend
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def toothRootRatioLimit (n : ℕ) (p : StrictExponent) (s : ℂ) : ℂ := -(toothBoundaryDerivative n p s:ℂ)/s

theorem actual_toothRootRatio_radial {n : ℕ} (p : StrictExponent) {s : ℂ}
    (hs : s=1 ∨ s∈(extremalPolynomial n p).roots) :
    Tendsto (fun r : ℝ => toothRootRatio n p s ((r:ℂ)*s)) (𝓝[<] 1) (𝓝 (toothRootRatioLimit n p s)) := by
  unfold toothRootRatioLimit
  have h := (actual_tooth_root_radial_limit p hs).div_const s
  apply h.congr'
  filter_upwards with r
  unfold toothRootRatio
  rw [show (r:ℂ)*s-s=((r:ℂ)-1)*s by ring,div_div]

theorem actual_tooth_root_radialCoeff {n : ℕ} (p : StrictExponent) {s : ℂ}
    (hs : s=1 ∨ s∈(extremalPolynomial n p).roots) :
    Tendsto (fun r : ℝ => toothRegularCoeff n p s ((r:ℂ)*s)) (𝓝[<] 1) (𝓝 (toothRootOrder p s:ℂ)) := by
  have hu : ‖s‖=1 := hs.elim (fun h => by simp [h]) (fun h => (actual_extremal_root_property p h).1)
  rw [←toothRegularCoeff_at_root (n:=n) p hu]
  apply (actual_toothRegularCoeff_continuousAt p hs).tendsto.comp
  have h : ContinuousAt (fun r : ℝ => (r:ℂ)*s) 1 := (Complex.continuous_ofReal.mul continuous_const).continuousAt
  simpa using h.tendsto.mono_left nhdsWithin_le_nhds

theorem actual_toothRootRatioLimit_equation {n : ℕ} (hn : 0<n) (p : StrictExponent) {s : ℂ}
    (hs : s=1 ∨ s∈(extremalPolynomial n p).roots) :
    ((toothRootOrder p s:ℂ)-1)*toothRootRatioLimit n p s+1/s=0 := by
  let H := diskToothHerglotz n p
  let F (r : ℝ) := H ((r:ℂ)*s)
  let K := toothRootRatioLimit n p s
  let q : ℂ := (toothRootOrder p s:ℝ)
  have hu : ‖s‖=1 := hs.elim (fun h => by simp [h]) (fun h => (actual_extremal_root_property p h).1)
  have hs0 : s≠0 := by intro h; rw [h,norm_zero] at hu; norm_num at hu
  have hz : F 1=0 := by
    unfold F H
    rw [Complex.ofReal_one,one_mul]
    exact hs.elim (fun h => by rw [h]; exact actual_tooth_seam_zero n p) (actual_tooth_root_zero p)
  have hnorm {r : ℝ} (hr : r∈Ioo 0 1) : ‖(r:ℂ)*s‖<1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,hu,mul_one,abs_of_pos hr.1]
    exact hr.2
  have hd (r : ℝ) (hr : r∈Ioo 0 1) : HasDerivAt F (s*deriv H ((r:ℂ)*s)) r := by
    have hlin : HasDerivAt (fun r : ℝ => (r:ℂ)*s) s r := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).mul_const s
    have hH : HasDerivAt H (deriv H ((r:ℂ)*s)) ((r:ℂ)*s) :=
      (diskToothHerglotz_hasDerivAt p (hnorm hr)).differentiableAt.hasDerivAt
    have hh := (hH.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r hlin
    simpa only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,Function.comp_def,F] using hh
  have he (r : ℝ) (hr : r∈Ioo 0 1) :
      deriv F r=s*(toothRegularCoeff n p s ((r:ℂ)*s)*toothRootRatio n p s ((r:ℂ)*s)+1/((r:ℂ)*s)) := by
    rw [(hd r hr).deriv,toothRegularCoeff_eq p hs (hnorm hr)]
    unfold toothRootRatio
    have hw0 : (r:ℂ)*s≠0 := mul_ne_zero (by exact_mod_cast hr.1.ne') hs0
    have hws : (r:ℂ)*s-s≠0 := sub_ne_zero.mpr (fun h => by have H := congrArg norm h; rw [hu] at H; linarith [hnorm hr])
    let w : ℂ := (r:ℂ)*s
    have ho : w*deriv H w=toothAngularCoeff n p w*H w+1 := actual_diskToothHerglotz_ODE hn p (hnorm hr)
    change s*deriv H w=s*((w-s)*toothAngularCoeff n p w/w*(H w/(w-s))+1/w)
    have hdv : deriv H w=(toothAngularCoeff n p w*H w+1)/w := (eq_div_iff hw0).mpr (by rw [mul_comm]; exact ho)
    rw [hdv]
    have hW0 : w≠0 := hw0
    have hWs : w-s≠0 := hws
    field_simp [hWs,hW0]
  have hr : Ioo (0:ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT (by norm_num)
  have hratio := actual_toothRootRatio_radial p hs
  have hcoef := actual_tooth_root_radialCoeff p hs
  have hinv : Tendsto (fun r : ℝ => 1/((r:ℂ)*s)) (𝓝[<] 1) (𝓝 (1/s)) := by
    have H : ContinuousAt (fun r : ℝ => 1/((r:ℂ)*s)) 1 := continuousAt_const.div
      (Complex.continuous_ofReal.mul continuous_const).continuousAt (by simp [hs0])
    simpa using H.tendsto.mono_left nhdsWithin_le_nhds
  have hdlim : Tendsto (deriv F) (𝓝[<] 1) (𝓝 (s*(q*K+1/s))) := by
    apply (((hcoef.mul hratio).add hinv).const_mul s).congr'
    filter_upwards [hr] with r hr
    exact (he r hr).symm
  have hFcont : ContinuousWithinAt F (Ioo 0 1) 1 := by
    have hlim := actual_tooth_root_radial_limit p hs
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
  have hsl' : Tendsto (fun r : ℝ => H ((r:ℂ)*s)/((r:ℂ)-1)) (𝓝[<] 1) (𝓝 (s*(q*K+1/s))) := by
    apply hsl.congr'
    filter_upwards with r
    unfold slope
    rw [hz,vsub_eq_sub,sub_zero,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one]
    exact mul_comm _ _
  have hEq := tendsto_nhds_unique (actual_tooth_root_radial_limit p hs) hsl'
  change -(toothBoundaryDerivative n p s:ℂ)=s*(q*K+1/s) at hEq
  have hK : s*K=-(toothBoundaryDerivative n p s:ℂ) := by unfold K toothRootRatioLimit; field_simp
  rw [←hK] at hEq
  change (q-1)*K+1/s=0
  apply mul_left_cancel₀ hs0
  linear_combination -hEq

end R552
