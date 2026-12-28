module
public import R552.ActualCircleGeometry
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal Topology
def diskKernel (w ζ:ℂ):ℂ:=(1-w*conj ζ)⁻¹
def diskH (t ζ:ℂ):ℂ:=conj t*ζ/(1-conj t*ζ)
def weightedCauchy (m:CirclePoint→ℝ)(w:ℂ):ℂ:=
  ∫ x,(m x:ℂ)*diskKernel w (AddCircle.toCircle x:ℂ) ∂circleProbability
lemma diskKernel_den_ne {w ζ:ℂ}(hw:‖w‖<1)(hζ:‖ζ‖=1):1-w*conj ζ≠0:=by
  intro he
  have h:=congrArg norm (sub_eq_zero.mp he)
  rw [norm_one,norm_mul,Complex.norm_conj,hζ,mul_one] at h
  linarith
lemma diskH_den_ne {t ζ:ℂ}(ht:‖t‖<1)(hζ:‖ζ‖=1):1-conj t*ζ≠0:=by
  have H:=diskKernel_den_ne (w:=conj t) (ζ:=conj ζ) (by simpa using ht) (by simpa using hζ)
  simpa using H
lemma diskH_den_ne_inside {t w:ℂ}(ht:‖t‖<1)(hw:‖w‖<1):1-conj t*w≠0:=by
  intro he
  have h:=congrArg norm (sub_eq_zero.mp he)
  rw [norm_one,norm_mul,Complex.norm_conj] at h
  have H:=mul_le_mul_of_nonneg_right ht.le (norm_nonneg w)
  nlinarith
lemma diskH_kernel_conj {t ζ:ℂ}(ht:‖t‖<1)(hζ:‖ζ‖=1):
    diskH t ζ=conj (diskKernel t ζ)-1:=by
  unfold diskH diskKernel
  simp only [map_inv₀,map_sub,map_one,map_mul,starRingEnd_apply,star_star]
  field_simp [diskH_den_ne ht hζ]
  ring
lemma disk_kernel_h_product {t w ζ:ℂ}(ht:‖t‖<1)(hw:‖w‖<1)(hζ:‖ζ‖=1):
    diskH t ζ*diskKernel w ζ=diskH t w*diskKernel w ζ+(1+diskH t w)*diskH t ζ:=by
  have hunit : ζ*conj ζ=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hζ]
    norm_num
  unfold diskH diskKernel
  field_simp [diskH_den_ne ht hζ,diskH_den_ne_inside ht hw,diskKernel_den_ne hw hζ]
  linear_combination (conj t)*w * hunit
lemma disk_kernel_conj_h_product {t w ζ:ℂ}(ht:‖t‖<1)(hw:‖w‖<1)(hζ:‖ζ‖=1)(hwt:w≠t):
    conj (diskH t ζ)*diskKernel w ζ=t/(w-t)*(diskKernel w ζ-diskKernel t ζ):=by
  unfold diskH diskKernel
  simp only [map_div₀,map_mul,map_sub,map_one,starRingEnd_apply,star_star]
  have ht' : 1-t*star ζ≠0 := diskKernel_den_ne ht hζ
  have hw' : 1-w*star ζ≠0 := diskKernel_den_ne hw hζ
  have ht'' : 1-star ζ*t≠0 := by simpa [mul_comm] using ht'
  have hw'' : 1-star ζ*w≠0 := by simpa [mul_comm] using hw'
  field_simp [ht',hw',ht'',hw'',sub_ne_zero.mpr hwt] <;> ring
lemma diskKernel_continuous_circle {w:ℂ}(hw:‖w‖<1):Continuous (fun x:CirclePoint=>diskKernel w (AddCircle.toCircle x:ℂ)):=by
  unfold diskKernel
  have hz : Continuous (fun x:CirclePoint=>(AddCircle.toCircle x:ℂ)):=continuous_induced_dom.comp AddCircle.continuous_toCircle
  exact (continuous_const.sub (continuous_const.mul (Complex.continuous_conj.comp hz))).inv₀
    (fun x=>diskKernel_den_ne hw (Circle.norm_coe _))
lemma diskH_continuous_circle {t:ℂ}(ht:‖t‖<1):Continuous (fun x:CirclePoint=>diskH t (AddCircle.toCircle x:ℂ)):=by
  unfold diskH
  have hz : Continuous (fun x:CirclePoint=>(AddCircle.toCircle x:ℂ)):=continuous_induced_dom.comp AddCircle.continuous_toCircle
  exact (continuous_const.mul hz).div (continuous_const.sub (continuous_const.mul hz))
    (fun x=>diskH_den_ne ht (Circle.norm_coe _))
lemma weightedCauchy_zero (m:CirclePoint→ℝ):
    weightedCauchy m 0=∫ x,(m x:ℂ) ∂circleProbability:=by
  unfold weightedCauchy diskKernel
  simp
lemma diskH_mean {m:CirclePoint→ℝ}(hm:Continuous m){t:ℂ}(ht:‖t‖<1)
    (hMass:(∫x,(m x:ℂ)∂circleProbability)=1):
    (∫ x,(m x:ℂ)*diskH t (AddCircle.toCircle x:ℂ) ∂circleProbability)=conj (weightedCauchy m t-1):=by
  have hmc : Continuous (fun x=>(m x:ℂ)):=Complex.continuous_ofReal.comp hm
  have hk:=diskKernel_continuous_circle ht
  have hI:Integrable (fun x=>(m x:ℂ)*conj (diskKernel t (AddCircle.toCircle x:ℂ))) circleProbability:=
    (hmc.mul (Complex.continuous_conj.comp hk)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmI:Integrable (fun x=>(m x:ℂ)) circleProbability:=
    hmc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [diskH_kernel_conj ht (Circle.norm_coe _),mul_sub,mul_one]
  rw [integral_sub hI hmI,hMass,weightedCauchy,map_sub,map_one]
  congr 1
  rw [←integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp
lemma weightedCauchy_h_product {m:CirclePoint→ℝ}(hm:Continuous m){t w:ℂ}(ht:‖t‖<1)(hw:‖w‖<1)
    (hMass:(∫ x,(m x:ℂ) ∂circleProbability)=1):
    (∫ x,(m x:ℂ)*diskH t (AddCircle.toCircle x:ℂ)*diskKernel w (AddCircle.toCircle x:ℂ) ∂circleProbability)
      =diskH t w*weightedCauchy m w+(1+diskH t w)*conj (weightedCauchy m t-1):=by
  have hmc : Continuous (fun x=>(m x:ℂ)):=Complex.continuous_ofReal.comp hm
  have hK:=diskKernel_continuous_circle hw
  have hH:=diskH_continuous_circle ht
  have hKI:Integrable (fun x=>(m x:ℂ)*diskKernel w (AddCircle.toCircle x:ℂ)) circleProbability:=
    (hmc.mul hK).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hHI:Integrable (fun x=>(m x:ℂ)*diskH t (AddCircle.toCircle x:ℂ)) circleProbability:=
    (hmc.mul hH).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _=∫ x,diskH t w*((m x:ℂ)*diskKernel w (AddCircle.toCircle x:ℂ))+
          (1+diskH t w)*((m x:ℂ)*diskH t (AddCircle.toCircle x:ℂ)) ∂circleProbability:=by
      apply integral_congr_ae
      filter_upwards with x
      rw [mul_assoc,disk_kernel_h_product ht hw (Circle.norm_coe _)]
      ring
    _=_:=by rw [integral_add (hKI.const_mul _) (hHI.const_mul _),integral_const_mul,
      integral_const_mul,←weightedCauchy,diskH_mean hm ht hMass]
lemma weightedCauchy_conj_h_product {m:CirclePoint→ℝ}(hm:Continuous m){t w:ℂ}(ht:‖t‖<1)(hw:‖w‖<1)(hwt:w≠t):
    (∫ x,(m x:ℂ)*conj (diskH t (AddCircle.toCircle x:ℂ))*diskKernel w (AddCircle.toCircle x:ℂ) ∂circleProbability)
      =t/(w-t)*(weightedCauchy m w-weightedCauchy m t):=by
  have hmc : Continuous (fun x=>(m x:ℂ)):=Complex.continuous_ofReal.comp hm
  have hKI {v:ℂ}(hv:‖v‖<1):Integrable (fun x=>(m x:ℂ)*diskKernel v (AddCircle.toCircle x:ℂ)) circleProbability:=
    (hmc.mul (diskKernel_continuous_circle hv)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _=∫ x,t/(w-t)*((m x:ℂ)*diskKernel w (AddCircle.toCircle x:ℂ)-(m x:ℂ)*diskKernel t (AddCircle.toCircle x:ℂ)) ∂circleProbability:=by
      apply integral_congr_ae
      filter_upwards with x
      rw [mul_assoc,disk_kernel_conj_h_product ht hw (Circle.norm_coe _) hwt]
      ring
    _=_:=by rw [integral_const_mul,integral_sub (hKI hw) (hKI ht),←weightedCauchy,←weightedCauchy]
end R552
