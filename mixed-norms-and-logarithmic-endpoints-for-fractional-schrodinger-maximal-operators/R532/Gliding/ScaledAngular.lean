module
public import R532.Gliding.OuterStationary
public import R532.Gliding.StationaryScales

@[expose] public section
namespace R532
open MeasureTheory Set Filter Asymptotics
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section

def glideScaledAngular (α t γ κ U V N d:ℝ):ℂ:=
  ((glidePhysicalStep α N/(2*Real.pi):ℝ):ℂ)*
    (glideAngularIntegral α t (glidePhysicalStep α N*|d|) (α/2) γ κ U V N U (2*V)+
     glideAngularIntegral α t (-(glidePhysicalStep α N*|d|)) (α/2) γ κ U V N U (2*V))

theorem glideScaledAngular_physical {α t γ κ U V N d:ℝ}
    (hα:0<α)(hU:0<U)(hV:0<V)(hUV:U≤V):
    glideScaledAngular α t γ κ U V N d=
      ((glidePhysicalStep α N*actualLogWeight 0 γ κ N:ℝ):ℂ)*
        glidePhysicalKernel α t (α/2) γ κ (V/(2*Real.pi)) (U/(2*Real.pi))
          (by positivity) (by positivity) (glidePhysicalStep α N*d):=by
  unfold glideScaledAngular
  rw [Complex.ofReal_mul,mul_assoc]
  rw [glidePhysicalAngular_eq hα t _ (α/2) γ κ U V N hU hV hUV]
  have hEq:((glidePhysicalStep α N/(2*Real.pi):ℝ):ℂ)=((glidePhysicalStep α N:ℝ):ℂ)*(((2*Real.pi:ℝ)⁻¹:ℝ):ℂ):=by push_cast;ring
  rw [hEq,mul_assoc,Complex.ofReal_inv]
  by_cases hd:0≤d
  · rw [abs_of_nonneg hd]
  · rw [abs_of_neg (lt_of_not_ge hd),mul_neg,neg_neg,add_comm]

def glideOuterError (α γ κ N:ℝ):ℝ:=
  (12/(2*Real.pi*glideStationaryGap α))*glideOuterVariation (α/2) γ κ N

theorem glideOuterError_tends {α γ κ:ℝ}(hα:0<α):
    Tendsto (fun N:ℝ=>glideOuterError α γ κ N*Real.log N) atTop (𝓝 0):=by
  have H:=(glideOuterVariation_tends (γ:=γ) (κ:=κ) (show 0<α/2 by positivity)).const_mul (12/(2*Real.pi*glideStationaryGap α))
  simpa only [← mul_assoc,mul_zero,glideOuterError] using H

theorem glideOuterError_nonneg {α γ κ N:ℝ}(hα₁:α<1)(hN:1≤N):
    0≤glideOuterError α γ κ N:=by
  unfold glideOuterError glideOuterVariation
  have hN₀:0<N:=zero_lt_one.trans_le hN
  have hP:N^(1/2:ℝ)≤N^2:=by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  exact mul_nonneg (by positivity [glideStationaryGap_pos hα₁]) (glideAngularVariation_nonneg (glideVariationConstant_nonneg _ _ _) (by positivity) (by positivity) hP)

theorem glideScaled_outer_bound {α t γ κ U V N d:ℝ}(hα:0<α)(hα₁:α<1)(ht:0<t)(hN:0<N)
    (hd:0 < |d|)(hU:0<U)(hV:0<V)(hUV:U≤V)
    (hDU:N^(1/2:ℝ)≤U)(hVE:2*V≤N^2)
    (hDL:N^(1/2:ℝ)≤(3/4)*glideStationaryPoint α N t d)
    (hRE:(5/4)*glideStationaryPoint α N t d≤N^2)
    (hW:∀x∈Icc (N^(1/2:ℝ)) (N^2),actualLogWeight 0 γ κ N/actualLogWeight 0 γ κ x≤2):
    let M:=glideStationaryPoint α N t d
    ‖glideScaledAngular α t γ κ U V N d-
      ((glidePhysicalStep α N/(2*Real.pi):ℝ):ℂ)*
      glideAngularIntegral α t (-(glidePhysicalStep α N*|d|)) (α/2) γ κ U V N ((3/4)*M) ((5/4)*M)‖≤
        glideOuterError α γ κ N/|d|:=by
  let M:=glideStationaryPoint α N t d
  let h:=glidePhysicalStep α N
  have hh:0<h:=Real.rpow_pos_of_pos hN _
  have hM:0<M:=glideStationaryPoint_pos hα hN ht hd
  have hSlope:t*α*M^(α-1)=h*|d|:=by
    rw [mul_comm t α]
    exact glideStationaryPoint_equation hα hα₁ hN ht hd
  have H:=glideOuterStationary_bound (U:=U) (V:=V) hα hα₁ ht hM (s:=α/2) (by positivity) (by positivity) hDL hRE hW
  change ‖_‖≤_ at H
  rw [hSlope] at H
  have hD:0<N^(1/2:ℝ):=by positivity
  change ‖glideScaledAngular α t γ κ U V N d-((h/(2*Real.pi):ℝ):ℂ)*
       glideAngularIntegral α t (-(h*|d|)) (α/2) γ κ U V N ((3/4)*M) ((5/4)*M)‖≤_
  unfold glideScaledAngular
  change ‖((h/(2*Real.pi):ℝ):ℂ)*_ -((h/(2*Real.pi):ℝ):ℂ)*_‖≤_
  rw [← mul_sub,glideAngularIntegral_extend hU hV hUV hD hDU hVE,
    glideAngularIntegral_extend hU hV hUV hD hDU hVE,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  calc
    _≤(h/(2*Real.pi))*((12/(glideStationaryGap α*(h*|d|)))*glideOuterVariation (α/2) γ κ N):=mul_le_mul_of_nonneg_left H (by positivity)
    _=_:=by unfold glideOuterError;field_simp [hh.ne',hd.ne',(glideStationaryGap_pos hα₁).ne',Real.pi_ne_zero]

end
end R532
