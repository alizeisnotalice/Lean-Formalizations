module
public import R532.Gliding.PhysicalKernel

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform Finset
open scoped Classical ENNReal Topology BigOperators FourierTransform SchwartzMap ContDiff Interval
noncomputable section

theorem glidePowerAmplitude_symbol (s γ κ x:ℝ):
    (glidePowerAmplitude s γ κ x:ℂ)=glidePaperSymbol (-s) 0 (-γ) (-κ) (x/(2*Real.pi)):=by
  unfold glidePowerAmplitude glidePaperSymbol actualLogWeight
  rw [show 2*Real.pi*(x/(2*Real.pi))=x by field_simp]
  simp [Real.rpow_zero,mul_assoc]

theorem glideAngularIntegral_add_all {α:ℝ}(hα:0<α)(t X s γ κ U V N a b c:ℝ):
    glideAngularIntegral α t X s γ κ U V N a b+glideAngularIntegral α t X s γ κ U V N b c=
      glideAngularIntegral α t X s γ κ U V N a c:=by
  have hP:Continuous (glideAngularPhase α t X):=by
    unfold glideAngularPhase
    exact (continuous_const.mul (continuous_id.rpow_const (fun _=>Or.inr hα.le))).add (continuous_const.mul continuous_id)
  have hF:Continuous (fun x=>glideAngularWeighted s γ κ U V N x*actualPhaseExp (glideAngularPhase α t X) x):=
    (glideAngularWeighted_smooth s γ κ U V N).continuous.mul (continuousOn_univ.mp (actualPhaseExp_continuousOn hP.continuousOn))
  exact intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)

theorem glidePhysicalAngular_eq {α:ℝ}(hα:0<α)(t X s γ κ U V N:ℝ)(hU:0<U)(hV:0<V)(hUV:U≤V):
    (actualLogWeight 0 γ κ N:ℂ)*glidePhysicalKernel α t s γ κ (V/(2*Real.pi)) (U/(2*Real.pi))
      (by positivity) (by positivity) X=
      ((2*Real.pi:ℝ)⁻¹:ℂ)*(glideAngularIntegral α t X s γ κ U V N U (2*V)+
        glideAngularIntegral α t (-X) s γ κ U V N U (2*V)):=by
  let W:=actualLogWeight 0 γ κ N
  let A:=glideAngularWeighted s γ κ U V N
  let F:ℝ→ℂ:=fun ξ=>A ξ*Complex.exp ((t*|ξ| ^α+X*ξ:ℝ)*Complex.I)
  have hA:Continuous A:=(glideAngularWeighted_smooth s γ κ U V N).continuous
  have hF:Continuous F:=hA.mul (by fun_prop (disch:=positivity))
  have hEq:(fun η=>(W:ℂ)*(Complex.exp ((2*Real.pi*η*X:ℝ)*Complex.I)*
      (glidePhase α t η*glidePaperSymbol (-s) 0 (-γ) (-κ) η*
        glideBandpass (V/(2*Real.pi)) (U/(2*Real.pi)) (by positivity) (by positivity) η)))=
      fun η=>F (2*Real.pi*η):=by
    funext η
    unfold F A glideAngularWeighted glideAngularAmplitude glideAngularCutoff W
    rw [glideBandpass_apply]
    push_cast
    rw [glidePowerAmplitude_symbol,show (2*Real.pi*η)/(2*Real.pi)=η by field_simp]
    rw [show η/(V/(2*Real.pi))=2*Real.pi*η/V by field_simp,
      show η/(U/(2*Real.pi))=2*Real.pi*η/U by field_simp]
    push_cast
    unfold glidePhase
    rw [show Complex.exp ((↑t * ↑(|2*Real.pi*η| ^α) + ↑X * (2*↑Real.pi*↑η))*Complex.I)=
      Complex.exp (2*↑Real.pi*↑η*↑X*Complex.I)*Complex.exp (↑(t*|2*Real.pi*η| ^α)*Complex.I) by
        rw [← Complex.exp_add];congr 1;push_cast;ring]
    ring
  have hSupp:Function.support F⊆Set.Ioc (-2*V) (2*V):=by
    intro x hx
    by_contra! H
    have hX:2*V≤ |x|:=by
      by_contra! hh
      have hh':-(2*V)<x ∧ x<2*V:=abs_lt.mp hh
      exact H ⟨by linarith [hh'.1],hh'.2.le⟩
    exact hx (by unfold F A;rw [glideAngularWeighted_zero_high hU hV hUV hX,zero_mul])
  have hI:∫ξ,F ξ=∫ξ in -2*V..2*V,F ξ:=intervalIntegral.integral_eq_integral_of_support_subset hSupp |>.symm
  unfold glidePhysicalKernel
  rw [← integral_const_mul,hEq,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr (by positivity : 0<2*Real.pi)),Complex.real_smul,hI]
  rw [Complex.ofReal_inv]
  congr 1
  have hSplit:∫ξ in -2*V..2*V,F ξ=(∫ξ in -2*V..0,F ξ)+(∫ξ in 0..2*V,F ξ):=
    (intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)).symm
  rw [hSplit,show (∫ξ in -2*V..0,F ξ)=(∫ξ in (0:ℝ)..2*V,F (-ξ)) by
      rw [intervalIntegral.integral_comp_neg];congr 2 <;> ring]
  have hPos:∫ξ in (0:ℝ)..2*V,F ξ=glideAngularIntegral α t X s γ κ U V N 0 (2*V):=by
    unfold glideAngularIntegral
    apply intervalIntegral.integral_congr
    intro ξ hξ
    rw [uIcc_of_le (by positivity : 0≤2*V)] at hξ
    unfold F A glideAngularPhase actualPhaseExp
    dsimp only
    rw [abs_of_nonneg hξ.1]
  have hNeg:∫ξ in (0:ℝ)..2*V,F (-ξ)=glideAngularIntegral α t (-X) s γ κ U V N 0 (2*V):=by
    unfold glideAngularIntegral
    apply intervalIntegral.integral_congr
    intro ξ hξ
    rw [uIcc_of_le (by positivity : 0≤2*V)] at hξ
    unfold F A glideAngularPhase actualPhaseExp
    dsimp only
    rw [glideAngularWeighted_even,abs_neg,abs_of_nonneg hξ.1]
    congr 2;push_cast;ring
  rw [hPos,hNeg]
  have hShort(Y:ℝ):glideAngularIntegral α t Y s γ κ U V N 0 (2*V)=glideAngularIntegral α t Y s γ κ U V N U (2*V):=by
    have H:=glideAngularIntegral_add_all hα t Y s γ κ U V N 0 U (2*V)
    rw [glideAngularIntegral_zero_low hU hV hUV le_rfl hU.le le_rfl,zero_add] at H
    exact H.symm
  rw [hShort,hShort,add_comm]

end
end R532
