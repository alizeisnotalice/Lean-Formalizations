module
public import R552.ActualDiskPhaseCount
public import R552.ActualDiskAnalyticPower
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology
open scoped ComplexConjugate

def phaseUnit (t:ℝ):ℂ:=Complex.exp ((t:ℂ)*Complex.I)

theorem phaseUnit_norm (t:ℝ):‖phaseUnit t‖=1:=by simp [phaseUnit,Complex.norm_exp,Complex.mul_re]
theorem phaseUnit_add (s t:ℝ):phaseUnit (s+t)=phaseUnit s*phaseUnit t:=by unfold phaseUnit;push_cast;rw [add_mul,Complex.exp_add]
theorem phaseUnit_zero:phaseUnit 0=1:=by simp[phaseUnit]
theorem phaseUnit_neg (t:ℝ):phaseUnit (-t)=(phaseUnit t)⁻¹:=by unfold phaseUnit;push_cast;rw [neg_mul,Complex.exp_neg]
theorem phaseUnit_period (t:ℝ):phaseUnit (t+2*Real.pi)=phaseUnit t:=by rw[phaseUnit_add];simp [phaseUnit,Complex.exp_two_pi_mul_I]
theorem phaseUnit_coe (t:ℝ):phaseUnit t=(Circle.exp t:ℂ):=rfl

def phaseFactor (u:ℂ) (t:ℝ):ℝ:=if ‖u‖<1 then t+Complex.arg (1-u*phaseUnit (-t)) else
  if ‖u‖=1 then (t+Complex.arg u)/2+Real.pi/2 else Complex.arg (-u)+Complex.arg (1-phaseUnit t/u)

def phaseFactorWeight (u:ℂ):ℕ:=if ‖u‖<1 then 2 else if ‖u‖=1 then 1 else 0

theorem phaseFactor_continuous (u:ℂ):Continuous (phaseFactor u):=by
  have hf:Continuous phaseUnit:=Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  unfold phaseFactor
  split
  · rename_i hu
    apply continuous_id.add
    apply continuous_iff_continuousAt.mpr
    intro t
    have h:0<(1-u*phaseUnit (-t)).re:=by
      have H:=Complex.re_le_norm (u*phaseUnit (-t));rw [norm_mul,phaseUnit_norm,mul_one] at H
      simp only [Complex.sub_re,Complex.one_re];linarith
    have hC : Continuous (fun s:ℝ=>1-u*phaseUnit (-s)) := continuous_const.sub (continuous_const.mul (hf.comp continuous_neg))
    exact ContinuousAt.comp (g:=Complex.arg) (f:=fun s:ℝ=>1-u*phaseUnit (-s)) (Complex.continuousAt_arg (Or.inl h)) hC.continuousAt
  · split
    · fun_prop
    · rename_i hu hU
      have hU':1<‖u‖:=lt_of_le_of_ne (le_of_not_gt hu) (Ne.symm hU)
      apply continuous_const.add
      apply continuous_iff_continuousAt.mpr
      intro t
      have h:0<(1-phaseUnit t/u).re:=by
        have H:=Complex.re_le_norm (phaseUnit t/u);rw [norm_div,phaseUnit_norm] at H
        have hI:1/‖u‖<1:=(div_lt_iff₀ (by linarith : 0<‖u‖)).mpr (by linarith)
        simp only [Complex.sub_re,Complex.one_re];linarith
      have hC : Continuous (fun s:ℝ=>1-phaseUnit s/u) := continuous_const.sub (hf.div_const u)
      exact ContinuousAt.comp (g:=Complex.arg) (f:=fun s:ℝ=>1-phaseUnit s/u) (Complex.continuousAt_arg (Or.inl h)) hC.continuousAt

theorem phaseFactor_gain (u:ℂ):phaseFactor u (2*Real.pi)=phaseFactor u 0+(phaseFactorWeight u:ℝ)*Real.pi:=by
  unfold phaseFactor phaseFactorWeight
  split <;> rename_i hu
  · have he : phaseUnit (-(2*Real.pi))=phaseUnit (-0):=by
      have H:=phaseUnit_period (-(2*Real.pi))
      rw [neg_add_cancel] at H
      simpa using H.symm
    rw [he]
    push_cast
    ring
  · split <;> rename_i hU
    · push_cast;ring
    · have he:phaseUnit (2*Real.pi)=phaseUnit 0:=by simpa using phaseUnit_period 0
      rw[he];simp

/-- Signed amplitude is essential when a factor has a boundary zero: its
continuous phase accounts for a half turn even through a vanishing amplitude. -/
theorem phaseFactor_representation (u:ℂ)(t:ℝ):∃ a:ℝ,phaseUnit t-u=(a:ℂ)*phaseUnit (phaseFactor u t):=by
  unfold phaseFactor
  split
  · rename_i hu
    let v:=1-u*phaseUnit (-t)
    refine ⟨‖v‖,?_⟩
    rw [phaseUnit_add]
    have hv : (‖v‖:ℂ)*phaseUnit (Complex.arg v)=v:=Complex.norm_mul_exp_arg_mul_I _
    rw [show (‖v‖:ℂ)*(phaseUnit t*phaseUnit (Complex.arg v))=phaseUnit t*((‖v‖:ℂ)*phaseUnit (Complex.arg v)) by ring,hv]
    unfold v
    have hN:phaseUnit t≠0:=by intro h; have H:=phaseUnit_norm t; rw [h,norm_zero] at H; norm_num at H
    rw [phaseUnit_neg]
    field_simp [hN]
  · split
    · rename_i h
      let s:=Complex.arg u
      have hs:phaseUnit s=u:=by
        have H:=Complex.norm_mul_exp_arg_mul_I u
        rw [h,Complex.ofReal_one,one_mul] at H
        exact H
      let A:ℝ:=(t+s)/2
      let d:ℝ:=(t-s)/2
      refine ⟨2*Real.sin d,?_⟩
      change phaseUnit t-u=(↑(2*Real.sin d):ℂ)*phaseUnit (A+Real.pi/2)
      have ht:phaseUnit t=phaseUnit A*phaseUnit d:=by rw [←phaseUnit_add,show A+d=t by dsimp[A,d];ring]
      have hs':phaseUnit s=phaseUnit A*phaseUnit (-d):=by rw [←phaseUnit_add,show A+(-d)=s by dsimp[A,d];ring]
      have hπ:phaseUnit (Real.pi/2)=Complex.I:=by unfold phaseUnit; push_cast;exact Complex.exp_pi_div_two_mul_I
      have hd:phaseUnit d-phaseUnit (-d)=(↑(2*Real.sin d):ℂ)*Complex.I:=by
        unfold phaseUnit
        rw [Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg]
        push_cast
        ring
      rw [ht,←hs,hs',←mul_sub,hd,phaseUnit_add,hπ]
      ring
    · rename_i hu hv
      let v:=1-phaseUnit t/u
      refine ⟨‖u‖*‖v‖,?_⟩
      rw [phaseUnit_add,Complex.ofReal_mul]
      have hu' : (‖u‖:ℂ)*phaseUnit (Complex.arg (-u))=-u:=by simpa [norm_neg,phaseUnit] using Complex.norm_mul_exp_arg_mul_I (-u)
      have hv' : (‖v‖:ℂ)*phaseUnit (Complex.arg v)=v:=Complex.norm_mul_exp_arg_mul_I _
      rw [show (‖u‖:ℂ)*‖v‖*(phaseUnit (Complex.arg (-u))*phaseUnit (Complex.arg v))=
        ((‖u‖:ℂ)*phaseUnit (Complex.arg (-u)))*((‖v‖:ℂ)*phaseUnit (Complex.arg v)) by ring,hu',hv']
      unfold v
      have hU:u≠0:=by intro H;subst u;norm_num at hu
      field_simp [hU] <;> ring

end R552
