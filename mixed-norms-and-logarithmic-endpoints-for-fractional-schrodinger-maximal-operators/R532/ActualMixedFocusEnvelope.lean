module
public import R532.ActualMixedFocusOscBounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 3000000

theorem actualMixedFocus_osc_envelope {α:ℝ}(hα:0<α)(hα1:α<1):
    ∃B>0,∀L X:ℝ,1≤L→‖actualMixedFocusOsc α L X‖≤B*L^(-1/2:ℝ)/(1+(X/L)^2):=by
  obtain ⟨K,hK,H⟩:=actualMixedFocus_osc_bounds hα hα1
  refine ⟨5*K,by positivity,fun L X hL=>?_⟩
  have hL0:0<L:=zero_lt_one.trans_le hL
  have hP:0<L^(-1/2:ℝ):=Real.rpow_pos_of_pos hL0 _
  have hPos:0<1+(X/L)^2:=by positivity
  by_cases hX:2*L≤ |X|
  · have hx:0< |X|:=(by linarith : 0<2*L).trans_le hX
    have hXL:2≤ |X/L|:=by rw [abs_div,abs_of_pos hL0];exact (le_div_iff₀ hL0).2 hX
    have hXL2:4≤(X/L)^2:=by rw [←sq_abs];nlinarith
    have hLpow:1≤L^(3/2:ℝ):=Real.one_le_rpow hL (by norm_num)
    have hLbound:1/L^2≤L^(-1/2:ℝ):=by
      rw [show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg hL0.le,one_div]
      apply inv_anti₀ (Real.rpow_pos_of_pos hL0 _)
      rw [←Real.rpow_two L]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    refine (H L X hL).2 hX |>.trans ?_
    apply (le_div_iff₀ hPos).2
    have Eq: (K/|X|^2)*(1+(X/L)^2)=K*(1/(X^2)+1/L^2):=by
      rw [sq_abs]
      field_simp [ne_of_gt hL0,abs_ne_zero.mp hx.ne'] <;> ring
    rw [Eq]
    have hXS:L^2≤X^2:=by
      have h:=pow_le_pow_left₀ hL0.le (show L≤ |X| by linarith) 2
      rwa [sq_abs] at h
    have hInv:1/(X^2)≤1/L^2:=one_div_le_one_div_of_le (sq_pos_of_pos hL0) hXS
    calc
      _≤K*(2*(1/L^2)):=mul_le_mul_of_nonneg_left (by linarith) hK.le
      _≤K*(2*L^(-1/2:ℝ)):=by gcongr
      _≤_:=by nlinarith
  · have hXL:|X/L|≤2:=by rw [abs_div,abs_of_pos hL0];exact (div_le_iff₀ hL0).2 (by linarith)
    have hXL2:(X/L)^2≤4:=by
      rw [←sq_abs]
      nlinarith [abs_nonneg (X/L)]
    refine (H L X hL).1.trans ?_
    apply (le_div_iff₀ hPos).2
    have h:=mul_le_mul_of_nonneg_left (show 1+(X/L)^2≤5 by linarith) (mul_nonneg hK.le hP.le)
    convert h using 1 <;> ring

theorem actualMixedFocusPacket_osc (α x:ℝ){N h:ℝ}(hh:0<h)(hN:2≤N)(hw:2≤h*N)(hH:h=4/N):
    ‖actualMixedFocusPacket α hh hN hw x‖=
      ‖actualMixedFocusOsc α (N^α) (x*N/4)‖/(2*Real.pi):=by
  have hN0:0<N:=by linarith
  let F:=fun z:ℝ=>actualMixedProfile z*actualPhaseExp (fun z=>x*(N+z/h)-|N+z/h|^α) z
  let G:=fun z:ℝ=>actualMixedProfile z*actualPhaseExp (actualMixedFocusPhase α (N^α) (x*N/4)) z
  have hF:Function.support F⊆Ioc (-2:ℝ) 2:=by
    intro z hz
    by_contra! h
    have H:1≤|z|:=by by_contra! hn;apply h;have hh:=abs_lt.mp hn;exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
    exact hz (by unfold F;rw [actualMixedProfile_support _ H,zero_mul])
  have he:∫z:ℝ,F z=Complex.exp (↑(x*N)*Complex.I)*actualMixedFocusOsc α (N^α) (x*N/4):=by
    rw [←intervalIntegral.integral_eq_integral_of_support_subset hF,actualMixedFocusOsc,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le (by norm_num : (-2:ℝ)≤2)] at hz
    have hz0:0<1+z/4:=(by norm_num : (0:ℝ)<1/2).trans_le (actualMixedFocus_base hz).1
    have H1:N+z/h=N*(1+z/4):=by rw [hH];field_simp [hN0.ne'] <;> ring
    have H2:x*(N+z/h)-|N+z/h|^α=x*N+actualMixedFocusPhase α (N^α) (x*N/4) z:=by
      rw [H1,abs_of_pos (mul_pos hN0 hz0),Real.mul_rpow hN0.le hz0.le]
      unfold actualMixedFocusPhase
      ring
    unfold F
    dsimp only [actualPhaseExp]
    rw [H2,Complex.ofReal_add,add_mul,Complex.exp_add]
    ring
  rw [actualMixedFocusPacket_integral α x hh hN hw]
  change ‖(∫z,F z)/(2*(Real.pi:ℂ))‖=_
  rw [he,norm_div,norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos]

theorem actualMixedFocusPacket_envelope {α:ℝ}(hα:0<α)(hα1:α<1):
    ∃B>0,∀(N:ℝ)(hN:2≤N),∀x:ℝ,∀{h:ℝ}(hh:0<h)(hw:2≤h*N),h=4/N→
      ‖actualMixedFocusPacket α hh hN hw x‖≤
        B*N^(-α/2)/(1+(x*(N^(1-α)/4))^2):=by
  obtain ⟨K,hK,HK⟩:=actualMixedFocus_osc_envelope hα hα1
  refine ⟨K/(2*Real.pi),by positivity,fun N hN x h hh hw hH=>?_⟩
  have hN0:0<N:=by linarith
  have hL:1≤N^α:=Real.one_le_rpow (by linarith) hα.le
  have H:=HK (N^α) (x*N/4) hL
  rw [actualMixedFocusPacket_osc α x hh hN hw hH]
  refine (div_le_div_of_nonneg_right H (by positivity : 0≤2*Real.pi)).trans_eq ?_
  have he1:(N^α)^(-1/2:ℝ)=N^(-α/2):=by rw [←Real.rpow_mul hN0.le];congr 1;ring
  have he2:(x*N/4)/(N^α)=x*(N^(1-α)/4):=by
    rw [Real.rpow_sub hN0,Real.rpow_one]
    ring
  rw [he1,he2]
  ring

end
end R532
