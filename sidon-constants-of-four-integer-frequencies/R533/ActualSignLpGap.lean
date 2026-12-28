module
public import R533.ActualSignLpLower
public import Mathlib.Analysis.Real.Pi.Bounds
public import R533.ActualMinimalCardinality

@[expose] public section
namespace R533.Actual
open MeasureTheory Real Set
open scoped ENNReal ComplexConjugate
noncomputable section

theorem unit_centered_cos_bound {t:ℝ}(ht:|t|≤1/2500){k:ℝ}(hk:|k|≤3):
    (9997/10000:ℝ)≤Real.cos (k*(2*π*t)):=by
  have hb:|k*(2*π*t)|≤(1/125:ℝ):=by
    rw[abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_nonneg Real.pi_pos.le]
    calc
      _≤3*(2*π* (1/2500)):=by gcongr
      _≤_:=by linarith[Real.pi_lt_d2]
  have hb':(k*(2*π*t))^2≤(1/125:ℝ)^2:=by
    rw[←sq_abs (k*(2*π*t))]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  linarith[Real.one_sub_sq_div_two_le_cos (x:=k*(2*π*t))]

theorem centered_cos_sharp {t:ℝ}(ht:|t|≤1/2500){k:ℝ}(hk:|k|≤3):
    (99996/100000:ℝ)≤Real.cos (k*(2*π*t)):=by
  have hb:|k*(2*π*t)|≤(1/125:ℝ):=by
    rw[abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_nonneg Real.pi_pos.le]
    calc
      _≤3*(2*π*(1/2500)):=by gcongr
      _≤_:=by linarith[Real.pi_lt_d2]
  have hb':(k*(2*π*t))^2≤(1/125:ℝ)^2:=by
    rw[←sq_abs (k*(2*π*t))]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  linarith[Real.one_sub_sq_div_two_le_cos (x:=k*(2*π*t))]

theorem cis_pow_nat (t:ℝ)(n:ℕ):cis t^n=cis ((n:ℝ)*t):=by
  simpa using (cis_zpow t (n:ℤ)).symm

theorem centered_four_positive_norm (a b c d:ℝ)(ha:0≤a)(hb:0≤b)(hc:0≤c)(hd:0≤d)
    {t:ℝ}(ht:|t|≤1/2500):
    (99996/100000:ℝ)*(a+b+c+d)≤‖fourHaarEval 2 a b c d (t:Torus)‖:=by
  let θ:=2*π*t
  have hz:(AddCircle.toCircle (t:Torus):ℂ)=cis θ:=by
    rw[AddCircle.toCircle_apply_mk]
    simp[cis,θ]
  have He:cis (-3*θ)*fourHaarEval 2 a b c d (t:Torus)=
      (a:ℂ)*cis (-3*θ)+(b:ℂ)*cis (-1*θ)+(c:ℂ)*cis (0*θ)+(d:ℂ)*cis (3*θ):=by
    simp only[fourHaarEval,R533.Phase.eval,hz,mul_add,pow_one,cis_pow_nat,Nat.cast_ofNat]
    have he₂:cis (-3*θ)*cis (2*θ)=cis (-1*θ):=by rw[←cis_add]; congr 1; ring
    have he₃:cis (-3*θ)*cis (3*θ)=cis (0*θ):=by rw[←cis_add]; congr 1; ring
    have he₆:cis (-3*θ)*cis (6*θ)=cis (3*θ):=by rw[←cis_add]; congr 1; ring
    calc
      _=(a:ℂ)*cis (-3*θ)+(b:ℂ)*(cis (-3*θ)*cis (2*θ))+
        (c:ℂ)*(cis (-3*θ)*cis (3*θ))+(d:ℂ)*(cis (-3*θ)*cis (6*θ)):=by ring
      _=_:=by rw[he₂,he₃,he₆]
  have h₀:=centered_cos_sharp ht (show |(-3:ℝ)|≤3 by norm_num)
  have h₁:=centered_cos_sharp ht (show |(-1:ℝ)|≤3 by norm_num)
  have h₂:=centered_cos_sharp ht (show |(0:ℝ)|≤3 by norm_num)
  have h₃:=centered_cos_sharp ht (show |(3:ℝ)|≤3 by norm_num)
  calc
    _≤(cis (-3*θ)*fourHaarEval 2 a b c d (t:Torus)).re:=by
      rw[He]
      simp only[Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero,cis_re]
      change _≤a*Real.cos (-3*(2*π*t))+b*Real.cos (-1*(2*π*t))+
        c*Real.cos 0+d*Real.cos (3*(2*π*t))
      rw[show Real.cos 0=Real.cos (0*(2*π*t)) by simp]
      nlinarith [mul_le_mul_of_nonneg_left h₀ ha,mul_le_mul_of_nonneg_left h₁ hb,
        mul_le_mul_of_nonneg_left h₂ hc,mul_le_mul_of_nonneg_left h₃ hd]
    _≤‖cis (-3*θ)*fourHaarEval 2 a b c d (t:Torus)‖:=Complex.re_le_norm _
    _=_:=by rw[norm_mul,cis_norm,one_mul]

theorem actual_complex_sign_Lp_strict {p:ℝ}(hp:10000≤p):
    ∃a b c d u v w y:ℂ,‖u‖=1∧‖v‖=1∧‖w‖=1∧‖y‖=1∧
      Real.sqrt 2*haarLp (ENNReal.ofReal p) (fourHaarEval 2 a b c d)<
        haarLp (ENNReal.ofReal p) (fourHaarEval 2 (u*a) (v*b) (w*c) (y*d)):=by
  obtain ⟨a,b,c,d,M,hM,hPt,hGap⟩:=R533.Phase.witness0236
  obtain ⟨u,hu,hu'⟩:=align_phase a
  obtain ⟨v,hv,hv'⟩:=align_phase b
  obtain ⟨w,hw,hw'⟩:=align_phase c
  obtain ⟨y,hy,hy'⟩:=align_phase d
  refine ⟨a,b,c,d,u,v,w,y,hu,hv,hw,hy,?_⟩
  rw[hu',hv',hw',hy']
  let A:=‖a‖+‖b‖+‖c‖+‖d‖
  let B:ℝ:=(99996/100000)*A
  have hA:0≤A:=by dsimp[A];positivity
  have hB:0≤B:=by dsimp[B];positivity
  have hp':0<p:=by linarith
  have hU:=haarLp_uniform_upper hp' (continuous_fourHaarEval 2 a b c d) hM.le
    (fun t=>hPt _ (Circle.norm_coe _))
  have hL:=haarLp_interval_lower hp' (continuous_fourHaarEval 2 ‖a‖ ‖b‖ ‖c‖ ‖d‖)
    (a:=(-1/2500:ℝ)) (b:=1/2500) (L:=B) (by norm_num) (by norm_num) hB
      (fun t ht=>centered_four_positive_norm _ _ _ _ (norm_nonneg _) (norm_nonneg _)
        (norm_nonneg _) (norm_nonneg _) (abs_le.mpr ⟨by linarith[ht.1],ht.2⟩))
  rw[show (1/2500:ℝ)-(-1/2500)=1/1250 by norm_num] at hL
  have hR:=arc_rpow_lower hp
  have hs:Real.sqrt 2<(14143/10000:ℝ):=by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw[Real.sq_sqrt (by norm_num)]
    norm_num
  have hG:(2831/2000:ℝ)*M<A:=hGap
  have hmid: (14143/10000:ℝ)*M < B*(99925/100000):=by dsimp[B];linarith
  calc
    _≤Real.sqrt 2*M:=mul_le_mul_of_nonneg_left hU (Real.sqrt_nonneg _)
    _<(14143/10000:ℝ)*M:=mul_lt_mul_of_pos_right hs hM
    _<B*(99925/100000):=hmid
    _≤B*(1/1250:ℝ)^(1/p):=mul_le_mul_of_nonneg_left hR hB
    _≤_:=hL

end
end R533.Actual
