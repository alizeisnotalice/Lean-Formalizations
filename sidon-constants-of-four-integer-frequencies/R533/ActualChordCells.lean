module
public import R533.ActualAtomicDual

@[expose] public section
namespace R533.Actual
open Complex Real Finset
open scoped BigOperators ComplexConjugate
noncomputable section

def circleDen(t:ℝ):ℂ:=1-(t:ℂ)*Complex.I

def circleRational(t:ℝ):ℂ:=(1+(t:ℂ)*Complex.I)/circleDen t

theorem circleDen_normSq(t:ℝ):‖circleDen t‖^2=1+t^2:=by
  rw[Complex.sq_norm,Complex.normSq_apply]
  simp[circleDen]
  ring

theorem circleDen_norm_ge (t:ℝ):1≤‖circleDen t‖:=by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw[circleDen_normSq]
  nlinarith

theorem circleDen_ne_zero(t:ℝ):circleDen t≠0:=by
  intro h
  have H:=circleDen_norm_ge t
  norm_num[h] at H

theorem circleRational_unit(t:ℝ):‖circleRational t‖=1:=by
  have H:‖(1:ℂ)+(t:ℂ)*Complex.I‖^2=1+t^2:=by
    rw[Complex.sq_norm,Complex.normSq_apply]
    simp
    ring
  unfold circleRational
  rw[norm_div]
  apply (div_eq_one_iff_eq (norm_ne_zero_iff.mpr (circleDen_ne_zero t))).2
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw[H,circleDen_normSq]

def chordMix(q:ℝ)(u v:ℂ):ℂ:=((1-q:ℝ):ℂ)*u+(q:ℂ)*v

theorem rationalChord_bound {a b x:ℝ}(hab:a<b)(ha:a≤x)(hb:x≤b):
    let q:ℝ:=(x-a)/(b-a)
    ‖circleRational x-chordMix q (circleRational a) (circleRational b)‖≤(b-a)^2/2:=by
  dsimp only
  let q:ℝ:=(x-a)/(b-a)
  have hden:0<b-a:=sub_pos.mpr hab
  have hq:q*(b-a)=x-a:=div_mul_cancel₀ _ hden.ne'
  have hqc:(q:ℂ)*((b:ℂ)-(a:ℂ))=(x:ℂ)-(a:ℂ):=by exact_mod_cast hq
  have hEq: (circleRational x-chordMix q (circleRational a) (circleRational b))*
      (circleDen a*circleDen b*circleDen x)=
      2*((x-a:ℝ):ℂ)*((b-x:ℝ):ℂ):=by
    have hD(t:ℝ):(circleRational t+1)*circleDen t=2:=by
      unfold circleRational
      rw[add_mul,div_mul_cancel₀ _ (circleDen_ne_zero t)]
      unfold circleDen
      ring
    unfold chordMix
    push_cast
    calc
      _=((circleRational x+1)*circleDen x)*(circleDen a*circleDen b)-
        (1-(q:ℂ))*((circleRational a+1)*circleDen a)*(circleDen b*circleDen x)-
        (q:ℂ)*((circleRational b+1)*circleDen b)*(circleDen a*circleDen x):=by ring
      _=2*(circleDen a*circleDen b-(1-(q:ℂ))*circleDen b*circleDen x-
        (q:ℂ)*circleDen a*circleDen x):=by rw[hD,hD,hD];ring
      _=2*Complex.I*((x:ℂ)-(a:ℂ))*(circleDen b-circleDen x)+
        2*Complex.I*((x:ℂ)-(a:ℂ)-(q:ℂ)*((b:ℂ)-(a:ℂ)))*circleDen x:=by unfold circleDen;ring
      _=2*((x:ℂ)-(a:ℂ))*((b:ℂ)-(x:ℂ)):=by
        rw[hqc,sub_self,mul_zero,zero_mul,add_zero]
        unfold circleDen
        linear_combination (-2*((x:ℂ)-(a:ℂ))*((b:ℂ)-(x:ℂ)))*Complex.I_sq

  have hprod:1≤‖circleDen a*circleDen b*circleDen x‖:=by
    simp only[norm_mul]
    nlinarith [circleDen_norm_ge a,circleDen_norm_ge b,circleDen_norm_ge x,
      mul_le_mul (circleDen_norm_ge a) (circleDen_norm_ge b) (by norm_num) (norm_nonneg (circleDen a))]
  have H:=congrArg norm hEq
  have hR:‖(2:ℂ)*((x-a:ℝ):ℂ)*((b-x:ℝ):ℂ)‖=2*(x-a)*(b-x):=by
    rw[norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ha),abs_of_nonneg (sub_nonneg.mpr hb)]
    norm_num
  rw[norm_mul,hR] at H

  calc
    _≤‖circleRational x-chordMix q (circleRational a) (circleRational b)‖*‖circleDen a*circleDen b*circleDen x‖:=by
      simpa only[mul_one] using mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _=2*(x-a)*(b-x):=H
    _≤_:=by nlinarith[sq_nonneg (2*x-a-b)]

def normalDualTarget (s:ℂ)(t v:ℝ):Fin 4→ℂ:=![1,circleRational t,s*circleRational v,1]

def dualTargetMix(q:ℝ)(u v:Fin 4→ℂ):Fin 4→ℂ:=fun i=>chordMix q (u i) (v i)

theorem cell_dual_bound (n:Fin 4→ℤ)(hn:Function.Injective n)(s:ℂ)(hs:‖s‖=1)
    (a b h t v C:ℝ)(hh:0<h)(ht:a≤t∧t≤a+h)(hv:b≤v∧v≤b+h)
    (h00:dualBound n (normalDualTarget s a b) C)
    (h01:dualBound n (normalDualTarget s a (b+h)) C)
    (h10:dualBound n (normalDualTarget s (a+h) b) C)
    (h11:dualBound n (normalDualTarget s (a+h) (b+h)) C):
    dualBound n (normalDualTarget s t v) (C+(71/100:ℝ)*h^2):=by
  let p:ℝ:=(t-a)/h
  let q:ℝ:=(v-b)/h
  have hp0:0≤p:=div_nonneg (sub_nonneg.mpr ht.1) hh.le
  have hp1:p≤1:=(div_le_one hh).2 (by linarith[ht.2])
  have hq0:0≤q:=div_nonneg (sub_nonneg.mpr hv.1) hh.le
  have hq1:q≤1:=(div_le_one hh).2 (by linarith[hv.2])
  let U:=dualTargetMix p (dualTargetMix q (normalDualTarget s a b) (normalDualTarget s a (b+h)))
    (dualTargetMix q (normalDualTarget s (a+h) b) (normalDualTarget s (a+h) (b+h)))
  have h₀:=dualBound_convex n _ _ C C q hq0 hq1 h00 h01
  have h₁:=dualBound_convex n _ _ C C q hq0 hq1 h10 h11
  rw[show (1-q)*C+q*C=C by ring] at h₀ h₁
  have hU:dualBound n U C:=by
    have H:=dualBound_convex n _ _ C C p hp0 hp1 h₀ h₁
    rw[show (1-p)*C+p*C=C by ring] at H
    exact H
  have hI₁:‖circleRational t-chordMix p (circleRational a) (circleRational (a+h))‖≤h^2/2:=by
    have H:=rationalChord_bound (a:=a) (b:=a+h) (x:=t) (by linarith) ht.1 ht.2
    simpa only[show a+h-a=h by ring,p] using H
  have hI₂:‖circleRational v-chordMix q (circleRational b) (circleRational (b+h))‖≤h^2/2:=by
    have H:=rationalChord_bound (a:=b) (b:=b+h) (x:=v) (by linarith) hv.1 hv.2
    simpa only[show b+h-b=h by ring,q] using H
  have h0:U 0=1:=by simp[U,dualTargetMix,chordMix,normalDualTarget] <;> ring
  have h3:U 3=1:=by simp[U,dualTargetMix,chordMix,normalDualTarget] <;> ring
  have h1:U 1=chordMix p (circleRational a) (circleRational (a+h)):=by
    simp[U,dualTargetMix,chordMix,normalDualTarget]
    ring
  have h2:U 2=s*chordMix q (circleRational b) (circleRational (b+h)):=by
    simp[U,dualTargetMix,chordMix,normalDualTarget]
    ring
  apply dualBound_error n hn _ U hU (hE0:=by positivity)
  simp only[Fin.sum_univ_four,h0,h1,h2,h3,normalDualTarget]
  norm_num
  rw[show s*circleRational v-s*chordMix q (circleRational b) (circleRational (b+h))=
    s*(circleRational v-chordMix q (circleRational b) (circleRational (b+h)) ) by ring,norm_mul,hs,one_mul]
  have H1:=pow_le_pow_left₀ (norm_nonneg _) hI₁ 2
  have H2:=pow_le_pow_left₀ (norm_nonneg _) hI₂ 2
  nlinarith [sq_nonneg (h^2)]

end
end R533.Actual
