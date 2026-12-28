module
public import R533.ActualCertifiedCells

@[expose] public section
namespace R533.Actual
open Complex Real Finset
open scoped BigOperators ComplexConjugate
noncomputable section

def specialDualTarget (s:ℂ)(t v:ℝ):Fin 4→ℂ:=![1,circleRational t,-1,(-s)*circleRational v]

theorem specialCell_dual_bound (n:Fin 4→ℤ)(hn:Function.Injective n)(s:ℂ)(hs:‖s‖=1)
    (a b h t v C:ℝ)(hh:0<h)(ht:a≤t∧t≤a+h)(hv:b≤v∧v≤b+h)
    (h00:dualBound n (specialDualTarget s a b) C)
    (h01:dualBound n (specialDualTarget s a (b+h)) C)
    (h10:dualBound n (specialDualTarget s (a+h) b) C)
    (h11:dualBound n (specialDualTarget s (a+h) (b+h)) C):
    dualBound n (specialDualTarget s t v) (C+(71/100:ℝ)*h^2):=by
  let p:ℝ:=(t-a)/h
  let q:ℝ:=(v-b)/h
  have hp0:0≤p:=div_nonneg (sub_nonneg.mpr ht.1) hh.le
  have hp1:p≤1:=(div_le_one hh).2 (by linarith[ht.2])
  have hq0:0≤q:=div_nonneg (sub_nonneg.mpr hv.1) hh.le
  have hq1:q≤1:=(div_le_one hh).2 (by linarith[hv.2])
  let U:=dualTargetMix p (dualTargetMix q (specialDualTarget s a b) (specialDualTarget s a (b+h)))
    (dualTargetMix q (specialDualTarget s (a+h) b) (specialDualTarget s (a+h) (b+h)))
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
  have h0:U 0=1:=by simp[U,dualTargetMix,chordMix,specialDualTarget] <;> ring
  have h2:U 2= -1:=by simp[U,dualTargetMix,chordMix,specialDualTarget] <;> ring
  have h1:U 1=chordMix p (circleRational a) (circleRational (a+h)):=by
    simp[U,dualTargetMix,chordMix,specialDualTarget]
    ring
  have h3:U 3= -s*chordMix q (circleRational b) (circleRational (b+h)):=by
    simp[U,dualTargetMix,chordMix,specialDualTarget]
    ring
  apply dualBound_error n hn _ U hU (hE0:=by positivity)
  simp only[Fin.sum_univ_four,h0,h1,h2,h3,specialDualTarget]
  norm_num
  rw[show -(s*circleRational v)+s*chordMix q (circleRational b) (circleRational (b+h))=
    (-s)*(circleRational v-chordMix q (circleRational b) (circleRational (b+h)) ) by ring,norm_mul,norm_neg,hs,one_mul]
  have H1:=pow_le_pow_left₀ (norm_nonneg _) hI₁ 2
  have H2:=pow_le_pow_left₀ (norm_nonneg _) hI₂ 2
  nlinarith [sq_nonneg (h^2)]

end
end R533.Actual
