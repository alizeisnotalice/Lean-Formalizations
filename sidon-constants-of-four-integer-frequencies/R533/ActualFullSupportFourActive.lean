module
public import R533.ActualFullSupportFirstVariation

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def fullScaledGradient1 {m:ℕ}(k:Fin m→ℤ)(w x:Fin m→ℝ):ℝ:=
  -(relationLength k:ℝ)/sin (π/(relationLength k:ℝ))*fullTauGradient k w x
def fullScaledGradient2 {m:ℕ}(k b:Fin m→ℤ)(w x:Fin m→ℝ):ℝ:=
  -1/(cos (π/(relationLength k:ℝ))*π)*fullVGradient k b w x
def fullScaledGradient3 {m:ℕ}(k b:Fin m→ℤ)(x:Fin m→ℝ):ℝ:=
  -1/(cos (π/(relationLength k:ℝ))*π)*fullBetaGradient k b x

def fullContactPattern {m:ℕ}(k b:Fin m→ℤ)(w x:Fin m→ℝ)(β0 e d:ℝ):Prop:=
  |fullScaledGradient1 k w x-e|≤1/24∧
  |fullScaledGradient2 k b w x-d|≤1/24∧
  |fullScaledGradient3 k b x-(e*d-β0/π)|≤1/24

theorem full_sign_pattern_separation (e d e0 d0:ℝ)(he:e=1∨e= -1)(hd:d=1∨d= -1)
    (he0:e0=1∨e0= -1)(hd0:d0=1∨d0= -1)(hNe:¬(e=e0∧d=d0)):
    e0*e+d0*d+(e0*d0)*(e*d)= -1:=by
  rcases he with rfl|rfl <;> rcases hd with rfl|rfl <;> rcases he0 with rfl|rfl <;>
    rcases hd0 with rfl|rfl <;> norm_num at hNe <;> norm_num

/-- At the genuine optimum all four patterns must occur. This uses a
true feasible first variation, not differentiability of the maximum. -/
theorem full_all_four_active {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (hM:0<fullM k b)(w:Fin m→ℝ)(t s U β0:ℝ)(hOpt:fullTwoRowOptimal k b w t s U)(hw:∀i,0<w i)
    (hβ:|β0|≤3*π/4)
    (hPattern:∀x:Fin m→ℝ,phaseCongruent (relationDot k x) t→phaseCongruent (relationDot b x) s→
      cosineWeight w x=U→∃e d:ℝ,(e=1∨e= -1)∧(d=1∨d= -1)∧fullContactPattern k b w x β0 e d):
    ∀e0 d0:ℝ,(e0=1∨e0= -1)→(d0=1∨d0= -1)→
      ∃x:Fin m→ℝ,phaseCongruent (relationDot k x) t∧phaseCongruent (relationDot b x) s∧cosineWeight w x=U∧
      fullContactPattern k b w x β0 e0 d0:=by
  intro e0 d0 he0 hd0
  let l:ℝ:=relationLength k
  let c:=cos (π/l)
  let h:=sin (π/l)
  let a:ℝ:= -l/h*e0
  let v:ℝ:= -1/(c*π)*d0
  let f:ℝ:= -1/(c*π)*(e0*d0)
  obtain ⟨x,hx,hb,hU,hDer⟩:=full_scaled_optimal_direction k b hl hk hM w t s U hOpt hw a v f
  obtain ⟨e,d,he,hd,hPat⟩:=hPattern x hx hb hU
  by_contra! hMiss
  have hNe:¬(e=e0∧d=d0):=by
    rintro ⟨rfl,rfl⟩
    exact hMiss x hx hb hU hPat
  have hW:=full_sign_pattern_separation e d e0 d0 he hd he0 hd0 hNe
  let G1:=fullScaledGradient1 k w x
  let G2:=fullScaledGradient2 k b w x
  let G3:=fullScaledGradient3 k b x
  have hD:0≤e0*G1+d0*G2+(e0*d0)*G3:=by
    have hEq:a*fullTauGradient k w x+v*fullVGradient k b w x+f*fullBetaGradient k b x=
      e0*G1+d0*G2+(e0*d0)*G3:=by unfold a v f G1 G2 G3 fullScaledGradient1 fullScaledGradient2 fullScaledGradient3 l c h;ring
    rwa[hEq] at hDer
  have heA:|e0|=1:=by rcases he0 with rfl|rfl <;> norm_num
  have hdA:|d0|=1:=by rcases hd0 with rfl|rfl <;> norm_num
  have h1:|e0*(G1-e)|≤1/24:=by rw[abs_mul,heA,one_mul];exact hPat.1
  have h2:|d0*(G2-d)|≤1/24:=by rw[abs_mul,hdA,one_mul];exact hPat.2.1
  have h3:|(e0*d0)*(G3-(e*d-β0/π))|≤1/24:=by rw[abs_mul,abs_mul,heA,hdA,one_mul,one_mul];exact hPat.2.2
  have h4:|(e0*d0)*(β0/π)|≤3/4:=by
    rw[abs_mul,abs_mul,heA,hdA,mul_one,one_mul,abs_div,abs_of_pos Real.pi_pos]
    exact (div_le_iff₀ Real.pi_pos).2 (by linarith)
  have hSum:e0*G1+d0*G2+(e0*d0)*G3=
    e0*e+d0*d+(e0*d0)*(e*d)+e0*(G1-e)+d0*(G2-d)+(e0*d0)*(G3-(e*d-β0/π))-(e0*d0)*(β0/π):=by ring
  rw[hSum,hW] at hD
  linarith[(abs_le.mp h1).2,(abs_le.mp h2).2,(abs_le.mp h3).2,(abs_le.mp h4).1]

end
end R533.Actual
