module
public import R533.ActualCirclePhases
public import Mathlib.Data.Int.GCD

@[expose] public section
namespace R533.Actual
open Real Finset
open scoped BigOperators
noncomputable section

def tripleTuple (A B:ℤ):Fin 3→ℤ:=![0,A,B]
def tripleRelation (A B:ℤ):Fin 3→ℤ:=![B-A,-B,A]

theorem triple_relation_dot (A B:ℤ)(x:Fin 3→ℝ):
    relationDot (tripleRelation A B) x=(B-A:ℝ)*x 0-(B:ℝ)*x 1+(A:ℝ)*x 2:=by
  simp[relationDot,tripleRelation,Fin.sum_univ_three,sub_eq_add_neg,Int.cast_sub]

/-- Actual Bezout lift of phases for a coprime normalized three-point set.
Both common phase and translation are produced, not assumed. -/
theorem triple_orbit_iff (A B:ℤ)(hcop:Int.gcd A B=1)(φ x:Fin 3→ℝ):
    phaseOrbit (tripleTuple A B) φ x↔phaseCongruent
      (relationDot (tripleRelation A B) x) (relationDot (tripleRelation A B) φ):=by
  constructor
  · rintro ⟨s,t,h⟩
    obtain ⟨r0,h0⟩:=h 0
    obtain ⟨r1,h1⟩:=h 1
    obtain ⟨r2,h2⟩:=h 2
    simp[tripleTuple] at h0 h1 h2
    refine ⟨(B-A)*r0-B*r1+A*r2,?_⟩
    rw[triple_relation_dot,triple_relation_dot]
    push_cast
    linear_combination ((B:ℝ)-A)*h0-(B:ℝ)*h1+(A:ℝ)*h2
  · rintro ⟨r,hr⟩
    rw[triple_relation_dot,triple_relation_dot] at hr
    let U:ℤ:=Int.gcdA A B
    let V:ℤ:=Int.gcdB A B
    have hbezI:A*U+B*V=1:=by
      exact (Int.gcd_eq_gcd_ab A B).symm.trans (by rw[hcop]; norm_num)
    have hbez:(A:ℝ)*(U:ℝ)+(B:ℝ)*(V:ℝ)=1:=by exact_mod_cast hbezI
    let s:=x 0-φ 0
    let d1:=x 1-φ 1-s
    let d2:=x 2-φ 2-s
    let t:=(U:ℝ)*d1+(V:ℝ)*d2
    have hrel:(A:ℝ)*d2-(B:ℝ)*d1=(r:ℝ)*(2*π):=by
      dsimp[d1,d2,s]
      linear_combination hr
    have h1:d1=(A:ℝ)*t-(V:ℝ)*(r:ℝ)*(2*π):=by
      dsimp[t]
      linear_combination -d1*hbez-(V:ℝ)*hrel
    have h2:d2=(B:ℝ)*t+(U:ℝ)*(r:ℝ)*(2*π):=by
      dsimp[t]
      linear_combination -d2*hbez+(U:ℝ)*hrel
    refine ⟨s,t,fun i=>?_⟩
    fin_cases i
    · refine ⟨0,?_⟩
      simp[tripleTuple,s]
    · refine ⟨-V*r,?_⟩
      simp[tripleTuple]
      push_cast
      dsimp[d1] at h1
      linarith
    · refine ⟨U*r,?_⟩
      simp[tripleTuple]
      push_cast
      dsimp[d2] at h2
      linarith

theorem triple_relation_length {A B:ℤ}(hA:0<A)(hAB:A<B):
    relationLength (tripleRelation A B)=2*B.natAbs:=by
  unfold relationLength
  simp[tripleRelation,Fin.sum_univ_three]
  omega

theorem triple_tuple_injective {A B:ℤ}(hA:0<A)(hAB:A<B):
    Function.Injective (tripleTuple A B):=by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp[tripleTuple] at h ⊢ <;> omega
end
end R533.Actual
