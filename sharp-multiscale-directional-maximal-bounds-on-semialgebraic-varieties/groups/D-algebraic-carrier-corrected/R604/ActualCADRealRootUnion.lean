module
public import R604.ActualCADJointRealRootLocal

@[expose] public section
namespace R604
open Polynomial Set Filter
open scoped Classical Topology
noncomputable section

def cadSpecializedRealPolynomial {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)
    (i:CADDerivativeIndex s D)(x:Ambient n):ℝ[X]:=
  parameterPolynomialSpecialize (cadProjectedDerivative F i) x

def cadRealRootUnion {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(x:Ambient n):Finset ℝ:=
  Finset.univ.biUnion (fun i:CADDerivativeIndex s D=>(cadSpecializedRealPolynomial F i x).roots.toFinset)

theorem cadRealRootUnion_card {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)(x:Ambient n):
    (cadRealRootUnion (D:=D) F x).card≤s*(D+1)*D:=by
  unfold cadRealRootUnion
  apply Finset.card_biUnion_le.trans
  calc
    _≤∑ _ :CADDerivativeIndex s D,D:=by
      apply Finset.sum_le_sum
      intro i _
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
        (cadProjectedDerivative_specialized_natDegree F hF i x))
    _=s*(D+1)*D:=by simp [Fintype.card_prod]

theorem real_root_mem_roster {d:ℕ}(p:ℝ[X])(hp:p≠0)(u:Fin d→ℂ)
    (hu:ComplexRootRoster (p.map (algebraMap ℝ ℂ)) u)(r:ℝ):
    r∈p.roots.toFinset↔∃k,u k=(r:ℂ):=by
  have hp0:(p.map (algebraMap ℝ ℂ))≠0:=(Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hp
  rw [←rosterMultiset_mem u (r:ℂ)]
  unfold rosterMultiset
  rw [←complexRootRoster_roots hu hp0,Multiset.mem_toFinset,
    Polynomial.mem_roots hp,Polynomial.mem_roots hp0]
  simp only [Polynomial.IsRoot.def,←show algebraMap ℝ ℂ r=(r:ℂ) from rfl,
    Polynomial.eval_map_apply,map_eq_zero]

theorem cadRootUnion_exhaustion {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(x y:Ambient n)
    (h0:∀i:CADDerivativeIndex s D,
      cadSpecializedRealPolynomial F i x=0↔cadSpecializedRealPolynomial F i y=0)
    (u:(i:CADNonzeroDerivative (D:=D) F x)→
       Fin ((cadSpecializedComplexPolynomial F i.val x).natDegree)→ℂ)
    (hu:∀i,ComplexRootRoster (cadSpecializedComplexPolynomial F i.val y) (u i))(r:ℝ):
    r∈cadRealRootUnion (D:=D) F y↔∃i k,u i k=(r:ℂ):=by
  constructor
  · intro hr
    obtain ⟨i,_,hr⟩:=Finset.mem_biUnion.mp hr
    have hp:cadSpecializedRealPolynomial F i y≠0:=fun H=>by simp [H] at hr
    have hpx:cadSpecializedRealPolynomial F i x≠0:=fun H=>hp ((h0 i).mp H)
    let j:CADNonzeroDerivative (D:=D) F x:=⟨i,hpx⟩
    obtain ⟨k,hk⟩:=(real_root_mem_roster _ hp (u j) (hu j) r).mp hr
    exact ⟨j,k,hk⟩
  · rintro ⟨i,k,hk⟩
    have hp:cadSpecializedRealPolynomial F i.val y≠0:=
      fun H=>i.property ((h0 i.val).mpr H)
    exact Finset.mem_biUnion.mpr ⟨i.val,Finset.mem_univ _,
      (real_root_mem_roster _ hp (u i) (hu i) r).mpr ⟨k,hk⟩⟩

end
end R604
