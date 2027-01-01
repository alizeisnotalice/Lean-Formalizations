module
public import R604.ActualAffineInverseUniqueSyntax

@[expose] public section
namespace R604
open Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadInverseBase {n:ℕ}(P:Ambient (n+3)):Ambient n:=WithLp.toLp 2 (fun i=>P (Fin.castAdd 3 i))

def cadInverseParam {n:ℕ}(P:Ambient (n+3))(i:Fin 3):ℝ:=P (Fin.natAdd n i)

theorem cadInverseBase_exact {n:ℕ}(y:Ambient n)(v:Fin 3→ℝ):cadInverseBase (cadTuplePoint y v)=y:=by ext i;exact cadTuplePoint_base y v i

theorem cadInverseParam_exact {n:ℕ}(y:Ambient n)(v:Fin 3→ℝ)(i:Fin 3):cadInverseParam (cadTuplePoint y v) i=v i:=cadTuplePoint_suffix y v i

theorem cadInverseTuple_nest {n:ℕ}(y:Ambient n)(α β b z h:ℝ):
    cadTuplePoint (cadTuplePoint y ![α,β,b]) ![z,h]=cadTuplePoint y ![α,β,b,z,h]:=by
  rw [cadTuplePoint_scalarGraph]
  have H:scalarGraphPoint z h=concatAmbient (scalarPoint z) (scalarPoint h):=by ext i;fin_cases i <;> rfl
  rw [H,←concatAmbient_assoc_last,cadTuplePoint_append,cadTuplePoint_append]
  congr 1
  funext i;fin_cases i <;> rfl

def cadUniqueInverseDomain {n:ℕ}(V:Set (Ambient n))(S:Ambient n→Set ℝ)(g:Ambient n→ℝ→ℝ)(P:Ambient (n+3)):Set ℝ:=
  {z|cadInverseBase P∈V∧∃!t:ℝ,t∈S (cadInverseBase P)∧t∈Ioo (cadInverseParam P 0) (cadInverseParam P 1)∧g (cadInverseBase P) t=z}

def cadUniqueInverse {n:ℕ}(V:Set (Ambient n))(S:Ambient n→Set ℝ)(g:Ambient n→ℝ→ℝ)(P:Ambient (n+3))(z:ℝ):ℝ:=
  if h:z∈cadUniqueInverseDomain V S g P then Classical.choose ((show ∃!t:ℝ,t∈S (cadInverseBase P)∧t∈Ioo (cadInverseParam P 0) (cadInverseParam P 1)∧g (cadInverseBase P) t=z from h.2).exists) else 0

theorem cadUniqueInverse_spec {n:ℕ}(V:Set (Ambient n))(S:Ambient n→Set ℝ)(g:Ambient n→ℝ→ℝ)(P:Ambient (n+3))(z:ℝ)
    (hz:z∈cadUniqueInverseDomain V S g P):
    cadUniqueInverse V S g P z∈S (cadInverseBase P)∧cadUniqueInverse V S g P z∈Ioo (cadInverseParam P 0) (cadInverseParam P 1)∧g (cadInverseBase P) (cadUniqueInverse V S g P z)=z:=by
  unfold cadUniqueInverse
  rw [dif_pos hz]
  have H:∃t:ℝ,t∈S (cadInverseBase P)∧t∈Ioo (cadInverseParam P 0) (cadInverseParam P 1)∧g (cadInverseBase P) t=z:=hz.2.exists
  exact Classical.choose_spec H

theorem cadUniqueInverse_eq {n:ℕ}(V:Set (Ambient n))(S:Ambient n→Set ℝ)(g:Ambient n→ℝ→ℝ)(P:Ambient (n+3))(z t:ℝ)
    (hz:z∈cadUniqueInverseDomain V S g P)(ht:t∈S (cadInverseBase P)∧t∈Ioo (cadInverseParam P 0) (cadInverseParam P 1)∧g (cadInverseBase P) t=z):
    cadUniqueInverse V S g P z=t:=by
  obtain ⟨w,hw,huniq⟩:=hz.2
  exact (huniq _ (cadUniqueInverse_spec V S g P z hz)).trans (huniq _ ht).symm

def cadAffineInverseFunction {n:ℕ}(V:Set (Ambient n))(S:Ambient n→Set ℝ)(g:Ambient n→ℝ→ℝ)(σ:ℝ)(P:Ambient (n+3))(z:ℝ):ℝ:=
  σ*cadUniqueInverse V S g P z+cadInverseParam P 2

theorem actual_affine_inverse_graph_semialgebraic {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)
    {V:Set (Ambient n)}{S:Ambient n→Set ℝ}{g:Ambient n→ℝ→ℝ}(ha:A.denotation=parameterizedScalarGraphOn V S g)
    (σ:ℝ)(hσ:σ^2=1):
    SemialgebraicComplexity (cadAffineInverseGraphBudget n D)
      (parameterizedScalarGraphOn (Set.univ:Set (Ambient (n+3))) (cadUniqueInverseDomain V S g) (cadAffineInverseFunction V S g σ)):=by
  let B:=cadAffineInverseGraphFormula A hS hD σ
  have hB:=cadAffineInverseGraphFormula_bound A hS hD σ
  refine ⟨B,hB.1,hB.2,?_⟩
  ext x
  obtain ⟨P,v,rfl⟩:=cadTuplePoint_surj (n:=n+3) (k:=2) x
  obtain ⟨y,w,rfl⟩:=cadTuplePoint_surj (n:=n) (k:=3) P
  have hw:w=![w 0,w 1,w 2]:=by funext i;fin_cases i <;> rfl
  have hv:v=![v 0,v 1]:=by funext i;fin_cases i <;> rfl
  conv_lhs=>rw [hw,hv]
  conv_rhs=>rw [hw,hv]
  let α:=w 0
  let β:=w 1
  let b:=w 2
  let z:=v 0
  let h:=v 1
  let P:=cadTuplePoint y ![α,β,b]
  change B.holds (cadTuplePoint P ![z,h])↔cadTuplePoint P ![z,h]∈_
  rw [parameterizedScalarGraphOn_tuple_exact]
  simp only [Set.mem_univ,true_and]
  conv_lhs=>rw [show P=cadTuplePoint y ![α,β,b] from rfl,cadInverseTuple_nest]
  unfold B
  rw [cadAffineInverseGraphFormula_exact]
  have hA:∀t:ℝ,A.holds (cadTuplePoint y ![t,z])↔y∈V∧t∈S y∧g y t=z:=by
    intro t
    change cadTuplePoint y ![t,z]∈A.denotation↔_
    rw [ha]
    rw [parameterizedScalarGraphOn_tuple_exact]
    constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨h1,h2,h3.symm⟩
  have hBase:cadInverseBase P=y:=cadInverseBase_exact _ _
  have hα:cadInverseParam P 0=α:=cadInverseParam_exact _ _ _
  have hβ:cadInverseParam P 1=β:=cadInverseParam_exact _ _ _
  have hb:cadInverseParam P 2=b:=cadInverseParam_exact _ _ _
  constructor
  · rintro ⟨⟨hA0,ha0,hb0⟩,hUniq⟩
    obtain ⟨hy,ht,hG⟩:=(hA _).mp hA0
    have hz:z∈cadUniqueInverseDomain V S g P:=by
      change cadInverseBase P∈V∧∃!t:ℝ,t∈S (cadInverseBase P)∧t∈Ioo (cadInverseParam P 0) (cadInverseParam P 1)∧g (cadInverseBase P) t=z
      rw [hBase,hα,hβ]
      refine ⟨hy,σ*(h-b),⟨ht,⟨ha0,hb0⟩,hG⟩,?_⟩
      intro t ht
      exact hUniq t ⟨(hA t).mpr ⟨hy,ht.1,ht.2.2⟩,ht.2.1.1,ht.2.1.2⟩
    refine ⟨hz,?_⟩
    have hEq:cadUniqueInverse V S g P z=σ*(h-b):=by
      apply cadUniqueInverse_eq V S g P z _ hz
      rw [hBase,hα,hβ]
      exact ⟨ht,⟨ha0,hb0⟩,hG⟩
    unfold cadAffineInverseFunction
    rw [hEq,hb]
    rw [←mul_assoc,←pow_two,hσ,one_mul,sub_add_cancel]
  · rintro ⟨hz,hh⟩
    have H:=cadUniqueInverse_spec V S g P z hz
    have hy:cadInverseBase P∈V:=hz.1
    rw [hBase] at hy
    let t:=cadUniqueInverse V S g P z
    have tEq:t=σ*(h-b):=by
      unfold cadAffineInverseFunction at hh
      change h=σ*t+cadInverseParam P 2 at hh
      rw [hb] at hh
      rw [hh]
      have h2:σ*σ=1:=by simpa [pow_two] using hσ
      rw [add_sub_cancel_right,←mul_assoc,h2,one_mul]
    rw [hBase,hα,hβ] at H
    change t∈S y∧t∈Ioo α β∧g y t=z at H
    rw [tEq] at H
    refine ⟨⟨(hA _).mpr ⟨hy,H.1,H.2.2⟩,H.2.1.1,H.2.1.2⟩,?_⟩
    intro t' ht'
    have hA':=(hA t').mp ht'.1
    have H':cadUniqueInverse V S g P z=t':=by
      apply cadUniqueInverse_eq V S g P z _ hz
      rw [hBase,hα,hβ]
      exact ⟨hA'.2.1,⟨ht'.2.1,ht'.2.2⟩,hA'.2.2⟩
    exact H'.symm.trans tEq

end
end R604
