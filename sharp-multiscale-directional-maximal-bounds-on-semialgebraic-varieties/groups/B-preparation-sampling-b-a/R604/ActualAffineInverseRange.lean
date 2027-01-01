module
public import R604.ActualAffineInverseGoodInterval

@[expose] public section
namespace R604
open Set Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadAffineInverseRangeFormula {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)(σ:ℝ):SAExpr (n+4):=
  cadExistsFormula (cadAffineInverseGraphFormula A hS hD σ) (cadAffineInverseGraphFormula_bound A hS hD σ).1 (cadAffineInverseGraphFormula_bound A hS hD σ).2

theorem cadAffineInverseRangeFormula_bound {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)(σ:ℝ):
    (cadAffineInverseRangeFormula A hS hD σ).size≤cadQEBudget (n+4) (cadAffineInverseGraphBudget n D)∧
    (cadAffineInverseRangeFormula A hS hD σ).degree≤cadQEBudget (n+4) (cadAffineInverseGraphBudget n D):=cadExistsFormula_bound _ _ _

theorem cadAffineInverseRangeFormula_exact {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)
    {V:Set (Ambient n)}{S:Ambient n→Set ℝ}{g:Ambient n→ℝ→ℝ}(ha:A.denotation=parameterizedScalarGraphOn V S g)
    (σ:ℝ)(hσ:σ^2=1)(y:Ambient n)(a c b z:ℝ):
    (cadAffineInverseRangeFormula A hS hD σ).holds (concatAmbient (cadTuplePoint y ![a,c,b]) (scalarPoint z))↔
      z∈cadUniqueInverseDomain V S g (cadTuplePoint y ![a,c,b]):=by
  let P:=cadTuplePoint y ![a,c,b]
  let Q:=cadAffineInverseGraphFormula A hS hD σ
  have hQ:=actual_affine_inverse_graph_semialgebraic A hS hD ha σ hσ
  -- The preceding existence theorem uses exactly Q, as shown by its
  -- tuple characterization; repeat the short numerical uniqueness proof
  -- directly to preserve the particular formula selected here.
  unfold cadAffineInverseRangeFormula
  rw [cadExistsFormula_exact]
  have hNest:∀h:ℝ,concatAmbient (concatAmbient P (scalarPoint z)) (scalarPoint h)=cadTuplePoint y ![a,c,b,z,h]:=by
    intro h
    rw [show P=cadTuplePoint y ![a,c,b] from rfl,cadTuplePoint_append,cadTuplePoint_append]
    congr 1;funext i;fin_cases i <;> rfl
  have hA:∀t:ℝ,A.holds (cadTuplePoint y ![t,z])↔y∈V∧t∈S y∧g y t=z:=by
    intro t
    change cadTuplePoint y ![t,z]∈A.denotation↔_
    rw [ha,parameterizedScalarGraphOn_tuple_exact]
    constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨h1,h2,h3.symm⟩
  have hBase:cadInverseBase P=y:=cadInverseBase_exact _ _
  have hα:cadInverseParam P 0=a:=cadInverseParam_exact _ _ _
  have hβ:cadInverseParam P 1=c:=cadInverseParam_exact _ _ _
  constructor
  · rintro ⟨h,hh⟩
    rw [hNest,cadAffineInverseGraphFormula_exact] at hh
    obtain ⟨⟨h0,ha0,hc0⟩,hUniq⟩:=hh
    obtain ⟨hy,ht,hG⟩:=(hA _).mp h0
    change cadInverseBase P∈V∧∃!t:ℝ,t∈S (cadInverseBase P)∧t∈Ioo (cadInverseParam P 0) (cadInverseParam P 1)∧g (cadInverseBase P) t=z
    rw [hBase,hα,hβ]
    refine ⟨hy,σ*(h-b),⟨ht,⟨ha0,hc0⟩,hG⟩,?_⟩
    intro t ht'
    exact hUniq t ⟨(hA _).mpr ⟨hy,ht'.1,ht'.2.2⟩,ht'.2.1.1,ht'.2.1.2⟩
  · intro hz
    change cadInverseBase P∈V∧∃!t:ℝ,t∈S (cadInverseBase P)∧t∈Ioo (cadInverseParam P 0) (cadInverseParam P 1)∧g (cadInverseBase P) t=z at hz
    rw [hBase,hα,hβ] at hz
    obtain ⟨hy,t,ht,hUniq⟩:=hz
    refine ⟨σ*t+b,?_⟩
    rw [hNest,cadAffineInverseGraphFormula_exact]
    have he:σ*(σ*t+b-b)=t:=by rw [add_sub_cancel_right,←mul_assoc,←pow_two,hσ,one_mul]
    rw [he]
    refine ⟨⟨(hA _).mpr ⟨hy,ht.1,ht.2.2⟩,ht.2.1.1,ht.2.1.2⟩,?_⟩
    intro s hs
    exact hUniq s ⟨((hA _).mp hs.1).2.1,⟨hs.2.1,hs.2.2⟩,((hA _).mp hs.1).2.2⟩

end
end R604
