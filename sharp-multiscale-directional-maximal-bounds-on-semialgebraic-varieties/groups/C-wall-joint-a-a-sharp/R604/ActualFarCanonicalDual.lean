module
public import R604.ActualFarBasisCoordinates

@[expose] public section
namespace R604
open Set
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

def farGramMap {n p:ℕ}(U:Fin p→Ambient n):(Fin p→ℝ)→ₗ[ℝ](Fin p→ℝ) where
  toFun a:=fun i=>⟪U i,farBasisLinearMap U a⟫_ℝ
  map_add' a b:=by ext i;simp [map_add,inner_add_right]
  map_smul' r a:=by ext i;simp [map_smul,real_inner_smul_right]

theorem farGramMap_injective {n p:ℕ}{U:Fin p→Ambient n}(hU:FarBasisIndependent U):
    Function.Injective (farGramMap U):=by
  intro a b hab
  have hz:farGramMap U (a-b)=0:=by rw [map_sub,hab,sub_self]
  let v:=farBasisLinearMap U (a-b)
  have hv:∀i,⟪U i,v⟫_ℝ=0:=fun i=>congrFun hz i
  have H:⟪v,v⟫_ℝ=0:=by
    change ⟪∑i:Fin p,(a-b) i • U i,v⟫_ℝ=0
    simp [sum_inner,real_inner_smul_left,hv]
  have hv0:v=0:=by simpa using H
  have H':a-b=0:=hU _ hv0 |> fun h=>funext h
  exact sub_eq_zero.mp H'

def FarCanonicalDual {n p:ℕ}(U:Fin p→Ambient n)(i:Fin p)(v:Ambient n):Prop:=
  (∃a:Fin p→ℝ,v=farBasisLinearMap U a)∧∀j:Fin p,⟪U j,v⟫_ℝ=if i=j then 1 else 0

/-- Unique dual vector lying in the actual span. Unlike an arbitrary
left inverse, these vectors can be selected by fixed polynomial
equalities in the real coordinates of the basis. -/
theorem far_canonical_dual_existsUnique {n p:ℕ}{U:Fin p→Ambient n}(hU:FarBasisIndependent U)(i:Fin p):
    ∃!v:Ambient n,FarCanonicalDual U i v:=by
  have hInj:=farGramMap_injective hU
  have hSurj:Function.Surjective (farGramMap U):=LinearMap.injective_iff_surjective.mp hInj
  obtain ⟨a,ha⟩:=hSurj (fun j=>if i=j then 1 else 0)
  refine ⟨farBasisLinearMap U a,⟨⟨a,rfl⟩,fun j=>congrFun ha j⟩,?_⟩
  intro v hv
  obtain ⟨⟨b,rfl⟩,hB⟩:=hv
  have hEq:b=a:=hInj (funext fun j=>(hB j).trans (congrFun ha j).symm)
  rw [hEq]

theorem far_canonical_dual_coordinate {n p:ℕ}{U:Fin p→Ambient n}{i:Fin p}{v:Ambient n}
    (hV:FarCanonicalDual U i v)(a:Fin p→ℝ):
    ⟪v,farBasisLinearMap U a⟫_ℝ=a i:=by
  change ⟪v,∑j:Fin p,a j • U j⟫_ℝ=a i
  simp only [inner_sum,real_inner_smul_right]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_comm,hV.2]
    simp
  · intro j hj hji
    rw [real_inner_comm,hV.2,if_neg hji.symm,mul_zero]
  · simp

end
end R604
