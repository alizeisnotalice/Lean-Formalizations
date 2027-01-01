module
public import R604.ActualMixedCurveCutRoster

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section
universe u

theorem actual_component_bound_localCutImage {X:Type u}[TopologicalSpace X]
    (T:Finset ℝ)(S:Set ℝ)(F:ℝ→X)
    (hSame:∀x∈S,∀y∈S,x≤y→cutLabel T x=cutLabel T y→Icc x y⊆S∧ContinuousOn F (Icc x y)):
    Finite (actualTopologicalComponents (F '' S))∧
      Nat.card (actualTopologicalComponents (F '' S))≤2*(T.card+1):=by
  classical
  let C:=actualTopologicalComponents (F '' S)
  have hRep:∀K:C,∃x∈S,K.val=connectedComponentIn (F '' S) (F x):=by
    intro K
    obtain ⟨z,hz,hEq⟩:=K.property
    obtain ⟨x,hx,rfl⟩:=hz
    exact ⟨x,hx,hEq⟩
  choose rep hr heq using hRep
  let f:C→Fin (T.card+1)×Bool:=fun K=>cutLabel T (rep K)
  have hComp:∀x∈S,∀y∈S,x≤y→cutLabel T x=cutLabel T y→
      connectedComponentIn (F '' S) (F x)=connectedComponentIn (F '' S) (F y):=by
    intro x hx y hy hxy hL
    have hSub:=hSame x hx y hy hxy hL
    have hConn:IsPreconnected (F '' Icc x y):=
      isPreconnected_Icc.image F hSub.2
    have hIm:F '' Icc x y⊆F '' S:=image_mono hSub.1
    have hC:=hConn.subset_connectedComponentIn
      (show F x∈F '' Icc x y from ⟨x,⟨le_rfl,hxy⟩,rfl⟩) hIm
    exact connectedComponentIn_eq (hC ⟨y,⟨hxy,le_rfl⟩,rfl⟩)
  have hf:Function.Injective f:=by
    intro K K' h
    apply Subtype.ext
    rw [heq K,heq K']
    rcases le_total (rep K) (rep K') with hxy|hyx
    · exact hComp _ (hr K) _ (hr K') hxy h
    · exact (hComp _ (hr K') _ (hr K) hyx h.symm).symm
  have :Finite C:=Finite.of_injective f hf
  refine ⟨inferInstance,?_⟩
  have H:=Nat.card_le_card_of_injective f hf
  simp only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at H
  simpa [Nat.mul_comm] using H

end
end R604
