module
public import R572.ActualIntegerSwitchAlgebra
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem exists_switch_embedding {n:ℕ} (S:Finset (Fin n)) (h:3*S.card≤n) :
    ∃e:Fin S.card×Fin 3 ↪ Fin n,switchPrimary e=S := by
  let p:=S.equivFin.symm
  have hCap:Fintype.card (Fin S.card×Bool)≤ Fintype.card (↥(Sᶜ)) := by
    simp [Finset.card_compl]
    have hS:S.card≤n:=by omega
    omega
  obtain ⟨q⟩:=Function.Embedding.nonempty_of_card_le hCap
  let f:(Fin S.card×Fin 3)→Fin n:=fun ij=>if ij.2=0 then (p ij.1).val else
      (q (ij.1,ij.2=1)).val
  have hp (i:Fin S.card) : f (i,0)∈S := by unfold f;simp
  have hq (i:Fin S.card) {j:Fin 3} (hj:j≠0) : f (i,j)∉S := by
    unfold f
    rw [if_neg hj]
    exact (Finset.mem_compl.mp (q (i,j=1)).property)
  have hInj:Function.Injective f := by
    intro a b he
    rcases a with ⟨i,j⟩
    rcases b with ⟨i',j'⟩
    by_cases hj:j=0 <;> by_cases hj':j'=0
    · subst j j'
      have hI:p i=p i':=Subtype.ext (by simpa [f] using he)
      congr 1
      exact p.injective hI
    · subst j
      exact False.elim (hq i' hj' (he ▸ hp i))
    · subst j'
      exact False.elim (hq i hj (he.symm ▸ hp i'))
    · have hQ:q (i,j=1)=q (i',j'=1):=Subtype.ext (by simpa only [f,if_neg hj,if_neg hj'] using he)
      have hPairs:=q.injective hQ
      have hi:i=i':=congrArg Prod.fst hPairs
      have hjj:j=1↔j'=1 := by
        have hh:=congrArg Prod.snd hPairs
        by_cases H:j=1 <;> by_cases H':j'=1 <;> simp_all
      have hJ:j=j' := by
        fin_cases j <;> fin_cases j' <;> simp_all
      exact Prod.ext hi hJ
  let e:Fin S.card×Fin 3 ↪ Fin n:=⟨f,hInj⟩
  refine ⟨e,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
    exact hp i
  · intro hx
    let i:=p.symm ⟨x,hx⟩
    apply Finset.mem_image.mpr
    refine ⟨i,Finset.mem_univ _,?_⟩
    change f (i,0)=x
    unfold f i
    simp

end R572
