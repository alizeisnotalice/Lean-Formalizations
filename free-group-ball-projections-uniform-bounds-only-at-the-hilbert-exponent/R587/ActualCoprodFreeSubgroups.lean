module
public import R587.ActualGroupSupport
public import Mathlib.GroupTheory.CoprodI
@[expose] public section
noncomputable section
namespace R587
open Set Monoid.CoprodI

variable (M:ℕ→Type*)[∀i,Group (M i)][∀i,DecidableEq (M i)]

def coprodFactor (i:ℕ):Subgroup (Monoid.CoprodI M):=
  (⊤:Subgroup (M i)).map Monoid.CoprodI.of

theorem coprod_factor_decode (w:List (ℕ×Monoid.CoprodI M))
    (hw:∀x∈w,x.2∈coprodFactor M x.1∧x.2≠1):
    ∃v:List (Σi,M i),
      v.map Sigma.fst=w.map Prod.fst ∧
      v.map (fun a=>Monoid.CoprodI.of a.2)=w.map Prod.snd ∧
      ∀x∈v,x.2≠1:=by
  induction w with
  | nil=>exact ⟨[],rfl,rfl,by simp⟩
  | cons a w ih=>
    obtain ⟨v,hv₁,hv₂,hv₃⟩:=ih (fun x hx=>hw x (List.mem_cons_of_mem _ hx))
    obtain ⟨x,hx,hx'⟩:=(hw a (by simp)).1
    have hne:x≠1:=by
      intro h
      apply (hw a (by simp)).2
      rw [←hx',h,map_one]
    refine ⟨⟨a.1,x⟩::v,by simp [hv₁],by simp [hv₂,hx'],?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact hne
    · exact hv₃ b hb

theorem coprod_free_subgroups:GroupFreeSubgroups (coprodFactor M):=by
  intro w hn hw hc hprod
  obtain ⟨v,hv₁,hv₂,hv₃⟩:=coprod_factor_decode M w hw
  have hc':(v.map Sigma.fst).IsChain (·≠·):=by
    rw [hv₁]
    exact (List.isChain_map Prod.fst).mpr hc
  let V:Monoid.CoprodI.Word M:=⟨v,hv₃,(List.isChain_map Sigma.fst).mp hc'⟩
  have hp:V.prod=1:=by
    change (v.map (fun a=>Monoid.CoprodI.of a.2)).prod=1
    rwa [hv₂]
  have he:V=(Monoid.CoprodI.Word.empty:Monoid.CoprodI.Word M):=
    (Monoid.CoprodI.Word.equiv (M:=M)).symm.injective (hp.trans Monoid.CoprodI.Word.prod_empty.symm)
  have hv:v=[]:=congrArg Monoid.CoprodI.Word.toList he
  rw [hv,List.map_nil] at hv₁
  exact hn (List.map_eq_nil_iff.mp hv₁.symm)

theorem coprod_groupVN_free:
    FreeFamily (groupVNComplexTrace (Γ:=Monoid.CoprodI M)) (fun i=>groupSupportedAlgebra (coprodFactor M i)):=
  groupSupportedAlgebra_free (coprodFactor M) (coprod_free_subgroups M)

end R587
