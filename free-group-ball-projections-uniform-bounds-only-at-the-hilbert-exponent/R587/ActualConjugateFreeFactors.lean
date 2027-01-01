module
public import R587.ActualConjugateFreeWords
public import R587.ActualCircleFactorOperator
@[expose] public section
noncomputable section
namespace R587
open Set
open scoped CStarAlgebra ComplexOrder

def circleConjugateSubgroup (i:ℕ):Subgroup (FreeGroup TargetLetter):=Subgroup.zpowers (circleConjugate i)

theorem circleConjugate_decode (w:List (ℕ×FreeGroup TargetLetter))
    (hw:∀x∈w,x.2∈circleConjugateSubgroup x.1∧x.2≠1):
    ∃v:List (ℕ×ℤ),v.map Prod.fst=w.map Prod.fst∧
      v.map (fun a=>circleConjugate a.1^a.2)=w.map Prod.snd∧∀a∈v,a.2≠0:=by
  induction w with
  | nil=>exact ⟨[],rfl,rfl,by simp⟩
  | cons a w ih=>
    obtain ⟨m,hm⟩:=Subgroup.mem_zpowers_iff.mp (hw a (by simp)).1
    obtain ⟨v,hv₁,hv₂,hv₃⟩:=ih (fun x hx=>hw x (List.mem_cons_of_mem _ hx))
    have hm₀:m≠0:=by intro h;apply (hw a (by simp)).2;rw [←hm,h,zpow_zero]
    refine ⟨(a.1,m)::v,by simp [hv₁],by simp [hv₂,hm],?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hm₀
    · exact hv₃ x hx

theorem circleConjugateSubgroups_free:GroupFreeSubgroups circleConjugateSubgroup:=by
  intro w hn hw hc
  obtain ⟨v,hv₁,hv₂,hv₃⟩:=circleConjugate_decode w hw
  have hne:v≠[]:=by intro h;rw [h,List.map_nil] at hv₁;exact hn (List.map_eq_nil_iff.mp hv₁.symm)
  have hchain:(v.map Prod.fst).IsChain (·≠·):=by rw [hv₁];exact (List.isChain_map Prod.fst).mpr hc
  have H:=circleConjugate_product_nonidentity v hne hv₃ ((List.isChain_map Prod.fst).mp hchain)
  rwa [hv₂] at H

theorem circleConjugate_free :
    FreeFamily (groupVNComplexTrace (Γ:=FreeGroup TargetLetter))
      (fun i=>groupSupportedAlgebra (circleConjugateSubgroup i)):=
  groupSupportedAlgebra_free circleConjugateSubgroup circleConjugateSubgroups_free

theorem circleConjugate_haar (i:ℕ):
    TracialHaarUnitary (groupVNComplexTrace (Γ:=FreeGroup TargetLetter)) (groupLeftUnitary (circleConjugate i)):=by
  apply groupLeftUnitary_haar
  intro m hm
  have H:=circleConjugate_product_nonidentity [(i,m)] (by simp) (by simpa using hm) (by simp)
  simpa using H

theorem actualCircleConjugateFactor_mem (i:ℕ)(δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    actualCircleFactor (groupLeftUnitary (circleConjugate i)) δ s hδ hδ1∈
      groupSupportedAlgebra (circleConjugateSubgroup i):=
  unitaryCircleCFC_mem_supported _ _ (groupLeftUnitary_mem_supported (Subgroup.mem_zpowers _)) _

theorem actualCircleConjugateFactor_mean (i:ℕ)(δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    (groupVNRealTrace (Γ:=FreeGroup TargetLetter))
      (actualCircleFactor (groupLeftUnitary (circleConjugate i)) δ s hδ hδ1*
       star (actualCircleFactor (groupLeftUnitary (circleConjugate i)) δ s hδ hδ1))=1:=
  actualCircleFactor_mean _ _ (circleConjugate_haar i) δ s hδ hδ1

theorem actualCircleConjugateFactor_variance (i:ℕ)(δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    (groupVNRealTrace (Γ:=FreeGroup TargetLetter))
      ((actualCircleFactor (groupLeftUnitary (circleConjugate i)) δ s hδ hδ1*
       star (actualCircleFactor (groupLeftUnitary (circleConjugate i)) δ s hδ hδ1)-1)^2)=
      circleWaveVariance δ s hδ hδ1:=
  actualCircleFactor_variance _ _ (circleConjugate_haar i) δ s hδ hδ1

end R587
