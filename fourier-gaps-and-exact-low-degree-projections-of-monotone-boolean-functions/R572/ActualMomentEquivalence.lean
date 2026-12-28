module
public import R572.ActualFractionalMany
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem walsh_monomial_expansion {n:ℕ} (S:Finset (Fin n)) (x:Cube n) :
    walsh S x=∑ T∈S.powerset,(2:ℝ)^T.card*(-1:ℝ)^(S\T).card*monomial T x := by
  unfold walsh sigma
  have he:(fun i:Fin n=>2*boolVal (x i)-1)=fun i=>2*boolVal (x i)+(-1) := by funext i;ring
  rw [he,Finset.prod_add]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_const]
  unfold monomial;ring

theorem coeff_from_moments {n d:ℕ} {f g:Cube n→ℝ}
    (h:∀ S:Finset (Fin n),S.card≤d→moment f S=moment g S)
    {S:Finset (Fin n)} (hS:S.card≤d) : coeff f S=coeff g S := by
  have he (F:Cube n→ℝ):coeff F S=
      ∑ T∈S.powerset,((2:ℝ)^T.card*(-1:ℝ)^(S\T).card)*(moment F T/(2:ℝ)^n) := by
    unfold coeff
    simp_rw [walsh_monomial_expansion,Finset.mul_sum,mean_sum]
    apply Finset.sum_congr rfl
    intro T hT
    have h1:(fun x=>F x*((2:ℝ)^T.card*(-1:ℝ)^(S\T).card*monomial T x))=
       fun x=>((2:ℝ)^T.card*(-1:ℝ)^(S\T).card)*(F x*monomial T x) := by funext x;ring
    rw [h1,mean_smul]
    rfl
  rw [he f,he g]
  apply Finset.sum_congr rfl
  intro T hT
  rw [h T ((Finset.card_le_card (Finset.mem_powerset.mp hT)).trans hS)]

theorem project_eq_of_moments {n d:ℕ} {f g:Cube n→ℝ}
    (h:∀ S:Finset (Fin n),S.card≤d→moment f S=moment g S) :
    project d f=project d g := by
  apply coeff_unique
  intro S
  rw [coeff_project,coeff_project]
  by_cases hS:S.card≤d
  · simp only [if_pos hS];exact coeff_from_moments h hS
  · simp [hS]

theorem integerMoments_of_projection {n d:ℕ} {f Q:Cube n→ℝ} (h:project d f=Q)
    (hQ:integerMoments d Q) : integerMoments d f := by
  intro S hS
  obtain ⟨z,hz⟩:=hQ S hS
  rw [←h,project_moment _ _ hS] at hz
  exact ⟨z,hz⟩

theorem fractional_many_integer_realization {n d:ℕ} {Q:Cube n→ℝ} (hQ:degreeLE d Q)
    (hint:integerMoments d Q) {P A1 A2:Finset (Cube n)} {p:Cube n→Bool}
    (hReserve:reserveProperty d P p) (hA2:isAntichain A2) (hIncomp:incomparableFamilies A2 P)
    (hDisj:Disjoint A1 A2) (hDisjP:Disjoint A1 P) {G:Finset (Cube n→Bool)}
    (hOutside:∀ω∈G,∀x∉A1,ω x=false)
    (hF:∀ω∈G,Nonempty (FractionalCompletion (d:=d) P p Q A1 A2 ω)) :
    G.card≤realizationCount d Q := by
  have hExist (ω:↥G):∃ f:BoolFunction n,Monotone f ∧ project d (boolReal f)=Q ∧ ∀x∈A1,f x=ω.val x := by
    obtain ⟨D⟩:=hF ω.val ω.property
    obtain ⟨f,hMon,hFix,hMom⟩:=hReserve.2.2 A2 D.F hA2 hIncomp D.monotone D.range D.preset D.lower D.upper D.boolean_outside D.fillable
      (integerMoments_of_projection D.projection hint)
    refine ⟨f,hMon,(project_eq_of_moments hMom).trans D.projection,?_⟩
    intro x hx
    have hx':x∉A2∪P:=fun h=>(Finset.mem_union.mp h).elim (fun h=>Finset.disjoint_left.mp hDisj hx h) (fun h=>Finset.disjoint_left.mp hDisjP hx h)
    have he:=hFix x hx'
    rw [D.fixed x hx] at he
    change boolVal (f x)=boolVal (ω.val x) at he
    cases hf:f x <;> cases hw:ω.val x <;> simp [hf,hw,boolVal] at he ⊢
  choose f hf using hExist
  let F (ω:↥G):{f:BoolFunction n // Monotone f∧project d (boolReal f)=Q}:=⟨f ω,(hf ω).1,(hf ω).2.1⟩
  have hInj:Function.Injective F := by
    intro ω ω' he
    apply Subtype.ext
    funext x
    by_cases hx:x∈A1
    · have hEq:f ω=f ω':=congrArg Subtype.val he
      rw [←(hf ω).2.2 x hx,hEq,(hf ω').2.2 x hx]
    · rw [hOutside ω.val ω.property x hx,hOutside ω'.val ω'.property x hx]
  unfold realizationCount
  rw [←Fintype.card_coe G,←Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective F hInj

end R572
