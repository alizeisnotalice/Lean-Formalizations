module
public import R572.ActualIntegerBatch
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def integerResidual {n d:ℕ} (D:ReserveSystem n d) (U:Finset (ReserveOperation n d))
    (e:Finset (Fin n)→ℤ) (T:Finset (Fin n)):ℤ :=
  e T-∑ op∈U,D.operationInt op T

theorem integerResidual_union {n d:ℕ} (D:ReserveSystem n d) {U V:Finset (ReserveOperation n d)}
    (hUV:Disjoint U V) (e:Finset (Fin n)→ℤ) (T:Finset (Fin n)):
    integerResidual D (U∪V) e T=integerResidual D U e T-∑ op∈V,D.operationInt op T := by
  unfold integerResidual
  rw [Finset.sum_union hUV];ring

theorem integerCorrection_stage {n d:ℕ} (D:ReserveSystem n d) (e:Finset (Fin n)→ℤ)
    (hE:∀T:Finset (Fin n),T.card≤d→(e T).natAbs≤(lowIndex n d).card) :
    ∀k:ℕ,k≤d+1→∃ U:Finset (ReserveOperation n d),
      (∀op∈U,reserveDegree op<k) ∧
      (∀T:Finset (Fin n),T.card<k→integerResidual D U e T=0) ∧
      (∀T:Finset (Fin n),T.card≤d→(integerResidual D U e T).natAbs≤reserveBudget n d k) := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨∅,by simp,by simp,?_⟩
    intro T hT
    simpa [integerResidual,reserveBudget] using hE T hT
  | succ k ih =>
    intro hk
    have hkd:k≤d:=by omega
    obtain ⟨U,hU,hExact,hOld⟩:=ih (by omega)
    let r:=integerResidual D U e
    let V:=integerBatch (d:=d) k r
    have hV (op:ReserveOperation n d) (hop:op∈V):reserveDegree op=k:=integerBatch_degree r op hop
    have hDisj:Disjoint U V:=Finset.disjoint_left.mpr (fun op hu hv=>by have h1:=hU op hu;have h2:=hV op hv;omega)
    refine ⟨U∪V,?_,?_,?_⟩
    · intro op hop
      rcases Finset.mem_union.mp hop with h|h
      · exact (hU op h).trans (Nat.lt_succ_self k)
      · rw [hV op h];omega
    · intro T hT
      rw [integerResidual_union D hDisj]
      have hSum:=integerBatch_sum_low D hkd r hOld T (by omega : T.card≤k)
      change (∑ op∈V,D.operationInt op T)=_ at hSum
      rw [hSum]
      by_cases he:T.card=k
      · rw [if_pos he]
        exact sub_self _
      · rw [if_neg he,sub_zero]
        exact hExact T (by omega)
    · intro T hT
      rw [integerResidual_union D hDisj,reserveBudget_succ]
      have h1:=Int.natAbs_add_le (r T) (-∑ op∈V,D.operationInt op T)
      rw [Int.natAbs_neg] at h1
      exact h1.trans (Nat.add_le_add (hOld T hT) (integerBatch_sum_bound D hkd r hOld T))

theorem integerCorrection_exact {n d:ℕ} (D:ReserveSystem n d) (e:Finset (Fin n)→ℤ)
    (hE:∀T:Finset (Fin n),T.card≤d→(e T).natAbs≤(lowIndex n d).card) :
      ∃ U:Finset (ReserveOperation n d),∀T:Finset (Fin n),T.card≤d→∑ op∈U,D.operationInt op T=e T := by
  obtain ⟨U,_,hExact,_⟩:=integerCorrection_stage D e hE (d+1) le_rfl
  refine ⟨U,?_⟩
  intro T hT
  have h:=hExact T (by omega)
  unfold integerResidual at h
  omega

theorem ReserveSystem.reserveProperty_actual {n d:ℕ} (D:ReserveSystem n d) :
    reserveProperty d D.points D.preset := by
  refine ⟨D.points_antichain,D.points_nonempty,?_⟩
  intro A H hA hIncomp hMono hRange hPreset hLower hUpper hOut hFill hInt
  obtain ⟨f,hFix,hErr⟩:=fractional_round_reserve_error (d:=d) A D.points D.preset H hRange hPreset hOut hInt
  have hMonoF:Monotone f := by
    have hM:Monotone (boolReal f):=hFill (boolReal f) (fun x _=>by unfold boolReal;cases f x <;> norm_num [boolVal]) hFix
    intro x y h
    have hF:=hM h
    cases hx:f x <;> cases hy:f y <;> simp [boolReal,boolVal,hx,hy] at hF ⊢
    all_goals first | exact le_rfl | exact (by decide : (false:Bool)≤true) | omega | linarith
  have hPresF:∀x∈D.points,f x=D.preset x := by
    intro x hx
    apply boolVal_injective
    have hn:x∉A:=fun h=>(hIncomp x h x hx).1 le_rfl
    exact (hFix x hn).trans (hPreset x hx)
  have hLowF:∀x,∀y∈D.points,x<y→f x=false := by
    intro x y hy h
    have hn:x∉A:=fun H=>(hIncomp x H y hy).1 h.le
    apply boolVal_injective
    exact (hFix x hn).trans (hLower x y hy h)
  have hUpF:∀x,∀y∈D.points,y<x→f x=true := by
    intro x y hy h
    have hn:x∉A:=fun H=>(hIncomp x H y hy).2 h.le
    apply boolVal_injective
    exact (hFix x hn).trans (hUpper x y hy h)
  let e (T:Finset (Fin n)):ℤ:=if h:T.card≤d then Classical.choose (hErr T h) else 0
  have hEC (T:Finset (Fin n)) (hT:T.card≤d) : moment H T-moment (boolReal f) T=(e T:ℝ) ∧
      (e T).natAbs≤(lowIndex n d).card := by
    unfold e
    rw [dif_pos hT]
    exact Classical.choose_spec (hErr T hT)
  obtain ⟨U,hU⟩:=integerCorrection_exact D e (fun T hT=>(hEC T hT).2)
  let g:=D.flipSelected f U
  have hOutside:∀x∉D.points,g x=f x:=fun x hx=>D.flipSelected_outside f U hx
  refine ⟨g,reserve_bool_monotone_replace D.points_antichain hMonoF hOutside hLowF hUpF,?_,?_⟩
  · intro x hx
    have hxA:x∉A:=fun h=>hx (Finset.mem_union_left _ h)
    have hxP:x∉D.points:=fun h=>hx (Finset.mem_union_right _ h)
    unfold boolReal
    rw [hOutside x hxP]
    exact hFix x hxA
  · intro T hT
    have h:=D.flipSelected_moment f hPresF U T
    have he := hU T hT
    have hr:=congrArg (fun a:ℤ=>(a:ℝ)) he
    simp_rw [Int.cast_sum,D.operationInt_cast] at hr
    change moment (boolReal g) T=moment (boolReal f) T+∑ op∈U,D.operationMoment op T at h
    rw [hr] at h
    linarith [(hEC T hT).1]

theorem actual_lemma_integer :
    ∀ ε:ℝ,0<ε → ∃δ:ℝ,0<δ ∧ ∃N:ℕ,∀n≥N,∀d:ℕ,1≤d →
    (d:ℝ)^2*Real.log ((n:ℝ)+1)≤δ*n →
      ∃ P:Finset (Cube n),∃p:Cube n→Bool,reserveProperty d P p ∧
      Real.exp (-(Real.log 2/2+ε)*n)≤regionFraction (comparableRegion P) ∧
      regionFraction (comparableRegion P)≤Real.exp (-(Real.log 2/2-ε)*n) := by
  intro ε hε
  obtain ⟨δ,hδ,N,hG⟩:=actual_reserve_geometry ε hε
  refine ⟨δ,hδ,N,?_⟩
  intro n hn d hd h
  obtain ⟨D,hL,hU⟩:=hG n hn d hd h
  exact ⟨D.points,D.preset,D.reserveProperty_actual,hL,hU⟩

end R572
