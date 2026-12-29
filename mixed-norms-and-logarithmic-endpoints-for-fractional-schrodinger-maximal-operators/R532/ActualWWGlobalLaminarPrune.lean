module
public import R532.OS29.Basic

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 4500000

/-- Finite saturation at a laminar family of actual cells. A maximal
capacity-respecting subset has all rejected points covered by disjoint
saturated cells. The proof uses no geometric content assumption. -/
theorem wwGlobal_laminar_saturation {α:Type*}[DecidableEq α]
    (S:Finset α)(F:Finset (Finset α))(cap:Finset α→ℕ)
    (hLam:∀A∈F,∀B∈F,A⊆B∨B⊆A∨Disjoint A B):
    ∃W⊆S,(∀A∈F,(W∩A).card≤cap A)∧
      ∃J⊆F,(↑J:Set (Finset α)).PairwiseDisjoint id∧
        (∀A∈J,cap A≤(W∩A).card)∧S\(J.biUnion id)⊆W:=by
  let Good:=S.powerset.filter (fun W=>∀A∈F,(W∩A).card≤cap A)
  have hG:Good.Nonempty:=⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),by simp⟩⟩
  obtain ⟨W,hW,hMax⟩:=Finset.exists_max_image Good Finset.card hG
  obtain ⟨hWS,hCap⟩:=Finset.mem_filter.mp hW
  have hSub:W⊆S:=Finset.mem_powerset.mp hWS
  let Sat:=F.filter (fun A=>cap A≤(W∩A).card)
  let J:=Sat.filter (fun A=>∀B∈Sat,A⊆B→A=B)
  have hJ: J⊆F:= (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hCover:∀A∈Sat,∃B∈J,A⊆B:=by
    intro A hA
    let K:=Sat.filter (fun B=>A⊆B)
    have hK:K.Nonempty:=⟨A,Finset.mem_filter.mpr ⟨hA,le_rfl⟩⟩
    obtain ⟨B,hB,hBig⟩:=Finset.exists_max_image K Finset.card hK
    obtain ⟨hBS,hAB⟩:=Finset.mem_filter.mp hB
    refine ⟨B,Finset.mem_filter.mpr ⟨hBS,?_⟩,hAB⟩
    intro C hC hBC
    have hCBcard:=hBig C (Finset.mem_filter.mpr ⟨hC,hAB.trans hBC⟩)
    exact Finset.eq_of_subset_of_card_le hBC hCBcard
  refine ⟨W,hSub,hCap,J,hJ,?_,?_,?_⟩
  · intro A hA B hB hne
    rcases hLam A (hJ hA) B (hJ hB) with hAB|hBA|hAB
    · exact False.elim (hne ((Finset.mem_filter.mp hA).2 B (Finset.mem_filter.mp hB).1 hAB))
    · exact False.elim (hne (((Finset.mem_filter.mp hB).2 A (Finset.mem_filter.mp hA).1 hBA).symm))
    · exact hAB
  · intro A hA;exact (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
  · intro x hx
    obtain ⟨hxS,hxJ⟩:=Finset.mem_sdiff.mp hx
    by_contra hxW
    have hInsert:insert x W⊆S:=Finset.insert_subset_iff.mpr ⟨hxS,hSub⟩
    have hNot:insert x W∉Good:=by
      intro h
      have H:=hMax _ h
      rw [Finset.card_insert_of_notMem hxW] at H
      omega
    have hBad:¬∀A∈F,((insert x W)∩A).card≤cap A:=fun h=>hNot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hInsert,h⟩)
    push_neg at hBad
    obtain ⟨A,hA,hOver⟩:=hBad
    have hxA:x∈A:=by
      by_contra h
      rw [Finset.insert_inter_of_notMem h] at hOver
      exact (not_lt_of_ge (hCap A hA)) hOver
    have hSat:A∈Sat:=by
      rw [Finset.insert_inter_of_mem hxA,Finset.card_insert_of_notMem (fun h=>hxW (Finset.mem_inter.mp h).1)] at hOver
      exact Finset.mem_filter.mpr ⟨hA,by omega⟩
    obtain ⟨B,hB,hAB⟩:=hCover A hSat
    exact hxJ (Finset.mem_biUnion.mpr ⟨B,hB,hAB hxA⟩)

theorem wwGlobal_laminar_cost {α:Type*}[DecidableEq α]
    (W:Finset α)(J:Finset (Finset α))(w:Finset α→ℝ)(A:ℝ)(hA:0<A)
    (hDis:(↑J:Set (Finset α)).PairwiseDisjoint id)
    (hSat:∀B∈J,A*w B≤((W∩B).card:ℝ)):
    A*(∑B∈J,w B)≤W.card:=by
  have hP:(↑J:Set (Finset α)).PairwiseDisjoint (fun B=>W∩B):=by
    intro B hB C hC hne
    exact Finset.disjoint_left.mpr (fun x hx hx'=>Finset.disjoint_left.mp (hDis hB hC hne)
      (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx').2)
  have hU:J.biUnion (fun B=>W∩B)⊆W:=by
    intro x hx;obtain ⟨B,hB,hx⟩:=Finset.mem_biUnion.mp hx;exact (Finset.mem_inter.mp hx).1
  calc
    _=∑B∈J,A*w B:=Finset.mul_sum _ _ _
    _≤∑B∈J,((W∩B).card:ℝ):=Finset.sum_le_sum hSat
    _≤W.card:=by rw [←Nat.cast_sum,←Finset.card_biUnion hP];exact_mod_cast Finset.card_le_card hU

/-- The hereditary content-to-cardinality repair. If deleting dyadic
cells of small content leaves a specified number of genuine cells,
a large upper-regular subset exists. The threshold and cell
capacities are quantitative and lower bounds retain the same target. -/
theorem wwGlobal_hereditary_prune {α:Type*}[DecidableEq α]
    (S:Finset α)(F:Finset (Finset α))(w:Finset α→ℝ)(A M:ℝ)
    (hA:0<A)(hM:0<M)(hw:∀B∈F,0≤w B)
    (hLam:∀B∈F,∀C∈F,B⊆C∨C⊆B∨Disjoint B C)
    (hHer:∀J⊆F,(∑B∈J,w B)≤1/A→M≤((S\(J.biUnion id)).card:ℝ)):
    ∃W⊆S,M≤(W.card:ℝ)∧∀B∈F,((W∩B).card:ℝ)≤A*M*w B+1:=by
  let cap:=fun B=>⌈A*M*w B⌉₊
  obtain ⟨W,hW,hCap,J,hJ,hD,hSat,hRest⟩:=wwGlobal_laminar_saturation S F cap hLam
  have hWCard:M≤(W.card:ℝ):=by
    by_contra! h
    have hCost:=wwGlobal_laminar_cost W J w (A*M) (mul_pos hA hM) hD
      (fun B hB=>(Nat.le_ceil _).trans (by exact_mod_cast hSat B hB))
    have hBudget:(∑B∈J,w B)≤1/A:=by
      apply (le_div_iff₀ hA).mpr
      by_contra! hbad
      have H:=mul_lt_mul_of_pos_right hbad hM
      nlinarith [hCost]
    exact (not_lt_of_ge ((hHer J hJ hBudget).trans (by exact_mod_cast Finset.card_le_card hRest))) h
  refine ⟨W,hW,hWCard,?_⟩
  intro B hB
  have H:((W∩B).card:ℝ)≤cap B:=by exact_mod_cast hCap B hB
  exact H.trans (Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg hA.le hM.le) (hw B hB))).le

end
end R532.OS29
