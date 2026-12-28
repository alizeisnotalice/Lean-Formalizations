module
public import R572.ActualIntegerSwitchEmbedding
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def differingCoords {m:ℕ} (a b:Cube m) : Finset (Fin m) := Finset.univ.filter (fun i=>a i≠b i)
def hammingBall {m:ℕ} (a:Cube m) (r:ℕ) : Finset (Cube m) := Finset.univ.filter (fun b=>(differingCoords a b).card≤r)

theorem differingCoords_symm {m:ℕ} (a b:Cube m) : differingCoords a b=differingCoords b a := by ext i;simp [differingCoords,ne_comm]
theorem differingCoords_self {m:ℕ} (a:Cube m) : differingCoords a a=∅ := by ext i;simp [differingCoords]

theorem differingCoords_injective {m:ℕ} (a:Cube m) : Function.Injective (differingCoords a) := by
  intro b c he
  funext i
  have h:i∈differingCoords a b↔i∈differingCoords a c:=by rw [he]
  simp only [differingCoords,Finset.mem_filter,Finset.mem_univ,true_and] at h
  cases ha:a i <;> cases hb:b i <;> cases hc:c i <;> simp_all

theorem hammingBall_card_bound {m:ℕ} (a:Cube m) (r:ℕ) :
    (hammingBall a r).card≤(lowIndex m r).card := by
  have hSub:(hammingBall a r).image (differingCoords a)⊆lowIndex m r := by
    intro S hS
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hb).2⟩
  have h:=Finset.card_le_card hSub
  rwa [Finset.card_image_of_injective _ (differingCoords_injective a)] at h

theorem exists_separated_code (m r L:ℕ) (hSize:L*(lowIndex m r).card≤2^m) :
    ∃ C:Finset (Cube m),C.card=L ∧ ∀a∈C,∀b∈C,a≠b → r < (differingCoords a b).card := by
  induction L with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ L ih =>
    have hPos:0<(lowIndex m r).card := Finset.card_pos.mpr ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp⟩⟩
    have hLess:L*(lowIndex m r).card<2^m := by
      rw [Nat.succ_mul] at hSize
      omega
    obtain ⟨C,hCard,hSep⟩:=ih hLess.le
    let B:=C.biUnion (fun a=>hammingBall a r)
    have hB:B.card≤L*(lowIndex m r).card := by
      calc
        _ ≤ ∑ a∈C,(hammingBall a r).card := Finset.card_biUnion_le
        _ ≤ ∑ a∈C,(lowIndex m r).card := Finset.sum_le_sum fun a _=>hammingBall_card_bound a r
        _=_ := by simp [hCard]
    have hne:B≠Finset.univ := by
      intro he
      rw [he,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at hB
      omega
    have hex:∃a:Cube m,a∉B := by
      by_contra! H
      exact hne (Finset.eq_univ_of_forall H)
    obtain ⟨a,ha⟩:=hex
    have hAway (b:Cube m) (hb:b∈C):r<(differingCoords b a).card := by
      by_contra! H
      exact ha (Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩⟩)
    have hAn:a∉C:=fun hc=>by have h:=hAway a hc;rw [differingCoords_self,Finset.card_empty] at h;omega
    refine ⟨insert a C,by rw [Finset.card_insert_of_notMem hAn,hCard],?_⟩
    intro b hb c hc hbc
    rcases Finset.mem_insert.mp hb with he|hb'
    · rcases Finset.mem_insert.mp hc with hf|hc'
      · exact False.elim (hbc (he.trans hf.symm))
      · rw [he,differingCoords_symm];exact hAway c hc'
    · rcases Finset.mem_insert.mp hc with he|hc'
      · rw [he];exact hAway b hb'
      · exact hSep b hb' c hc' hbc

theorem exists_separated_labels {ι:Type*} [Fintype ι] (m r:ℕ)
    (hSize:Fintype.card ι*(lowIndex m r).card≤2^m) :
    ∃ code:ι→Cube m,∀i j,i≠j → r < (differingCoords (code i) (code j)).card := by
  obtain ⟨C,hCard,hSep⟩:=exists_separated_code m r (Fintype.card ι) hSize
  let e:ι≃↥C:=Fintype.equivOfCardEq (by simp [hCard])
  refine ⟨fun i=>(e i).val,?_⟩
  intro i j hne
  exact hSep (e i).val (e i).property (e j).val (e j).property (fun h=>hne (e.injective (Subtype.ext h)))

end R572
