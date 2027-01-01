module
public import R604.ActualConflictContinuousPriority

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section

theorem BorelHeightMarkFamily.priority_constant {β Ω:Type*}[DecidableEq β][MeasurableSpace Ω]
    {B:ℕ}(D:BorelHeightMarkFamily Ω B)(H:Finset β)(x:H→Ω×ℝ)(a:MarkName β B)(j k:ℕ):
    (ofLex (D.priorityFamily.sampleKey H x j a)).2=(ofLex (D.priorityFamily.sampleKey H x k a)).2:=by
  cases a with
  | inl s=>rfl
  | inr p=>rfl

/-- Original pairwise change in height order or equality, recorded
only when both marks persist. Priority and internal tie breakers do
not increase this count because they are fixed across columns. -/
def heightPairChanged {α:Type*}[DecidableEq α](A A':Finset α)(h q:α→ℝ)(p:α×α):Prop:=
  p.1∈A∩A'∧p.2∈A∩A'∧
  (¬(h p.1<h p.2↔q p.1<q p.2)∨¬(h p.1=h p.2↔q p.1=q p.2))

theorem inverted_priority_height_change {α:Type*}[Fintype α][DecidableEq α]
    {A A':Finset α}{k k':α→ConflictPriorityKey}
    (hp:∀a:α,(ofLex (k a)).2=(ofLex (k' a)).2)
    {p:α×α}(h:p∈invertedPairs A A' (markRank k) (markRank k')):
    heightPairChanged A A' (fun a=>(ofLex (k a)).1) (fun a=>(ofLex (k' a)).1) p:=by
  rcases p with ⟨a,b⟩
  obtain ⟨hm,h1,h2⟩:=Finset.mem_filter.mp h
  obtain ⟨ha,hb⟩:=Finset.mem_product.mp hm
  refine ⟨ha,hb,?_⟩
  by_contra hh
  push_neg at hh
  have H:(markRank k a<markRank k b)↔(markRank k' a<markRank k' b):=by
    simp only [markRank_lt_iff,markOrderKey,Prod.Lex.toLex_lt_toLex]
    have hK:(k a<k b↔k' a<k' b):=by
      change toLex (ofLex (k a))<toLex (ofLex (k b))↔toLex (ofLex (k' a))<toLex (ofLex (k' b))
      simp only [Prod.Lex.toLex_lt_toLex,hh.1,hh.2,hp]
    have hEq:k a=k b↔k' a=k' b:=by
      rw [←ofLex.injective.eq_iff,←ofLex.injective.eq_iff,Prod.ext_iff,Prod.ext_iff,hh.2,hp a,hp b]
    rw [hK,hEq]
  exact (lt_asymm (H.mp h1) h2)

def BorelHeightMarkFamily.heightChangeBudget {β Ω:Type*}[Fintype β][DecidableEq β][MeasurableSpace Ω]
    {B:ℕ}(D:BorelHeightMarkFamily Ω B)(H:Finset β)(x:H→Ω×ℝ)(L P:ℕ):Prop:=
  let A:=D.priorityFamily.samplePresent H x
  let h:=fun j a=>(ofLex (D.priorityFamily.sampleKey H x j a)).1
  (∀a∈markRoster B H,((Finset.range L).filter (fun j=>a∈A j\A (j+1))).card≤P)∧
  (∀a∈markRoster B H,((Finset.range L).filter (fun j=>a∈A (j+1)\A j)).card≤P)∧
  (∀p∈(markRoster B H).product (markRoster B H),((Finset.range L).filter (fun j=>heightPairChanged (A j) (A (j+1)) (h j) (h (j+1)) p)).card≤P)

theorem BorelHeightMarkFamily.changeBudget_of_height {β Ω:Type*}[Fintype β][DecidableEq β][MeasurableSpace Ω]
    {B L P:ℕ}(D:BorelHeightMarkFamily Ω B)(H:Finset β)(x:H→Ω×ℝ)
    (h:D.heightChangeBudget H x L P):D.priorityFamily.ChangeBudget H x L P:=by
  refine ⟨h.1,h.2.1,?_⟩
  intro p hp
  apply (Finset.card_le_card ?_).trans (h.2.2 p hp)
  intro j hj
  obtain ⟨hJ,hInv⟩:=Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hJ,inverted_priority_height_change (fun a=>D.priority_constant H x a j (j+1)) hInv⟩

end
end R604
