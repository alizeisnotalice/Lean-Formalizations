module
public import R532.ActualCFJLZLemma25

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal

def heavyCandidates {ι ρ:Type*}(R:Finset ρ)(carrier:ρ → Finset ι)
    (p:ρ → ℝ)(G:Finset ι):Finset ρ :=
  R.filter (fun r=>p r*(G.card:ℝ)<((G∩carrier r).card:ℝ))

theorem heavyCandidates_delete_lt {ι ρ:Type*}(R:Finset ρ)(carrier:ρ → Finset ι)
    (p:ρ → ℝ)(hp:∀r∈R,0 ≤ p r)(G:Finset ι){r:ρ}(hr:r∈heavyCandidates R carrier p G):
    (G\carrier r).card<G.card :=by
  have hh:=Finset.mem_filter.mp hr
  have hC:0<((G∩carrier r).card:ℝ):=(mul_nonneg (hp r hh.1) (Nat.cast_nonneg _)).trans_lt hh.2
  have hPos:0<(G∩carrier r).card:=by exact_mod_cast hC
  have hcard:(G\carrier r).card+(G∩carrier r).card=G.card:=Finset.card_sdiff_add_card_inter _ _
  omega

/-- Actual finite algorithm, lex-first in any prescribed linear order.
The strict heavy inequality ensures the cardinality decreases. -/
def heavyDelete {ι ρ:Type*}[LinearOrder ρ](R:Finset ρ)(carrier:ρ → Finset ι)
    (p:ρ → ℝ)(hp:∀r∈R,0 ≤ p r)(G:Finset ι):List ρ×Finset ι :=
  if h:(heavyCandidates R carrier p G).Nonempty then
    let r:=(heavyCandidates R carrier p G).min' h
    let sub:=heavyDelete R carrier p hp (G\carrier r)
    (r::sub.1,sub.2)
  else ([],G)
termination_by G.card
decreasing_by
  exact heavyCandidates_delete_lt R carrier p hp G (Finset.min'_mem _ _)

theorem heavyDelete_spec {ι ρ:Type*}[LinearOrder ρ](R:Finset ρ)(carrier:ρ → Finset ι)
    (p:ρ → ℝ)(hp:∀r∈R,0 ≤ p r)(G:Finset ι):
    let result:=heavyDelete R carrier p hp G
    result.2⊆G ∧ (∀r∈result.1,r∈R) ∧
      (∀r∈R,((result.2∩carrier r).card:ℝ) ≤ p r*(result.2.card:ℝ)) ∧
      (∀i∈G,i∈result.2 ↔ ∀r∈result.1,i∉carrier r) :=by
  induction G using Finset.strongInduction with
  | H G ih =>
    rw [heavyDelete]
    by_cases h:(heavyCandidates R carrier p G).Nonempty
    · simp only [dif_pos h]
      let r:=(heavyCandidates R carrier p G).min' h
      let H:=G\carrier r
      have hmem:r∈heavyCandidates R carrier p G:=Finset.min'_mem _ _
      have hlt:H.card<G.card:=heavyCandidates_delete_lt R carrier p hp G hmem
      have hss:H⊂G:=Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset,fun he=>by rw [he] at hlt;omega⟩
      have HH:=ih H hss
      refine ⟨HH.1.trans Finset.sdiff_subset,?_,HH.2.2.1,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with hA|hA
        · rw [hA];exact (Finset.mem_filter.mp hmem).1
        · exact HH.2.1 a hA
      · intro i hi
        constructor
        · intro hSur
          have hH:=HH.1 hSur
          have hiH:=Finset.mem_sdiff.mp hH
          intro a ha
          rcases List.mem_cons.mp ha with hA|hA
          · rw [hA];exact hiH.2
          · exact (HH.2.2.2 i hH).mp hSur a hA
        · intro hAll
          have hiH:i∈H:=Finset.mem_sdiff.mpr ⟨hi,hAll r (List.mem_cons_self)⟩
          exact (HH.2.2.2 i hiH).mpr (fun a ha=>hAll a (List.mem_cons_of_mem _ ha))
    · simp only [dif_neg h]
      refine ⟨Finset.Subset.refl _,by simp,?_,?_⟩
      · intro r hr
        by_contra! HH
        exact h ⟨r,Finset.mem_filter.mpr ⟨hr,HH⟩⟩
      · intro i hi
        simp [hi]

theorem heavyDelete_card_drop {ι ρ:Type*}(R:Finset ρ)(carrier:ρ → Finset ι)
    (p:ρ → ℝ)(hp:∀r∈R,0 ≤ p r)(G:Finset ι){r:ρ}(hr:r∈heavyCandidates R carrier p G):
    ((G\carrier r).card:ℝ)  ≤  (G.card:ℝ)*(1-p r) ∧ p r<1 :=by
  have hh: p r*(G.card:ℝ)<((G∩carrier r).card:ℝ):=(Finset.mem_filter.mp hr).2
  have hcard:(G\carrier r).card+(G∩carrier r).card=G.card:=Finset.card_sdiff_add_card_inter _ _
  have hcard':((G\carrier r).card:ℝ)+((G∩carrier r).card:ℝ)=(G.card:ℝ):=by exact_mod_cast hcard
  have hG:0<(G.card:ℝ):=by
    have hpos:0<((G∩carrier r).card:ℝ):=(mul_nonneg (hp r (Finset.mem_filter.mp hr).1) (Nat.cast_nonneg _)).trans_lt hh
    exact hpos.trans_le (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left)
  have hle:((G∩carrier r).card:ℝ) ≤ G.card:=by exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  exact ⟨by nlinarith only [hh,hcard'],(lt_of_mul_lt_mul_right (hh.trans_le (by simpa using hle)) hG.le)⟩

end R532.CFJLZSelection
