module
public import R604.ActualSamplingConcavity

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

/-- A finite ordered list of the present marks, with orientations
encoded by strict ranks. Equal heights are resolved by the original
distinct priority labels before passing to the ranks. -/
def adjacentPairs {α:Type*}[DecidableEq α](A:Finset α)(r:α→ℕ):Finset (α×α):=
  (A.product A).filter (fun p=>r p.1<r p.2∧∀c∈A,¬(r p.1<r c∧r c<r p.2))

theorem adjacentPairs_mem {α:Type*}[DecidableEq α]{A:Finset α}{r:α→ℕ}{a b:α}:
    (a,b)∈adjacentPairs A r↔a∈A∧b∈A∧r a<r b∧∀c∈A,¬(r a<r c∧r c<r b):=by
  simp [adjacentPairs,and_assoc]

theorem adjacentPairs_first_inj {α:Type*}[DecidableEq α]{A:Finset α}{r:α→ℕ}
    (hr:Set.InjOn r (A:Set α)):Set.InjOn Prod.fst (adjacentPairs A r:Set (α×α)):=by
  intro a ha b hb h
  rcases a with ⟨a,u⟩
  rcases b with ⟨b,v⟩
  change a=b at h
  subst b
  obtain ⟨ha,hu,hau,hG⟩:=adjacentPairs_mem.mp ha
  obtain ⟨_,hv,hav,hH⟩:=adjacentPairs_mem.mp hb
  have H:r u=r v:=by
    rcases lt_trichotomy (r u) (r v) with h|h|h
    · exact (hH u hu ⟨hau,h⟩).elim
    · exact h
    · exact (hG v hv ⟨hav,h⟩).elim
  have huv:=hr hu hv H
  simp [huv]

theorem adjacentPairs_second_inj {α:Type*}[DecidableEq α]{A:Finset α}{r:α→ℕ}
    (hr:Set.InjOn r (A:Set α)):Set.InjOn Prod.snd (adjacentPairs A r:Set (α×α)):=by
  intro a ha b hb h
  rcases a with ⟨u,a⟩
  rcases b with ⟨v,b⟩
  change a=b at h
  subst b
  obtain ⟨hu,ha,hua,hG⟩:=adjacentPairs_mem.mp ha
  obtain ⟨hv,_,hva,hH⟩:=adjacentPairs_mem.mp hb
  have H:r u=r v:=by
    rcases lt_trichotomy (r u) (r v) with h|h|h
    · exact (hG v hv ⟨h,hva⟩).elim
    · exact h
    · exact (hH u hu ⟨h,hua⟩).elim
  have huv:=hr hu hv H
  simp [huv]

theorem adjacentPairs_card_le {α:Type*}[DecidableEq α]{A:Finset α}{r:α→ℕ}
    (hr:Set.InjOn r (A:Set α)):(adjacentPairs A r).card≤A.card:=by
  apply Finset.card_le_card_of_injOn Prod.fst
  · rintro ⟨a,b⟩ h
    exact (adjacentPairs_mem.mp h).1
  · exact adjacentPairs_first_inj hr

/-- Old ordered pairs inverted in the common persistent marks. -/
def invertedPairs {α:Type*}[DecidableEq α](A B:Finset α)(r q:α→ℕ):Finset (α×α):=
  ((A∩B).product (A∩B)).filter (fun p=>r p.1<r p.2∧q p.2<q p.1)

def changedMarks {α:Type*}[DecidableEq α](A B:Finset α)(r q:α→ℕ):Finset α:=
  (B\A)∪ (invertedPairs A B r q).image Prod.fst∪(invertedPairs A B r q).image Prod.snd

theorem changedMarks_card {α:Type*}[DecidableEq α](A B:Finset α)(r q:α→ℕ):
    (changedMarks A B r q).card≤(B\A).card+2*(invertedPairs A B r q).card:=by
  unfold changedMarks
  have H:=Finset.card_union_le ((B\A)∪(invertedPairs A B r q).image Prod.fst)
    ((invertedPairs A B r q).image Prod.snd)
  have H':=Finset.card_union_le (B\A) ((invertedPairs A B r q).image Prod.fst)
  have h1:((invertedPairs A B r q).image Prod.fst).card≤(invertedPairs A B r q).card:=Finset.card_image_le
  have h2:((invertedPairs A B r q).image Prod.snd).card≤(invertedPairs A B r q).card:=Finset.card_image_le
  omega

theorem changedMarks_order {α:Type*}[DecidableEq α]{A B:Finset α}{r q:α→ℕ}
    (hr:Set.InjOn r (A:Set α))(hq:Set.InjOn q (B:Set α)) {a c:α}
    (ha:a∈B)(h:a∉changedMarks A B r q)(hc:c∈A∩B):
    a∈A∩B∧(r a<r c↔q a<q c):=by
  have haA:a∈A:=by
    by_contra hn
    exact h (by simp [changedMarks,ha,hn])
  have haP:a∈A∩B:=Finset.mem_inter.mpr ⟨haA,ha⟩
  have h1:¬(r a<r c∧q c<q a):=by
    intro hh
    have hP:(a,c)∈invertedPairs A B r q:=by simp [invertedPairs,haP,hc,hh]
    exact h (by simp [changedMarks,Finset.mem_image_of_mem Prod.fst hP])
  have h2:¬(r c<r a∧q a<q c):=by
    intro hh
    have hP:(c,a)∈invertedPairs A B r q:=by simp [invertedPairs,haP,hc,hh]
    exact h (by simp [changedMarks,Finset.mem_image_of_mem Prod.snd hP])
  refine ⟨haP,?_⟩
  constructor
  · intro hlt
    rcases lt_trichotomy (q a) (q c) with hq'|hq'|hq'
    · exact hq'
    · have he:=hq ha (Finset.mem_inter.mp hc).2 hq'
      simp [he] at hlt
    · exact (h1 ⟨hlt,hq'⟩).elim
  · intro hlt
    rcases lt_trichotomy (r a) (r c) with hr'|hr'|hr'
    · exact hr'
    · have he:=hr haA (Finset.mem_inter.mp hc).1 hr'
      simp [he] at hlt
    · exact (h2 ⟨hr',hlt⟩).elim

end
end R604
