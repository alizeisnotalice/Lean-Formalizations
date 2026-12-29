module
public import R532.ActualCFJLZHeavyTube

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal

theorem heavyLabel_finset_bound {α:Type*}(p:α→ℝ)(hp:∀t,0≤p t)(hs:Summable p)
    {q:ℝ}(hq:0<q)(F:Finset α)(hF:∀t∈F,q≤p t):
    (F.card:ℝ) ≤ (∑'t,p t)/q :=by
  apply (le_div_iff₀ hq).mpr
  calc
    _=∑t∈F,q:=by simp
    _≤∑t∈F,p t:=Finset.sum_le_sum hF
    _≤_:=hs.sum_le_tsum _ (fun t _=>hp t)

theorem heavyLabel_finite {α:Type*}(p:α→ℝ)(hp:∀t,0≤p t)(hs:Summable p)
    {q:ℝ}(hq:0<q):({t|q≤p t}:Set α).Finite:=by
  by_contra h
  have hInf:({t|q≤p t}:Set α).Infinite:=h
  obtain ⟨n,hn⟩:=exists_nat_gt ((∑'t,p t)/q)
  obtain ⟨S,hS,hcard⟩:=hInf.exists_subset_card_eq n
  have H:=heavyLabel_finset_bound p hp hs hq S (fun t ht=>hS ht)
  rw [hcard] at H
  exact (not_le_of_gt hn) H

def heavyLabelFinset {α:Type*}(p:α→ℝ)(hp:∀t,0≤p t)(hs:Summable p)
    {q:ℝ}(hq:0<q):Finset α:=(heavyLabel_finite p hp hs hq).toFinset

theorem heavyLabelFinset_mem {α:Type*}(p:α→ℝ)(hp:∀t,0≤p t)(hs:Summable p)
    {q:ℝ}(hq:0<q)(t:α):
    t∈heavyLabelFinset p hp hs hq ↔ q≤p t := Set.Finite.mem_toFinset _

theorem heavyLabelFinset_card {α:Type*}(p:α→ℝ)(hp:∀t,0≤p t)(hs:Summable p)
    {q:ℝ}(hq:0<q):
    ((heavyLabelFinset p hp hs hq).card:ℝ) ≤ (∑'t,p t)/q :=
  heavyLabel_finset_bound p hp hs hq _ (fun t ht=>(heavyLabelFinset_mem p hp hs hq t).mp ht)

/-- This finite global list is obtained from the summable actual tube
weights.  Every heavy frequency at every retained point admits a label
from the same global list; its cardinality is the true weight budget. -/
theorem tube_global_heavy {α:Type*}(key:α→ℕ)(intercept p:α→ℝ){s:ℝ}(hs:0<s)
    (hsep:∀t u,key t=key u→t≠u→s≤|intercept t-intercept u|)
    (hp:∀t,0≤p t)(hpSum:Summable p)
    {a₁ err R:ℝ}(hR:0≤R)(ha:err<a₁) :
    ∃F:Finset α,(F.card:ℝ) ≤ ((2*R/s+1)*(∑'t,p t))/(a₁-err) ∧
      ∀i x a, a₁≤a→
        a ≤ (∑t∈tubeCandidateList key intercept hs hsep i x R hR,p t)+err→
        ∃t∈F,key t=i ∧ |x-intercept t|≤R :=by
  have hc:0<2*R/s+1:=by positivity
  have hq:0<(a₁-err)/(2*R/s+1):=div_pos (sub_pos.mpr ha) hc
  let F:=heavyLabelFinset p hp hpSum hq
  refine ⟨F,?_,?_⟩
  · have H:=heavyLabelFinset_card p hp hpSum hq
    apply H.trans_eq
    field_simp [hc.ne',(sub_pos.mpr ha).ne']
  · intro i x a hLow hdom
    obtain ⟨t,ht,hx,hm⟩:=tube_heaviest key intercept p hs hsep hp i x R hR (ha.trans_le hLow) hdom
    refine ⟨t,(heavyLabelFinset_mem p hp hpSum hq t).mpr ?_,ht,hx⟩
    exact (div_le_iff₀ hc).mpr (by linarith only [hm,hLow])

end R532.CFJLZSelection
