module
public import R532.ActualSPBlockChildren
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spWeightSum (w:ℕ→ℕ)(a b:ℕ):ℕ:=∑j∈Finset.Ico a b,w j

def spGreedyCandidates (w:ℕ→ℕ)(B t a:ℕ):Finset ℕ:=
  (Finset.Icc 1 (t-a)).filter (fun r=>B*r≤ spWeightSum w a (a+r))

def spGreedyStep (w:ℕ→ℕ)(B t a:ℕ):ℕ:=
  if h:(spGreedyCandidates w B t a).Nonempty then (spGreedyCandidates w B t a).min' h else 0

theorem spGreedyStep_le (w:ℕ→ℕ)(B t a:ℕ):spGreedyStep w B t a≤ t-a:=by
  unfold spGreedyStep
  split
  · next h=>exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).2
  · omega

theorem spGreedyStep_pos_spec {w:ℕ→ℕ}{B t a:ℕ}(hr:0<spGreedyStep w B t a):
    B*spGreedyStep w B t a≤ spWeightSum w a (a+spGreedyStep w B t a)∧
      (∀s,0<s→ s<spGreedyStep w B t a→ spWeightSum w a (a+s)<B*s):=by
  unfold spGreedyStep at hr ⊢
  split at hr
  · next h=>
    rw [dif_pos h]
    refine ⟨(Finset.mem_filter.mp (Finset.min'_mem _ h)).2,?_⟩
    intro s hs hsr
    by_contra! hbad
    have hS:s∈spGreedyCandidates w B t a:=Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,
      hsr.le.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).2⟩,hbad⟩
    exact (not_le_of_gt hsr) (Finset.min'_le _ _ hS)
  · omega

theorem spGreedyStep_zero_spec {w:ℕ→ℕ}{B t a:ℕ}(h:spGreedyStep w B t a=0):
    ∀s,0<s→ s≤ t-a→ spWeightSum w a (a+s)<B*s:=by
  intro s hs hsa
  by_contra! H
  have ht:(spGreedyCandidates w B t a).Nonempty:=⟨s,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hsa⟩,H⟩⟩
  unfold spGreedyStep at h
  rw [dif_pos ht] at h
  have H1:1≤(spGreedyCandidates w B t a).min' ht:=(Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ ht)).1).1
  omega

def spGreedyPos (w:ℕ→ℕ)(B t:ℕ):ℕ→ℕ
  | 0 => 0
  | i+1 => spGreedyPos w B t i+spGreedyStep w B t (spGreedyPos w B t i)

def spGreedyLen (w:ℕ→ℕ)(B t i:ℕ):ℕ:=spGreedyStep w B t (spGreedyPos w B t i)

theorem spGreedyPos_succ (w:ℕ→ℕ)(B t i:ℕ):
    spGreedyPos w B t (i+1)=spGreedyPos w B t i+spGreedyLen w B t i:=rfl

theorem spGreedyPos_le (w:ℕ→ℕ)(B t:ℕ):∀i,spGreedyPos w B t i≤ t:=by
  intro i
  induction i with
  |zero=>simp [spGreedyPos]
  |succ i ih=>
    have H:=spGreedyStep_le w B t (spGreedyPos w B t i)
    change spGreedyPos w B t i+spGreedyStep w B t (spGreedyPos w B t i)≤ t
    omega

theorem spGreedyPos_stops {w:ℕ→ℕ}{B t i:ℕ}(h:spGreedyLen w B t i=0):
    ∀j,spGreedyPos w B t (i+j)=spGreedyPos w B t i∧spGreedyLen w B t (i+j)=0:=by
  intro j
  induction j with
  |zero=>simp [h]
  |succ j ih=>
    rw [Nat.add_succ,spGreedyPos_succ,ih.1,ih.2,add_zero]
    have he:spGreedyLen w B t ((i+j)+1)=spGreedyLen w B t i:=by
      unfold spGreedyLen
      rw [spGreedyPos_succ,ih.1,ih.2,add_zero]
    exact ⟨rfl,he.trans h⟩

theorem spGreedyLen_final (w:ℕ→ℕ)(B t:ℕ):spGreedyLen w B t t=0:=by
  by_contra! h
  have hpos:∀i≤ t,0<spGreedyLen w B t i:=by
    intro i hi
    by_contra! hn
    have h0:spGreedyLen w B t i=0:=by omega
    exact h (by simpa only [Nat.add_sub_of_le hi] using (spGreedyPos_stops h0 (t-i)).2)
  have hPos:∀i≤ t,i≤ spGreedyPos w B t i:=by
    intro i
    induction i with
    |zero=>simp
    |succ i ih=>
      intro hi
      have H:=ih (by omega)
      have H2:=hpos i (by omega)
      rw [spGreedyPos_succ];omega
  have hT:=spGreedyPos_le w B t (t+1)
  rw [spGreedyPos_succ] at hT
  have H:=hPos t le_rfl
  omega

theorem spGreedy_total (w:ℕ→ℕ)(B t:ℕ):
    ∀i,(∑j∈Finset.range i,spGreedyLen w B t j)=spGreedyPos w B t i:=by
  intro i
  induction i with
  |zero=>simp [spGreedyPos]
  |succ i ih=>rw [Finset.sum_range_succ,ih,spGreedyPos_succ]

/-- The unused coarse tail of the true finite greedy grouping has
small total logarithmic branching. -/
theorem spGreedy_tail (w:ℕ→ℕ)(B t:ℕ):
    spWeightSum w (spGreedyPos w B t t) t≤ B*(t-spGreedyPos w B t t):=by
  let a:=spGreedyPos w B t t
  have ha:a≤ t:=spGreedyPos_le w B t t
  by_cases h:a=t
  · change spWeightSum w a t≤ B*(t-a);simp [spWeightSum,h]
  · have hl:0<t-a:=by omega
    have h0:spGreedyStep w B t a=0:=spGreedyLen_final w B t
    have H:=spGreedyStep_zero_spec h0 (t-a) hl le_rfl
    rw [Nat.add_sub_of_le ha] at H
    exact H.le

end
end R532
