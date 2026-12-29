module
public import R532.ActualCFJLZProjectionIncidence
public import R532.ActualCFJLZDeleteGroups

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
set_option maxHeartbeats 1000000

theorem BetaFrequencyTree.center_mem (T:BetaFrequencyTree)(r i:ℕ):
    T.center r i∈T.interval r i:=by
  unfold BetaFrequencyTree.center BetaFrequencyTree.interval BetaFrequencyTree.left BetaFrequencyTree.right
  constructor
  · apply add_le_add le_rfl
    apply div_le_div_of_nonneg_right _ (T.scale_pos r).le
    linarith
  · rw [add_lt_add_iff_left]
    apply div_lt_div_of_pos_right _ (T.scale_pos r)
    linarith

theorem BetaFrequencyTree.ancestor_valid (T:BetaFrequencyTree){I J:FrequencyNode}
    (hi:T.validNode I)(hq:J.1≤T.depth)(ha:T.ancestor I J):T.validNode J:=by
  refine ⟨hq,?_⟩
  have hI:T.center I.1 I.2<2:=by
    have hc:(T.nodeCount I.1:ℝ)=T.scale I.1:=by simp [BetaFrequencyTree.nodeCount,BetaFrequencyTree.scale]
    have hh:(I.2:ℝ)+1≤T.nodeCount I.1:=by exact_mod_cast Nat.succ_le_of_lt hi.2
    unfold BetaFrequencyTree.center
    rw [hc] at hh
    have he: (4*(I.2:ℝ)+2)/T.scale I.1<4:=(div_lt_iff₀ (T.scale_pos I.1)).mpr (by linarith)
    linarith
  have H:=T.ancestor_interval ha hq (T.center_mem I.1 I.2)
  change -2+4*(J.2:ℝ)/T.scale J.1≤T.center I.1 I.2 ∧ _ at H
  have hh:(4:ℝ)*(J.2:ℝ)/T.scale J.1<4:=by linarith [H.1]
  have hlt:= (div_lt_iff₀ (T.scale_pos J.1)).mp hh
  have hCast:(T.nodeCount J.1:ℝ)=T.scale J.1:=by simp [BetaFrequencyTree.nodeCount,BetaFrequencyTree.scale]
  rw [←hCast] at hlt
  exact_mod_cast (show (J.2:ℝ)<T.nodeCount J.1 by linarith)

theorem BetaFrequencyTree.ancestor_axisKey (T:BetaFrequencyTree){I:FrequencyNode}{q:ℕ}
    (hi:I.1≤q)(hq:q≤T.depth):
    axisKey (-2) (4/T.scale q) (T.center I.1 I.2)=(I.2/T.branching^(q-I.1):ℕ) :=by
  let Q:FrequencyNode:=(q,I.2/T.branching^(q-I.1))
  have hA:T.ancestor I Q:=⟨hi,rfl⟩
  have H:=T.ancestor_interval hA hq (T.center_mem I.1 I.2)
  apply (axisKey_eq_iff (div_pos (by norm_num) (T.scale_pos q)) _ _ _).mpr
  change T.left q Q.2≤T.center I.1 I.2 ∧ T.center I.1 I.2<T.right q Q.2 at H
  unfold BetaFrequencyTree.left BetaFrequencyTree.right at H
  change -2+(Q.2:ℝ)*(4/T.scale q)≤_ ∧ _< -2+(Q.2:ℝ)*(4/T.scale q)+4/T.scale q
  constructor
  · convert H.1 using 1 <;> ring
  · convert H.2 using 1 <;> ring

theorem BetaFrequencyTree.exists_ancestor_window (T:BetaFrequencyTree){r:ℕ}(hr:r≤T.depth)
    {s:ℝ}(hs:1/T.scale r≤s)(hs':s≤4):
    ∃q∈ Finset.Icc r T.depth,s≤4/T.scale q ∧ 1/T.scale q≤(T.branching:ℝ)*s:=by
  let Q:Finset ℕ:=(Finset.Icc r T.depth).filter (fun q=>s≤4/T.scale q)
  have hQ:Q.Nonempty:=⟨T.depth,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr,le_rfl⟩,by simpa [BetaFrequencyTree.scale] using hs'⟩⟩
  let q:=Q.min' hQ
  have hq: q∈Q:=Finset.min'_mem _ _
  have hqr:=Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
  refine ⟨q,(Finset.mem_filter.mp hq).1,(Finset.mem_filter.mp hq).2,?_⟩
  have hs0:0<s:=(div_pos (by norm_num) (T.scale_pos r)).trans_le hs
  by_cases he:q=r
  · rw [he]
    exact hs.trans (by simpa using mul_le_mul_of_nonneg_right T.branching_one_le hs0.le)
  · have hprev:r≤q-1:=by omega
    have hnext:q-1+1=q:=by omega
    have hnot: q-1∉Q:=by
      intro HH
      have HM: q≤q-1:=Finset.min'_le _ _ HH
      omega
    have hlt:4/T.scale (q-1)<s:=by
      by_contra! h
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprev,by omega⟩,h⟩)
    have hScale:=T.scale_child (r:=q-1) (by omega)
    rw [hnext] at hScale
    rw [hScale] at hlt
    have hp:0<T.scale q*T.branching:=mul_pos (T.scale_pos q) T.branching_pos
    have H:4<s*(T.scale q*T.branching):=(div_lt_iff₀ hp).mp hlt
    apply (div_le_iff₀ (T.scale_pos q)).mpr
    linarith only [H,show s*(T.scale q*T.branching)=(T.branching:ℝ)*s*T.scale q by ring]

/-- Every window of size ≥1/A intersects the selected midpoints in
at most two genuine ancestors of comparable radius. -/
theorem BetaFrequencyTree.ancestor_window_cover (T:BetaFrequencyTree)
    (G:Finset FrequencyNode){r q:ℕ}(hrq:r≤q)(hq:q≤T.depth)
    (hG:∀I∈G,T.validNode I ∧ I.1=r)
    (a s:ℝ)(hs:s≤4/T.scale q):
    ∃C:Finset FrequencyNode,C.card≤2 ∧ (∀J∈C,T.validNode J ∧ J.1=q) ∧
      (∀I∈G,T.center I.1 I.2∈Icc a (a+s)→∃J∈C,T.ancestor I J) :=by
  let F:=G.filter (fun I=>T.center I.1 I.2∈Icc a (a+s))
  by_cases hF:F.Nonempty
  · obtain ⟨I0,hI0,hmin⟩:=Finset.exists_min_image F (fun I=>T.center I.1 I.2) hF
    let k0:=I0.2/T.branching^(q-I0.1)
    let J0:FrequencyNode:=(q,k0)
    let J1:FrequencyNode:=(q,k0+1)
    let C:Finset FrequencyNode:={J0,J1}
    refine ⟨C.filter (fun J=>T.validNode J), (Finset.card_filter_le _ _).trans (by unfold C; exact (Finset.card_insert_le _ _).trans (by simp)),?_,?_⟩
    · intro J hJ
      refine ⟨(Finset.mem_filter.mp hJ).2,?_⟩
      rcases Finset.mem_insert.mp (Finset.mem_filter.mp hJ).1 with h|h
      · rw [h]
      · have he:=Finset.mem_singleton.mp h
        rw [he]
    · intro I hI hi
      have hIF:I∈F:=Finset.mem_filter.mpr ⟨hI,hi⟩
      have h0: T.center I0.1 I0.2∈Icc a (a+s):=(Finset.mem_filter.mp hI0).2
      have h1:T.center I0.1 I0.2≤T.center I.1 I.2:=hmin I hIF
      have h2:T.center I.1 I.2≤T.center I0.1 I0.2+4/T.scale q:=by linarith only [h0.1,hi.2,hs]
      have H:=axisKey_near (-2) (T.center I0.1 I0.2) (T.center I.1 I.2) (div_pos (by norm_num) (T.scale_pos q)) h1 h2
      have hr0: I0.1≤q:=by rw [(hG _ (Finset.mem_filter.mp hI0).1).2];exact hrq
      have hrI:I.1≤q:=by rw [(hG _ hI).2];exact hrq
      rw [T.ancestor_axisKey hr0 hq,T.ancestor_axisKey hrI hq] at H
      let k:=I.2/T.branching^(q-I.1)
      let J:FrequencyNode:=(q,k)
      have hA:T.ancestor I J:=⟨hrI,rfl⟩
      have hk:k=k0∨k=k0+1:=by
        change (k0:ℤ)≤(k:ℤ)∧(k:ℤ)≤(k0:ℤ)+1 at H
        omega
      refine ⟨J,Finset.mem_filter.mpr ⟨?_,T.ancestor_valid (hG _ hI).1 hq hA⟩,hA⟩
      rcases hk with he|he
      · have hJ:J=J0:=Prod.ext rfl he
        simp [C,hJ]
      · have hJ:J=J1:=Prod.ext rfl he
        simp [C,hJ]
  · refine ⟨∅,by simp,by simp,?_⟩
    intro I hI hi
    exact (hF ⟨I,Finset.mem_filter.mpr ⟨hI,hi⟩⟩).elim

end R532.CFJLZSelection
