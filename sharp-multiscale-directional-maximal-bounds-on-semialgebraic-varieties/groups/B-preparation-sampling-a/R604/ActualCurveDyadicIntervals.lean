module
public import R604.ActualCurveDyadicNodes

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

def curveTimeAt {N:ℕ} (t:Fin N→ℝ) (i:ℕ):ℝ:=if h:i<N then t ⟨i,h⟩ else 0

theorem curveTimeAt_fin {N:ℕ} (t:Fin N→ℝ) (i:Fin N):curveTimeAt t i.val=t i:=by
  simp [curveTimeAt,i.isLt]

theorem curveTimeAt_lt {N:ℕ} {t:Fin N→ℝ} (ht:StrictMono t) {i j:ℕ} (hij:i<j) (hj:j<N):
    curveTimeAt t i<curveTimeAt t j:=by
  rw [curveTimeAt,dif_pos (hij.trans hj),curveTimeAt,dif_pos hj]
  exact ht hij

theorem curveTimeAt_le {N:ℕ} {t:Fin N→ℝ} (ht:StrictMono t) {i j:ℕ} (hij:i≤j) (hj:j<N):
    curveTimeAt t i≤curveTimeAt t j:=by
  rw [curveTimeAt,dif_pos (hij.trans_lt hj),curveTimeAt,dif_pos hj]
  exact ht.monotone hij

def curveNodeLower {N:ℕ} (t:Fin N→ℝ) (k q:ℕ):ℝ:=curveTimeAt t (curveNodeFirst k q)

def curveNodeUpper {N:ℕ} (t:Fin N→ℝ) (k q:ℕ):ℝ:=curveTimeAt t (curveNodeLast N k q)

def curveNodeLabels {N:ℕ} (t:Fin N→ℝ) (k q:ℕ):Finset ℝ:=
  (Finset.univ.filter (fun i:Fin N=>curveNodeIndex k i.val=q)).image t

theorem curveNodeLabel_mem {N:ℕ} (t:Fin N→ℝ) (k:ℕ) (i:Fin N):
    t i∈curveNodeLabels t k (curveNodeIndex k i.val):=by
  apply Finset.mem_image.mpr
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩

theorem curveNodeLower_le_upper {N k q:ℕ} {t:Fin N→ℝ} (ht:StrictMono t)
    (hq:q∈curveLevelNodes N k):curveNodeLower t k q≤curveNodeUpper t k q:=
  curveTimeAt_le ht (curveNode_bounds hq).1 (curveNode_bounds hq).2

theorem curveNodeLabels_interval {N k q:ℕ} {t:Fin N→ℝ} (ht:StrictMono t)
    {z:ℝ} (hz:z∈curveNodeLabels t k q):z∈Icc (curveNodeLower t k q) (curveNodeUpper t k q):=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
  have hq:curveNodeIndex k i.val=q:=(Finset.mem_filter.mp hi).2
  have H:=curveNode_contains (k:=k) i.isLt
  rw [hq] at H
  have H0: q∈curveLevelNodes N k:=hq ▸ curveNode_mem (k:=k) i.isLt
  constructor
  · exact (curveTimeAt_le ht H.1 i.isLt).trans (curveTimeAt_fin t i).le
  · exact (curveTimeAt_fin t i).symm.le.trans (curveTimeAt_le ht H.2 (curveNode_bounds H0).2)

theorem curveNodeInterval_in_fiber {N k q:ℕ} (t:Fin N→ℝ) {a c:ℝ}
    (hT:∀i,t i∈Ioo a c) (hq:q∈curveLevelNodes N k):
    Ioo (curveNodeLower t k q) (curveNodeUpper t k q)⊆Ioo a c:=by
  have H:=curveNode_bounds hq
  have hL:a<curveNodeLower t k q:=by
    unfold curveNodeLower curveTimeAt
    rw [dif_pos (H.1.trans_lt H.2)]
    exact (hT _).1
  have hU:curveNodeUpper t k q<c:=by
    unfold curveNodeUpper curveTimeAt
    rw [dif_pos H.2]
    exact (hT _).2
  exact Ioo_subset_Ioo hL.le hU.le

theorem curveNodeInterval_parent {N k q:ℕ} {t:Fin N→ℝ} (ht:StrictMono t)
    (hq:q∈curveLevelNodes N k):
    Ioo (curveNodeLower t k q) (curveNodeUpper t k q)⊆
      Ioo (curveNodeLower t (k+1) (q/2)) (curveNodeUpper t (k+1) (q/2)):=by
  have H:=curveNode_parent_bounds N k q
  have Hp:=curveNode_bounds (curveNode_parent_mem hq)
  exact Ioo_subset_Ioo (curveTimeAt_le ht H.1 ((curveNode_bounds hq).1.trans_lt (curveNode_bounds hq).2))
    (curveTimeAt_le ht H.2 Hp.2)

theorem curveNodeInterval_disjoint {N k q p:ℕ} {t:Fin N→ℝ} (ht:StrictMono t)
    (hq:q∈curveLevelNodes N k) (hp:p∈curveLevelNodes N k) (hne:q≠p):
    Disjoint (Ioo (curveNodeLower t k q) (curveNodeUpper t k q))
      (Ioo (curveNodeLower t k p) (curveNodeUpper t k p)):=by
  rcases lt_or_gt_of_ne hne with h|h
  · have H:curveNodeUpper t k q<curveNodeLower t k p:=
      curveTimeAt_lt ht (curveNode_disjoint_indices h) ((curveNode_bounds hp).1.trans_lt (curveNode_bounds hp).2)
    exact disjoint_left.mpr (fun x hx hy=>by linarith [hx.2,hy.1])
  · apply Disjoint.symm
    have H:curveNodeUpper t k p<curveNodeLower t k q:=
      curveTimeAt_lt ht (curveNode_disjoint_indices h) ((curveNode_bounds hq).1.trans_lt (curveNode_bounds hq).2)
    exact disjoint_left.mpr (fun x hx hy=>by linarith [hx.2,hy.1])

theorem curveNodeInterval_leaf {N q:ℕ} (t:Fin N→ℝ) (hq:q∈curveLevelNodes N 0):
    curveNodeLower t 0 q=curveNodeUpper t 0 q:=by
  rw [curveNodeLower,curveNodeUpper,(curveNode_leaf_bounds hq).1,(curveNode_leaf_bounds hq).2]

end
end R604
