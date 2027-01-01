module
public import R604.ActualCurveDyadicIntervals

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

def curveNodeProjection {n s N:ℕ} {a c:ℝ} (D:Fin s→FiberChainData n a c) (hac:a<c)
    (t:Fin N→ℝ) (k q:ℕ) (f:AmbientL2 n):AmbientL2 n:=
  actualFrequencyProjection n (curveBadSet D (curveNodeLower t k q) (curveNodeUpper t k q))
    (curveBadSet_measurable D hac _ _) f

def curveNodeInput {n s N:ℕ} {a c:ℝ} (D:Fin s→FiberChainData n a c) (hac:a<c)
    (t:Fin N→ℝ) (h k q:ℕ) (f:AmbientL2 n):AmbientL2 n:=
  if k=h then f-curveNodeProjection D hac t k q f
  else curveNodeProjection D hac t (k+1) (q/2) f-curveNodeProjection D hac t k q f

theorem curveNodeInput_projection_zero {n s N:ℕ} {a c:ℝ}
    (D:Fin s→FiberChainData n a c) (hac:a<c) {t:Fin N→ℝ} (ht:StrictMono t)
    (h k q:ℕ) (hq:q∈curveLevelNodes N k) (f:AmbientL2 n):
    actualFrequencyProjection n (curveBadSet D (curveNodeLower t k q) (curveNodeUpper t k q))
      (curveBadSet_measurable D hac _ _) (curveNodeInput D hac t h k q f)=0:=by
  unfold curveNodeInput
  split
  · rw [map_sub,curveNodeProjection,actualFrequencyProjection_idempotent,sub_self]
  · exact (actualProjection_nested_residual _ _ (curveBadSet_mono D (curveNodeInterval_parent ht hq)) f).1

theorem curveNodeInput_norm {n s N:ℕ} {a c:ℝ}
    (D:Fin s→FiberChainData n a c) (hac:a<c) {t:Fin N→ℝ} (ht:StrictMono t)
    (h k q:ℕ) (hq:q∈curveLevelNodes N k) (f:AmbientL2 n):
    ‖curveNodeInput D hac t h k q f‖ ≤ (if k=h then ‖f‖ else ‖curveNodeProjection D hac t (k+1) (q/2) f‖):=by
  unfold curveNodeInput
  split
  · exact actualProjection_residual_norm _ _ _
  · exact (actualProjection_nested_residual _ _ (curveBadSet_mono D (curveNodeInterval_parent ht hq)) f).2

theorem curveNodeProjection_leaf_zero {n s N:ℕ} {a c:ℝ}
    (D:Fin s→FiberChainData n a c) (hac:a<c) (t:Fin N→ℝ)
    (q:ℕ) (hq:q∈curveLevelNodes N 0) (f:AmbientL2 n):
    curveNodeProjection D hac t 0 q f=0:=by
  unfold curveNodeProjection
  have H:curveBadSet D (curveNodeLower t 0 q) (curveNodeUpper t 0 q)=∅:=by
    rw [←curveNodeInterval_leaf t hq,curveBadSet_empty]
  simp_rw [H]
  exact actualProjection_empty f

theorem curveNodeInput_telescoping {n s N:ℕ} {a c:ℝ}
    (D:Fin s→FiberChainData n a c) (hac:a<c) (t:Fin N→ℝ)
    (h:ℕ) (i:Fin N) (f:AmbientL2 n):
    ∑k∈Finset.range (h+1),curveNodeInput D hac t h k (curveNodeIndex k i.val) f=f:=by
  let g:=fun k:ℕ=>if h<k then f else curveNodeProjection D hac t k (curveNodeIndex k i.val) f
  have H:∀k≤h,curveNodeInput D hac t h k (curveNodeIndex k i.val) f=g (k+1)-g k:=by
    intro k hk
    unfold curveNodeInput
    by_cases hkh:k=h
    · simp [hkh,g]
    · have hL:k<h:=lt_of_le_of_ne hk hkh
      simp [hkh,g,not_lt_of_ge hk,not_lt_of_ge (show k+1≤h by omega),curveNodeIndex_parent]
  calc
    _=∑k∈Finset.range (h+1),(g (k+1)-g k):=Finset.sum_congr rfl (fun k hk=>H k (by have h:=Finset.mem_range.mp hk;omega))
    _=g (h+1)-g 0:=Finset.sum_range_sub g (h+1)
    _=f:=by
      simp [g,curveNodeProjection_leaf_zero D hac t _ (curveNode_mem i.isLt) f]

theorem curveNodeInput_level_energy {n s m N:ℕ} {a c:ℝ}
    (D:Fin s→FiberChainData n a c) (hac:a<c) (hm:∀i,(D i).b<m)
    {t:Fin N→ℝ} (ht:StrictMono t) (hT:∀i,t i∈Ioo a c)
    (h k:ℕ) (hN:N≤2^h) (hk:k≤h) (f:AmbientL2 n):
    ∑q∈curveLevelNodes N k,‖curveNodeInput D hac t h k q f‖^2≤(1+2*(s:ℝ)*m^2)*‖f‖^2:=by
  by_cases hkh:k=h
  · subst k
    have hSub:curveLevelNodes N h⊆({0}:Finset ℕ):=by
      intro q hq
      simpa using curveNode_root_unique hN q hq
    calc
      _≤∑q∈curveLevelNodes N h,‖f‖^2:=Finset.sum_le_sum (fun q hq=>
        pow_le_pow_left₀ (norm_nonneg _) (by simpa using curveNodeInput_norm D hac ht h h q hq f) 2)
      _≤∑q∈({0}:Finset ℕ),‖f‖^2:=Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _=>sq_nonneg _)
      _≤_:=by simp; nlinarith [mul_nonneg (show 0≤2*(s:ℝ)*m^2 by positivity) (sq_nonneg ‖f‖)]
  · calc
      _≤∑q∈curveLevelNodes N k,‖curveNodeProjection D hac t (k+1) (q/2) f‖^2:=Finset.sum_le_sum (fun q hq=>
        pow_le_pow_left₀ (norm_nonneg _) (by simpa [hkh] using curveNodeInput_norm D hac ht h k q hq f) 2)
      _≤2*∑p∈curveLevelNodes N (k+1),‖curveNodeProjection D hac t (k+1) p f‖^2:=
        curveNode_parent_sum_le (fun p=>‖curveNodeProjection D hac t (k+1) p f‖^2) (fun _=>sq_nonneg _)
      _≤2*((s:ℝ)*m^2*‖f‖^2):=mul_le_mul_of_nonneg_left
        (actual_curve_group_overlap D hac hm (curveLevelNodes N (k+1)) (curveNodeLower t (k+1)) (curveNodeUpper t (k+1))
          (fun q hq=>curveNodeInterval_in_fiber t hT hq) (fun q hq p hp hn=>curveNodeInterval_disjoint ht hq hp hn) f) (by norm_num)
      _≤_:=by nlinarith [sq_nonneg ‖f‖]

end
end R604
