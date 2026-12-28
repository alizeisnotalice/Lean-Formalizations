module

public import R543.ActualLocalHalfConstruction

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

structure CurveHalfPiece {d:ℕ}(γ:ℝ→EVec d)(a b:ℝ)(k:ℕ) where
  l:ℝ
  r:ℝ
  t₀:ℝ
  m:ℕ
  order:m+2≤ k
  sub:Icc l r⊆Icc a b
  chart:HalfMotionData d γ l r t₀ m

/-- A finite cover by actual projected one-sided charts. Its parameter
intervals may meet at endpoints; no disjointness is asserted or required. -/
theorem finite_half_curve_cover {d k:ℕ}(hd:2≤ d)(hk:2≤ k)(γ:ℝ→EVec d){a b:ℝ}
    (hγ:finiteTypeCurve γ a b k):
    ∃N:ℕ,0< N ∧ ∃P:Fin N→CurveHalfPiece γ a b k,
      Icc a b=⋃i,Icc (P i).l (P i).r :=by
  let S:=Icc a b
  have hCover (t:↥S): ∃e>0,∃m:ℕ,m+2≤ k ∧
      (a < t.val → Nonempty (HalfMotionData d γ (max a (t.val-e)) t.val t.val m)) ∧
      (t.val < b → Nonempty (HalfMotionData d γ t.val (min b (t.val+e)) t.val m)) :=
    local_half_motion hd hk γ hγ t.prop
  choose e he m hm hleft hright using hCover
  have hC:S⊆⋃t:↥S,ball (t:ℝ) (e t):=by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (he ⟨x,hx⟩)⟩
  obtain ⟨I,hI⟩:=isCompact_Icc.elim_finite_subcover (fun t:↥S=>ball (t:ℝ) (e t)) (fun _=>isOpen_ball) hC
  let J:= {z:↥I×Bool // if z.2 then a<(z.1.val:ℝ) else (z.1.val:ℝ)< b}
  let Y (z:J):CurveHalfPiece γ a b k := by
    let t:=z.val.1.val
    by_cases h:z.val.2=true
    · have hh:a<(t:ℝ):=by simpa [h,t] using z.prop
      exact ⟨max a ((t:ℝ)-e t),t,t,m t,hm t,
        Icc_subset_Icc (le_max_left _ _) t.prop.2,Classical.choice (hleft t hh)⟩
    · have hh:(t:ℝ)< b:=by simpa [h,t] using z.prop
      exact ⟨t,min b ((t:ℝ)+e t),t,m t,hm t,
        Icc_subset_Icc t.prop.1 (min_le_left _ _),Classical.choice (hright t hh)⟩
  have hYC:S⊆⋃z:J,Icc (Y z).l (Y z).r:=by
    intro x hx
    obtain ⟨t,ht,hxt⟩:=mem_iUnion₂.mp (hI hx)
    have hNear:|x-(t:ℝ)|< e t:=by simpa [Real.dist_eq] using hxt
    have hNear':-(e t)< x-(t:ℝ) ∧ x-(t:ℝ)< e t:=abs_lt.mp hNear
    by_cases hl:a<(t:ℝ) ∧ x≤(t:ℝ)
    · let z:J:=⟨(⟨t,ht⟩,true),by simpa using hl.1⟩
      refine mem_iUnion.mpr ⟨z,?_⟩
      simpa [Y,z] using (show x∈Icc (max a ((t:ℝ)-e t)) (t:ℝ) from ⟨max_le hx.1 (by linarith [hNear'.1]),hl.2⟩)
    · have hr:(t:ℝ)< b ∧ (t:ℝ)≤ x:=by
        by_cases h:a<(t:ℝ)
        · have hh:(t:ℝ)< x:=lt_of_not_ge (fun H=>hl ⟨h,H⟩)
          exact ⟨hh.trans_le hx.2,hh.le⟩
        · have heq:(t:ℝ)=a:=le_antisymm (le_of_not_gt h) t.prop.1
          exact ⟨by rw [heq];exact hγ.1,by rw [heq];exact hx.1⟩
      let z:J:=⟨(⟨t,ht⟩,false),by simpa using hr.1⟩
      refine mem_iUnion.mpr ⟨z,?_⟩
      simpa [Y,z] using (show x∈Icc (t:ℝ) (min b ((t:ℝ)+e t)) from ⟨hr.2,le_min hx.2 (by linarith [hNear'.2])⟩)
  have hne:Nonempty J:=by
    have ha:a∈S:=left_mem_Icc.mpr hγ.1.le
    obtain ⟨z,_⟩:=mem_iUnion.mp (hYC ha)
    exact ⟨z⟩
  letI:=hne
  let E:=Fintype.equivFin J
  refine ⟨Fintype.card J,Fintype.card_pos,fun i=>Y (E.symm i),?_⟩
  apply subset_antisymm
  · intro x hx
    obtain ⟨z,hz⟩:=mem_iUnion.mp (hYC hx)
    refine mem_iUnion.mpr ⟨E z,?_⟩
    simpa using hz
  · intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    exact (Y (E.symm i)).sub hi

end
end R543.Actual
