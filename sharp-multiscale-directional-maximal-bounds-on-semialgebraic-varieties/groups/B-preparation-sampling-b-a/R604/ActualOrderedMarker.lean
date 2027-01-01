module
public import R604.ActualConflictGroupDifferenceBound

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

/-- The next distinct marked root after z, or the permanent right
sentinel c when none exists. This is a literal infimum, not a
measurable-selection or quantitative cell-decomposition hypothesis. -/
def nextMarkerHeight {n s:ℕ}{a c:ℝ}(D:Fin s→FiberChainData n a c)(ξ:Ambient n)(z:ℝ):ℝ:=
  sInf (insert c {u∈actualFiberMarkers D ξ|z<u})

theorem nextMarkerHeight_bounds {n s:ℕ}{a c:ℝ}(D:Fin s→FiberChainData n a c)(ξ:Ambient n)
    (hac:a<c){z:ℝ}(hz:z≤c):z≤nextMarkerHeight D ξ z∧nextMarkerHeight D ξ z≤c:=by
  let S:=insert c {u∈actualFiberMarkers D ξ|z<u}
  have hLow:∀u∈S,z≤u:=by
    intro u hu
    rcases hu with rfl|h
    · exact hz
    · exact h.2.le
  exact ⟨le_csInf ⟨_,mem_insert_self _ _⟩ hLow,csInf_le ⟨z,hLow⟩ (mem_insert_self _ _)⟩

theorem nextMarkerHeight_lt {n s:ℕ}{a c:ℝ}(D:Fin s→FiberChainData n a c)(ξ:Ambient n)
    (z q:ℝ):nextMarkerHeight D ξ z<q↔c<q∨∃p:ℚ,z<(p:ℝ)∧ξ∈actualStrictGapConflict D p q:=by
  unfold nextMarkerHeight
  have hB:BddBelow (insert c {u∈actualFiberMarkers D ξ|z<u}):=by
    refine ⟨min c z,?_⟩
    intro u hu
    rcases hu with rfl|h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans h.2.le
  rw [csInf_lt_iff hB ⟨_,mem_insert_self _ _⟩]
  constructor
  · rintro ⟨u,hu,hq⟩
    rcases hu with rfl|h
    · exact Or.inl hq
    · obtain ⟨p,hp,hpu⟩:=exists_rat_btwn h.2
      exact Or.inr ⟨p,hp,u,h.1,⟨hpu,hq⟩⟩
  · rintro (h|⟨p,hp,u,hu,hpu,huq⟩)
    · exact ⟨_,mem_insert_self _ _,h⟩
    · exact ⟨u,mem_insert_of_mem _ ⟨hu,hp.trans hpu⟩,huq⟩

theorem nextMarkerHeight_measurable {n s:ℕ}{a c:ℝ}(D:Fin s→FiberChainData n a c)(hac:a<c)
    (z:Ambient n→ℝ)(hz:Measurable z):Measurable (fun ξ=>nextMarkerHeight D ξ (z ξ)):=by
  apply measurable_of_Iio
  intro q
  have H:{ξ|nextMarkerHeight D ξ (z ξ)<q}={ξ:Ambient n|c<q}∪
      ⋃p:ℚ,{ξ|z ξ<(p:ℝ)}∩actualStrictGapConflict D p q:=by
    ext ξ
    simp [nextMarkerHeight_lt]
  change MeasurableSet {ξ|nextMarkerHeight D ξ (z ξ)<q}
  rw [H]
  have h0:MeasurableSet {ξ:Ambient n|c<q}:=by by_cases h:c<q <;> simp [h]
  exact h0.union (MeasurableSet.iUnion (fun p:ℚ=>(measurableSet_lt hz measurable_const).inter
    (actualStrictGapConflict_measurable D hac p q)))

def orderedMarkerHeight {n s:ℕ}{a c:ℝ}(D:Fin s→FiberChainData n a c)(ξ:Ambient n):ℕ→ℝ
  | 0=>a
  | j+1=>nextMarkerHeight D ξ (orderedMarkerHeight D ξ j)

theorem orderedMarkerHeight_measurable {n s:ℕ}{a c:ℝ}(D:Fin s→FiberChainData n a c)(hac:a<c)
    (j:ℕ):Measurable (fun ξ=>orderedMarkerHeight D ξ j):=by
  induction j with
  | zero=>exact measurable_const
  | succ j ih=>exact nextMarkerHeight_measurable D hac _ ih

theorem nextMarkerHeight_finite {n s:ℕ}{a c:ℝ}(D:Fin s→FiberChainData n a c)(ξ:Ambient n)
    (hFin:(actualFiberMarkers D ξ).Finite){z:ℝ}(hz:z≤c):
    nextMarkerHeight D ξ z∈insert c {u∈actualFiberMarkers D ξ|z<u}∧
    ∀u∈insert c {u∈actualFiberMarkers D ξ|z<u},nextMarkerHeight D ξ z≤u:=by
  let S:=insert c {u∈actualFiberMarkers D ξ|z<u}
  have hSub:({u∈actualFiberMarkers D ξ|z<u}:Set ℝ)⊆actualFiberMarkers D ξ:=fun u hu=>hu.1
  have hSF:S.Finite:=(hFin.subset hSub).insert c
  let F:=hSF.toFinset
  have hNE:F.Nonempty:=⟨c,hSF.mem_toFinset.mpr (mem_insert_self _ _)⟩
  let m:=F.min' hNE
  have hm:m∈S:=hSF.mem_toFinset.mp (F.min'_mem hNE)
  have hMin:∀u∈S,m≤u:=fun u hu=>F.min'_le u (hSF.mem_toFinset.mpr hu)
  have H:nextMarkerHeight D ξ z=m:=le_antisymm (csInf_le ⟨m,hMin⟩ hm)
    (le_csInf ⟨_,mem_insert_self _ _⟩ hMin)
  rw [H]
  exact ⟨hm,hMin⟩

theorem orderedMarkerHeight_le_sentinel {n s:ℕ}{a c:ℝ}(D:Fin s→FiberChainData n a c)(ξ:Ambient n)
    (hac:a<c)(j:ℕ):orderedMarkerHeight D ξ j≤c:=by
  induction j with
  | zero=>exact hac.le
  | succ j ih=>exact (nextMarkerHeight_bounds D ξ hac ih).2

theorem orderedMarkerHeight_mono {n s:ℕ}{a c:ℝ}(D:Fin s→FiberChainData n a c)(ξ:Ambient n)
    (hac:a<c):Monotone (orderedMarkerHeight D ξ):=
  monotone_nat_of_le_succ (fun j=>(nextMarkerHeight_bounds D ξ hac (orderedMarkerHeight_le_sentinel D ξ hac j)).1)

theorem orderedMarkerHeight_actual {n s:ℕ}{a c:ℝ}(D:Fin s→FiberChainData n a c)(ξ:Ambient n)
    (hac:a<c)(hFin:(actualFiberMarkers D ξ).Finite)(j:ℕ):
    orderedMarkerHeight D ξ (j+1)<c→
      orderedMarkerHeight D ξ (j+1)∈actualFiberMarkers D ξ∧orderedMarkerHeight D ξ j<orderedMarkerHeight D ξ (j+1):=by
  intro H
  have h:orderedMarkerHeight D ξ (j+1)∈insert c {u∈actualFiberMarkers D ξ|orderedMarkerHeight D ξ j<u}:=
    (nextMarkerHeight_finite D ξ hFin (orderedMarkerHeight_le_sentinel D ξ hac j)).1
  rcases h with h|h
  · exact (H.ne h).elim
  · exact h

end
end R604
