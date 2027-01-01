module
public import R604.ActualPhysicalClippedGap
public import R604.ActualSortedPhysicalColumns

@[expose] public section
namespace R604
open Set MeasureTheory
open scoped Classical
noncomputable section

/-- An adjacent strict height gap determines the nearest actual marker.
The comparison choice is one of its two endpoints, and the original
nearest distance is unchanged. -/
theorem actual_nearest_gap_endpoint {n s r:ℕ}{a c t l u:ℝ}
    (D:Fin s→FiberChainData n a c)(R:Fin r→Ambient n)(ht:t∈Ioo a c)
    (hl:l∈actualSampleMarkerSet D R)(hu:u∈actualSampleMarkerSet D R)(hlt:l<t)(htu:t<u)
    (hAvoid:t∉actualSampleMarkerSet D R)
    (hLeft:∀v∈actualSampleMarkerSet D R,v<t→v≤l)
    (hRight:∀v∈actualSampleMarkerSet D R,t<v→u≤v):
    let e:=if |l-t|≤|u-t| then l else u
    e∈actualSampleMarkerSet D R∧0< |e-t|∧ |e-t|=actualSampleRadius D t R∧
      |e-t|≤markerDistance a c t:=by
  let e:=if |l-t|≤|u-t| then l else u
  have he:e∈actualSampleMarkerSet D R:=by unfold e;split <;> assumption
  have hMin:∀v∈actualSampleMarkerSet D R,|e-t|≤|v-t|:=by
    have h1:|e-t|≤|l-t|:=by unfold e;split <;> first | exact le_rfl | exact (lt_of_not_ge ‹_›).le
    have h2:|e-t|≤|u-t|:=by unfold e;split <;> first | assumption | exact le_rfl
    intro v hv
    have hNE:v≠t:=fun h=>hAvoid (h ▸ hv)
    rcases lt_or_gt_of_ne hNE with h|h
    · have H:=hLeft v hv h
      apply h1.trans
      rw [abs_of_neg (sub_neg.mpr hlt),abs_of_neg (sub_neg.mpr h)]
      linarith
    · have H:=hRight v hv h
      apply h2.trans
      rw [abs_of_pos (sub_pos.mpr htu),abs_of_pos (sub_pos.mpr h)]
      linarith
  have hEq:|e-t|=actualSampleRadius D t R:=by
    rw [actualSampleRadius_eq_nearest D ht R]
    apply le_antisymm
    · have hNE:((fun u:ℝ=>|u-t|) '' actualSampleMarkerSet D R).Nonempty:=⟨|e-t|,⟨e,he,rfl⟩⟩
      apply le_csInf hNE
      rintro q ⟨v,hv,rfl⟩
      exact hMin v hv
    · have hB:BddBelow ((fun u:ℝ=>|u-t|) '' actualSampleMarkerSet D R):=⟨0,fun q ⟨v,_,hv⟩=>hv ▸ abs_nonneg _⟩
      exact csInf_le hB ⟨e,he,rfl⟩
  have hPos:0< |e-t|:=abs_pos.mpr (sub_ne_zero.mpr (fun h=>hAvoid (h ▸ he)))
  have hDist:|e-t|≤markerDistance a c t:=by
    have hA:=hMin a (mem_insert_self _ _)
    have hC:=hMin c (mem_insert_of_mem _ (mem_insert_self _ _))
    unfold markerDistance
    rw [abs_of_neg (sub_neg.mpr ht.1)] at hA
    rw [abs_of_pos (sub_pos.mpr ht.2)] at hC
    exact le_min (by linarith) hC
  exact ⟨he,hPos,hEq,hDist⟩

/-- The actual indexed sample sets are preserved by coincident base
columns. Thus the exact strict-height shared projection transfers
from the column representative to every original label. -/
theorem actual_indexed_same_base {m n s E:ℕ}{α β:Type*}
    (P:SamplingPreparedCell m n s E α){u v:α}(hy:P.y u=P.y v)(R:β→Ambient n×ℝ):
    actualIndexedMarkerSet (P.D u) R=actualIndexedMarkerSet (P.D v) R:=by
  obtain ⟨ha,hc,hRoot⟩:=actual_sampling_same_base P hy
  unfold actualIndexedMarkerSet
  ext t
  simp only [mem_insert_iff,mem_iUnion]
  simp_rw [hRoot]
  rw [ha,hc]

theorem actual_physical_gap_shared_projection_label {n s E:ℕ}{α:Type*}{r r':ℕ}
    (P:SamplingPreparedCell 1 n s E α)(z u:α)(hy:P.y z=P.y u)
    (R:Fin r→Ambient n)(R':Fin r'→Ambient n)
    (hSub:actualSampleMarkerSet (P.D z) R⊆actualSampleMarkerSet (P.D z) R')
    (l h:ℝ)(hl:l∈actualSampleMarkerSet (P.D z) R)(hh:h∈actualSampleMarkerSet (P.D z) R)
    (hlt:l<P.t z)(hth:P.t z<h):
    actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R)⊆actualStrictGapConflict (P.D u) l h∧
    actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R')⊆actualStrictGapConflict (P.D u) l h:=by
  have Hinc:=actualSampleBad_inside_old_gap (P.D z) (P.ht z) R R' hl hh hlt hth hSub
  have hRoot:∀ξ:Ambient n,actualFiberMarkers (P.D z) ξ=actualFiberMarkers (P.D u) ξ:=
    (actual_sampling_same_base P hy).2.2
  have hEq:actualStrictGapConflict (P.D z) l h=actualStrictGapConflict (P.D u) l h:=by
    ext ξ
    change (∃q∈actualFiberMarkers (P.D z) ξ,q∈Ioo l h)↔(∃q∈actualFiberMarkers (P.D u) ξ,q∈Ioo l h)
    rw [hRoot ξ]
  rw [←hEq]
  exact Hinc

end
end R604
