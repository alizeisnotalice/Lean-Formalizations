module
public import R532.ActualWWTranslateRowNC

@[expose] public section
namespace R532
open Set Finset Metric
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def wwShiftDegree (M:ℕ):ℕ := (M+48)/49

theorem wwShiftDegree_bounds {M:ℕ}(hM:0 < M):
    0 < wwShiftDegree M ∧ M≤49*wwShiftDegree M:=by
  unfold wwShiftDegree;omega

/-- Every actual original incident row has a new exact-degree row
under each shift and zoom. All retained tubes are genuine affine
images of original witnesses, with actual physical incidence. -/
theorem ww_actual_shift_row {δ s C:ℝ}(hδ:0 < δ)(hδ1:δ≤1)(hs:0 ≤ s)(hs1:s≤1)(hC:1≤C)
    {q p:ℤ×ℤ}(hq:|δ*q.1|≤1)
    (V:Finset (ℤ×ℤ)){M:ℕ}(hM:0 < M)(hDegree:V.card=M)
    (hInc:∀t∈V,rwIncident δ p t)
    (hSlope:∀t∈V,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)
    (hNC:rwBallDensity V δ s C):
    ∃W:Finset (ℤ×ℤ),W.card=wwShiftDegree M∧
      (∀u∈W,rwIncident (δ/2) (p+q) u) ∧
      (∀u∈W,-1≤(δ/2)*u.1∧(δ/2)*((u.1:ℝ)+1)≤1)∧
      rwBallDensity W (δ/2) s (588*C) ∧
      W⊆V.biUnion (wwShiftTubeEnvelope δ q):=by
  classical
  let v:ℤ×ℤ→ℝ×ℝ:=fun t=>if h:t∈V then (ww_actual_shift_incidence hδ q (hInc t h)).choose else 0
  have hV:∀t∈V,v t∈rwCell δ t∧rwIncident (δ/2) (p+q) (wwShiftTube δ q (v t)):=by
    intro t ht
    dsimp[v]
    rw [dif_pos ht]
    exact (ww_actual_shift_incidence hδ q (hInc t ht)).choose_spec
  let f:=fun t=>wwShiftTube δ q (v t)
  have hCard:=wwShiftTube_row_card hδ hq V v (fun t ht=>(hV t ht).1)
  rw [hDegree] at hCard
  change M≤49*(V.image f).card at hCard
  have hCount:wwShiftDegree M≤(V.image f).card:=by unfold wwShiftDegree;omega
  obtain ⟨W,hW,hWM⟩:=Finset.exists_subset_card_eq hCount
  refine ⟨W,hWM,?_,?_,wwShiftTube_row_NC hδ hδ1 hs hs1 hC hq V v (fun t ht=>(hV t ht).1)
    hNC W hW (by rw [hDegree,hWM];exact (wwShiftDegree_bounds hM).2),?_⟩
  · intro u hu
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp (hW hu)
    exact (hV t ht).2
  · intro u hu
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp (hW hu)
    exact wwShiftTube_slope_bounds hδ (hV t ht).1 (hSlope t ht)
  · intro u hu
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp (hW hu)
    exact Finset.mem_biUnion.mpr ⟨t,ht,wwShiftTube_mem_envelope hδ hq (hV t ht).1⟩

/-- The total union of all possible transformed row labels for the
chosen finite shifts. Its actual cardinality is controlled by the
original full union, not by the number of incidences. -/
def wwShiftTubeFamily (δ:ℝ)(A V:Finset (ℤ×ℤ)):Finset (ℤ×ℤ):=
  A.biUnion (fun q=>V.biUnion (wwShiftTubeEnvelope δ q))

theorem wwShiftTubeFamily_card (δ:ℝ)(A V:Finset (ℤ×ℤ)):
    (wwShiftTubeFamily δ A V).card≤121*A.card*V.card:=by
  calc
    _≤∑q∈A,(V.biUnion (wwShiftTubeEnvelope δ q)).card:=Finset.card_biUnion_le
    _≤∑q∈A,121*V.card:=Finset.sum_le_sum (fun q hq=>by
      calc
        _≤∑t∈V,(wwShiftTubeEnvelope δ q t).card:=Finset.card_biUnion_le
        _=_:=by simp [wwShiftTubeEnvelope_card,Nat.mul_comm])
    _=_:=by simp [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm]

end
end R532
