module
public import R532.CubicStoppingSchedule

@[expose] public section
namespace R532
open MeasureTheory Set Finset FourierTransform
open scoped SchwartzMap FourierTransform ENNReal Classical BigOperators
noncomputable section
set_option maxHeartbeats 6000000

structure CubicStopState where
  raw : CubicSchwartz
  P : Finset CubicParent

def CubicStopState.good (S:CubicStopSchedule)(W:CubicWeight)(A:ℝ)(p:CubicStopState):Finset CubicParent:=
  cubicGoodParents p.P (W p.raw) A

def CubicStopState.cells (S:CubicStopSchedule)(W:CubicWeight)(A:ℝ)(j:ℕ)(p:CubicStopState):Finset CubicPacketCell:=
  cubicTileFamily (S.r j) (S.trim j) (p.good S W A)

def CubicStopState.Valid (S:CubicStopSchedule)(W:CubicWeight)(U:CubicObservation)
    (A M:ℝ)(j:ℕ)(p:CubicStopState):Prop:=
  cubicParentStateGeometry p.P S.B (S.wcell j) S.a (S.T j) ∧
  (∀x,(p.raw x).im=0) ∧
  (∀q∈p.P,∀x∈q.interval,S.mass j/2  ≤  (U p.raw q.time x).re) ∧
  (∀x y,‖W p.raw x-W p.raw y‖ ≤ S.lz j*|x-y|) ∧
  (∀t t' x,‖U p.raw t x-U p.raw t' x‖ ≤ S.lu j*|t-t'|) ∧
  (∀x,‖W p.raw x‖ ≤ A+1+M+S.tailSum j)

def CubicStopTransition (S:CubicStopSchedule)(W:CubicWeight)(U:CubicObservation)
    (A:ℝ)(j:ℕ)(p p':CubicStopState):Prop:=
  CubicStageSpec S W U j (p.cells S W A j) (p'.raw-p.raw) ∧
  cubicParentUnion p'.P ⊆ cubicParentUnion (p.good S W A) ∧
  volume (cubicParentUnion (p.good S W A) \ cubicParentUnion p'.P)  ≤  ENNReal.ofReal (S.loss j)

theorem cubic_state_initial (S:CubicStopSchedule)(W:CubicWeight)(U:CubicObservation)
    {A M:ℝ}(hA:0 ≤ A)(hM:0 ≤ M):
    ∃p:CubicStopState,p.Valid S W U A M 0 ∧ p.raw=0 ∧ cubicParentUnion p.P=Icc (-S.B) S.B:=by
  obtain ⟨P,hP,hFull⟩:=cubicParentState_initial_rat S.B_pos (S.width_pos 0) S.width_initial S.time_initial
  refine ⟨⟨0,P⟩,⟨hP,?_,?_,?_,?_,?_⟩,rfl,hFull⟩
  · simp
  · intro q hq x hx
    simp [CubicStopSchedule.mass]
  · simpa using fun x y:ℝ=>mul_nonneg (S.lz_pos 0).le (abs_nonneg (x-y))
  · simpa using fun t t' x:ℝ=>mul_nonneg (S.lu_nonneg 0) (abs_nonneg (t-t'))
  · simp [CubicStopSchedule.tailSum];linarith

theorem cubic_state_cells_geometry (S:CubicStopSchedule)(W:CubicWeight)(U:CubicObservation)
    (A M:ℝ)(j:ℕ)(p:CubicStopState)(hp:p.Valid S W U A M j):
    CubicPacketGeometry S j (p.cells S W A j) ∧
      (∀i∈p.cells S W A j,i.shiftedCenter (S.r j) (S.trim j) (S.v j)∈i.parent.interval):=by
  let G:=p.good S W A
  have hSub:G⊆p.P:=Finset.filter_subset _ _
  have ht:=cubicParentStateGeometry_times hp.1 (S.time_bound j)
  have hP:∀q∈G,-S.B ≤ q.lo∧q.lo ≤ q.hi∧q.hi ≤ S.B∧S.a < (q.time:ℝ)∧(q.time:ℝ) < 2*S.a:=by
    intro q hq
    obtain ⟨h1,h2,h3,_⟩:=hp.1.1 q (hSub hq)
    exact ⟨h1,h2.le,h3,ht q (hSub hq)⟩
  have hOrder:∀q∈G,∀q'∈G,q≠q'→q.hi ≤ q'.lo∨q'.hi ≤ q.lo:=
    fun q hq q' hq' hne=>hp.1.2.1 q (hSub hq) q' (hSub hq') hne
  have hShift:=cubicTile_shifted_geometry (S.r_pos j) S.a_pos (S.v_pos j) (S.r_sep j) G hP hOrder
  dsimp only at hShift
  have hTrim:0 ≤ S.trim j:=by unfold CubicStopSchedule.trim;exact mul_nonneg (mul_nonneg (by norm_num) S.a_pos.le) (S.v_pos j).le
  refine ⟨⟨?_,?_,cubicTileFamily_card_bound (S.r_pos j) hTrim S.B_pos.le G
      (fun q hq=>⟨(hP q hq).1,(hP q hq).2.1,(hP q hq).2.2.1⟩) hOrder⟩,?_⟩
  · intro i hi
    exact ⟨(hShift.1 i hi).2,ht i.parent (hSub (cubicTileFamily_mem.mp hi).1)⟩
  · intro i hi i' hi' hne
    obtain ⟨hSep,hSame,hOther⟩:=hShift.2 i hi i' hi' hne
    refine ⟨hSep,?_⟩
    by_cases h:i.parent=i'.parent
    · exact Or.inl (hSame h)
    · exact Or.inr (hOther h)
  · exact fun i hi=>(hShift.1 i hi).1

theorem cubic_state_next (S:CubicStopSchedule)(W:CubicWeight)(U:CubicObservation)
    {A M:ℝ}(hM:0 ≤ M)(hAmp:∀j,S.amp j ≤ M)
    (hProducer:CubicStageProducer S W U)
    (j:ℕ)(p:CubicStopState)(hp:p.Valid S W U A M j):
    ∃p':CubicStopState,p'.Valid S W U A M (j+1) ∧ CubicStopTransition S W U A j p p':=by
  obtain ⟨hGeo,hInside⟩:=cubic_state_cells_geometry S W U A M j p hp
  obtain ⟨g,hg⟩:=hProducer j (p.cells S W A j) hGeo
  obtain ⟨P',hP',hSub,hObs,hTrim⟩:=cubic_stop_refine_step hp.1 (S.time_bound j) S.B_pos (S.width_pos j)
    S.a_pos (S.v_pos j) (S.r_pos j) (S.width_pos (j+1)) (S.width_le j) (S.coeff_pos j).le
    (S.du_nonneg j) (S.delay_nonneg j) (W p.raw) (U p.raw) (U g) hp.2.2.1 hp.2.2.2.2.1
    hg.2.2.2.2.1 (S.prev_error j) (S.cell_error j) hg.2.2.2.2.2.2
  let p':CubicStopState:=⟨p.raw+g,P'⟩
  have hNextGeo:cubicParentStateGeometry P' S.B (S.wcell (j+1)) S.a (S.T (j+1)):=by
    refine ⟨?_,hP'.2⟩
    intro q hq
    obtain ⟨hl,hm,hu,hW,hTime⟩:=hP'.1 q hq
    exact ⟨hl,hm,hu,hW,hTime.trans (S.time_next j)⟩
  have hSum:S.mass (j+1)=S.mass j+S.c j:=by simp [CubicStopSchedule.mass,Finset.sum_range_succ]
  have hTail:S.tailSum (j+1)=S.tailSum j+S.tail j:=by simp [CubicStopSchedule.tailSum,Finset.sum_range_succ]
  refine ⟨p',⟨hNextGeo,?_,?_,?_,?_,?_⟩,?_⟩
  · intro x
    simp [p',hp.2.1 x,hg.1 x]
  · intro q hq x hx
    change S.mass (j+1)/2 ≤ (U (p.raw+g) q.time x).re
    rw [map_add,hSum]
    exact (by linarith : (S.mass j+S.c j)/2 ≤ S.mass j/2+S.c j/2).trans (hObs q hq x hx)
  · intro x y
    change ‖W (p.raw+g) x-W (p.raw+g) y‖ ≤ _
    rw [map_add]
    simp only [SchwartzMap.add_apply]
    have hE:W p.raw x+W g x-(W p.raw y+W g y)=(W p.raw x-W p.raw y)+(W g x-W g y):=by ring
    rw [hE]
    exact (norm_add_le _ _).trans ((add_le_add (hp.2.2.2.1 x y) (hg.2.2.2.1 x y)).trans (by
      rw [←add_mul];exact mul_le_mul_of_nonneg_right (S.zlip_next j) (abs_nonneg _)))
  · intro t t' x
    change ‖U (p.raw+g) t x-U (p.raw+g) t' x‖ ≤ _
    rw [map_add]
    simp only [Pi.add_apply]
    have hE:U p.raw t x+U g t x-(U p.raw t' x+U g t' x)=(U p.raw t x-U p.raw t' x)+(U g t x-U g t' x):=by ring
    rw [hE]
    have hG:=hg.2.2.2.2.1 t t' x x
    simp only [sub_self,abs_zero,add_zero] at hG
    exact (norm_add_le _ _).trans ((add_le_add (hp.2.2.2.2.1 t t' x) hG).trans (by
      rw [←add_mul];exact mul_le_mul_of_nonneg_right (S.ulip_next j) (abs_nonneg _)))
  · intro x
    change ‖W (p.raw+g) x‖ ≤ _
    rw [map_add,SchwartzMap.add_apply,hTail]
    have hT:0 ≤ S.tailSum j:=Finset.sum_nonneg (fun k hk=>S.tail_nonneg k)
    by_cases hx:‖W p.raw x‖ ≤ A+1
    · have hG:‖W g x‖ ≤ M:=(hg.2.2.1 x).trans ((div_le_self (S.amp_nonneg j) (by linarith [le_max_left 0 (|x|-S.B)])).trans (hAmp j))
      exact (norm_add_le _ _).trans (by linarith [S.tail_nonneg j])
    · have hFar:∀i∈p.cells S W A j,1/(2*S.lz j) ≤ |x-i.shiftedCenter (S.r j) (S.trim j) (S.v j)|:=by
        intro i hi
        exact cubicGoodParents_far p.P (W p.raw) A (S.lz j) (S.wcell j) (S.lz_pos j) (S.width_pos j).le
          (S.prev_length j) (fun q hq=>(hp.1.1 q hq).2.2.2.1) hp.2.2.2.1 x (lt_of_not_ge hx)
          (cubicTileFamily_mem.mp hi).1 (hInside i hi)
      have hG:=hg.2.2.2.2.2.1 _ (by exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) (S.lz_pos j).le)) x hFar
      exact (norm_add_le _ _).trans (by linarith [hp.2.2.2.2.2 x,S.tail_bound j])
  · change CubicStageSpec S W U j (p.cells S W A j) (p.raw+g-p.raw) ∧ _ ∧ _
    rw [add_sub_cancel_left]
    exact ⟨hg,hSub,hTrim⟩

end
end R532
