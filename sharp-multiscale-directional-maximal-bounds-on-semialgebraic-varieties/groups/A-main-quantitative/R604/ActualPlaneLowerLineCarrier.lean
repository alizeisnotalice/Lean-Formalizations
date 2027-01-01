module
public import R604.ActualPlaneSlopeSlots
public import R604.ActualAmbientProduct
@[expose] public section
namespace R604
open Set Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

def actualLowerSlopeTail (c:ℕ){k:ℕ}(z:Ambient k):Ambient c:=
  WithLp.toLp 2 (fun i=>if h:i.val<k then z ⟨i.val,h⟩ else 0)

def actualLowerSlopeLine (c:ℕ){k:ℕ}(z:Ambient k):Ambient (1+c):=
  concatAmbient (scalarPoint 1) (actualLowerSlopeTail c z)

def actualLowerSlopeLineCarrier (c k:ℕ):Set (Ambient (1+c)):=
  {v|∃z∈actualSlopeCube k,(∀l:Fin k,c≤l.val→z l=0)∧v=actualLowerSlopeLine c z}

theorem actualLowerSlopeLine_projective {c k:ℕ}{z:Ambient k}(hz:z∈actualSlopeCube k):
    IsProjectiveRep (actualLowerSlopeLine c z):=by
  refine ⟨0,?_,?_,?_⟩
  · change (actualLowerSlopeLine c z) (Fin.castAdd c 0)=1
    simp [actualLowerSlopeLine,concatAmbient,scalarPoint]
  · intro i
    induction i using Fin.addCases with
    | left i=>fin_cases i;simp [actualLowerSlopeLine,concatAmbient,scalarPoint]
    | right i=>
      simp only [actualLowerSlopeLine,concatAmbient,PiLp.toLp_apply,Fin.addCases_right]
      unfold actualLowerSlopeTail
      change |if h:i.val<k then z ⟨i.val,h⟩ else 0|≤1
      split
      · exact (hz _).le
      · simp
  · intro j hj
    exact False.elim (Fin.not_lt_zero j hj)

theorem actualLowerSlopeLineCarrier_interior (c k:ℕ):
    hasCoordinateInterior (actualLowerSlopeLineCarrier c k) (min k c):=by
  let j:=min k c
  let e:Fin j↪Fin (1+c):=(Fin.castLEEmb (min_le_right k c)).trans (Fin.natAddEmb 1)
  refine ⟨e,?_⟩
  have hSub:actualSlopeCube j⊆coordinateProjection e '' actualLowerSlopeLineCarrier c k:=by
    intro w hw
    let z:Ambient k:=WithLp.toLp 2 (fun l=>if h:l.val<j then w ⟨l.val,h⟩ else 0)
    have hz:z∈actualSlopeCube k:=by
      intro l;change |if h:l.val<j then w ⟨l.val,h⟩ else 0|<1
      split
      · exact hw _
      · simp
    have h0:∀l:Fin k,c≤l.val→z l=0:=by
      intro l hl
      change (if h:l.val<j then w ⟨l.val,h⟩ else 0)=0
      rw [dif_neg (by dsimp [j];omega)]
    refine ⟨actualLowerSlopeLine c z,⟨z,hz,h0,rfl⟩,?_⟩
    ext l
    change actualLowerSlopeLine c z (Fin.natAdd 1 (Fin.castLEEmb (min_le_right k c) l))=w l
    simp only [actualLowerSlopeLine,concatAmbient,PiLp.toLp_apply,Fin.addCases_right]
    unfold actualLowerSlopeTail
    change (if h:l.val<k then z ⟨l.val,h⟩ else 0)=w l
    have hl:l.val<k:=l.isLt.trans_le (min_le_left k c)
    rw [dif_pos hl]
    change (if h:l.val<j then w ⟨l.val,h⟩ else 0)=w l
    rw [dif_pos l.isLt]
  exact (actualSlopeCube_nonempty j).mono (interior_maximal hSub (actualSlopeCube_open j))
end
end R604
