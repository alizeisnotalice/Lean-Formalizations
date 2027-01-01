module
public import R604.PublicPaperVocabulary
public import R604.ActualPlaneSlopeCarrierDimension
@[expose] public section
namespace R604
open Set Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

-- Source declaration relocated unchanged to PublicPaperVocabulary: actualPlanePivot

-- Source declaration relocated unchanged to PublicPaperVocabulary: actualPlaneFreeRow

-- Source declaration relocated unchanged to PublicPaperVocabulary: actualPlaneFreeSlots

theorem actualPlaneFreeSlots_nonpivot (a c k:ℕ)(h:k≤(a+1)*c):
    ∀l:Fin k,∀i:Fin (a+1),(actualPlaneFreeSlots a c k h l).2≠actualPlanePivot a c i:=by
  intro l i he
  have H:=congrArg Fin.val he
  change a+1+((finProdFinEquiv.symm ((Fin.castLEEmb h) l)).2).val=i.val at H
  omega

theorem actualPlaneFreeSlots_first {a c k:ℕ}(h:k≤(a+1)*c)(l:Fin k)(hl:l.val<c):
    (actualPlaneFreeSlots a c k h l).1=Fin.last a ∧
    (actualPlaneFreeSlots a c k h l).2=actualPlaneFreeRow a c ⟨l.val,hl⟩:=by
  have he:finProdFinEquiv.symm ((Fin.castLEEmb h) l)=(0,⟨l.val,hl⟩):=by
    apply finProdFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp [finProdFinEquiv]
  change (Fin.revPerm ((finProdFinEquiv.symm ((Fin.castLEEmb h) l)).1))=Fin.last a∧_
  rw [he]
  constructor
  · apply Fin.ext; simp [Fin.revPerm,Fin.rev,Fin.last]
  · change actualPlaneFreeRow a c (finProdFinEquiv.symm ((Fin.castLEEmb h) l)).2=_
    rw [he]

theorem actualPlaneFreeSlots_column {a c k:ℕ}(h:k≤(a+1)*c)(l:Fin k)
    (hl:(actualPlaneFreeSlots a c k h l).1=Fin.last a):l.val<c:=by
  let q:=finProdFinEquiv.symm ((Fin.castLEEmb h) l)
  have hq:Fin.revPerm q.1=Fin.last a:=hl
  have h0:q.1=0:=by
    apply Fin.revPerm.injective
    simpa [Fin.revPerm,Fin.rev,Fin.last] using hq
  have H:finProdFinEquiv q=(Fin.castLEEmb h) l:=Equiv.apply_symm_apply _ _
  have HH:=congrArg Fin.val H
  change q.2.val+c*q.1.val=l.val at HH
  rw [h0] at HH
  simp at HH
  omega
end
end R604
