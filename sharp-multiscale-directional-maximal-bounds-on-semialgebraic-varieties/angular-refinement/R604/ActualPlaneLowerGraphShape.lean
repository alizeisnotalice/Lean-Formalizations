module
public import R604.ActualPlaneLowerLineCarrier
@[expose] public section
namespace R604
open Set Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

theorem actual_lower_graph_nonlast {a c k:ℕ}(h:k≤(a+1)*c)(z:Ambient k)
    (hz:∀l:Fin k,c≤l.val→z l=0)(i:Fin (a+(1+c)))(j:Fin (a+1))(hj:j≠Fin.last a):
    actualSlopeMatrix (actualPlanePivot a c) (actualPlaneFreeSlots a c k h) z i j=
      if i=actualPlanePivot a c j then 1 else 0:=by
  unfold actualSlopeMatrix
  split
  · rfl
  · split
    · rename_i hN hF
      let l:=Classical.choose hF
      have hl:actualPlaneFreeSlots a c k h l=(j,i):=Classical.choose_spec hF
      have hC:c≤l.val:=by
        by_contra! hlt
        have H:=(actualPlaneFreeSlots_first h l hlt).1
        rw [hl] at H
        exact hj H
      exact hz l hC
    · rfl

theorem actual_lower_graph_last_tail {a c k:ℕ}(h:k≤(a+1)*c)(z:Ambient k)(i:Fin c):
    actualSlopeMatrix (actualPlanePivot a c) (actualPlaneFreeSlots a c k h) z
      (actualPlaneFreeRow a c i) (Fin.last a)=actualLowerSlopeTail c z i:=by
  have hNE:actualPlaneFreeRow a c i≠actualPlanePivot a c (Fin.last a):=by
    intro H;have HH:=congrArg Fin.val H
    change a+1+i.val=a at HH;omega
  unfold actualSlopeMatrix actualLowerSlopeTail
  rw [if_neg hNE]
  change (if hF:∃l:Fin k,actualPlaneFreeSlots a c k h l=(Fin.last a,actualPlaneFreeRow a c i)
    then z (Classical.choose hF) else 0)=(if hi:i.val<k then z ⟨i.val,hi⟩ else 0)
  by_cases hi:i.val<k
  · let l:Fin k:=⟨i.val,hi⟩
    have hC:l.val<c:=i.isLt
    obtain ⟨h1,h2⟩:=actualPlaneFreeSlots_first h l hC
    have hF:∃l:Fin k,actualPlaneFreeSlots a c k h l=(Fin.last a,actualPlaneFreeRow a c i):=
      ⟨l,Prod.ext h1 h2⟩
    rw [dif_pos hF,dif_pos hi]
    have H:=Classical.choose_spec hF
    have Hl:actualPlaneFreeSlots a c k h l=(Fin.last a,actualPlaneFreeRow a c i):=Prod.ext h1 h2
    exact congrArg z ((actualPlaneFreeSlots a c k h).injective (H.trans Hl.symm))
  · have hF:¬∃l:Fin k,actualPlaneFreeSlots a c k h l=(Fin.last a,actualPlaneFreeRow a c i):=by
      rintro ⟨l,hL⟩
      have hc:=actualPlaneFreeSlots_column h l (congrArg Prod.fst hL)
      have hr:=(actualPlaneFreeSlots_first h l hc).2
      rw [hL] at hr
      have H:=congrArg Fin.val ((actualPlaneFreeRow a c).injective hr)
      change i.val=l.val at H
      exact hi (by rw [H];exact l.isLt)
    rw [dif_neg hF,dif_neg hi]

theorem actual_lower_graph_embed {a c k:ℕ}(h:k≤(a+1)*c)(z:Ambient k)
    (hz:∀l:Fin k,c≤l.val→z l=0)(u:Ambient a)(t:ℝ):
    actualGraphLinear (actualSlopeMatrix (actualPlanePivot a c) (actualPlaneFreeSlots a c k h) z)
      (concatAmbient u (scalarPoint t))=concatAmbient u (t•actualLowerSlopeLine c z):=by
  let J:=actualSlopeMatrix (actualPlanePivot a c) (actualPlaneFreeSlots a c k h) z
  have hPivot:=actualSlopeMatrix_pivot (actualPlanePivot a c) (actualPlaneFreeSlots a c k h)
    (actualPlaneFreeSlots_nonpivot a c k h) z
  have hPiv:∀i j:Fin (a+1),J (actualPlanePivot a c i) j=(if i=j then 1 else 0):=by
    intro i j
    have H:=congrFun (congrFun hPivot i) j
    simpa only [Matrix.submatrix_apply,id_eq,Matrix.one_apply] using H
  have hArg:∀j:Fin a,(concatAmbient u (scalarPoint t)) j.castSucc=u j:=by
    intro j
    have H:j.castSucc=Fin.castAdd 1 j:=Fin.ext rfl
    rw [H];simp [concatAmbient]
  have hArgLast:(concatAmbient u (scalarPoint t)) (Fin.last a)=t:=by
    have H:Fin.last a=Fin.natAdd a (0:Fin 1):=Fin.ext rfl
    rw [H];simp [concatAmbient,scalarPoint]
  ext i
  rw [actualGraphLinear_coord,Fin.sum_univ_castSucc]
  change (∑j:Fin a,J i j.castSucc*(concatAmbient u (scalarPoint t)) j.castSucc)+
    J i (Fin.last a)*(concatAmbient u (scalarPoint t)) (Fin.last a)=_
  simp_rw [hArg,hArgLast]
  induction i using Fin.addCases with
  | left i=>
    have hIdx:Fin.castAdd (1+c) i=actualPlanePivot a c i.castSucc:=Fin.ext rfl
    have hh:∀j:Fin a,J (Fin.castAdd (1+c) i) j.castSucc=(if i=j then 1 else 0):=by
      intro j;rw [hIdx,hPiv];simp
    have hLast:J (Fin.castAdd (1+c) i) (Fin.last a)=0:=by rw [hIdx,hPiv];simp
    simp_rw [hh,hLast]
    simp [concatAmbient]
  | right i=>
    have hRHS:(concatAmbient u (t•actualLowerSlopeLine c z)) (Fin.natAdd a i)=
        t*actualLowerSlopeLine c z i:=by simp [concatAmbient,PiLp.smul_apply]
    rw [hRHS]
    induction i using Fin.addCases with
    | left i=>
      have h0:i=0:=Subsingleton.elim _ _
      subst i
      have hIdx:Fin.natAdd a (Fin.castAdd c (0:Fin 1))=actualPlanePivot a c (Fin.last a):=Fin.ext rfl
      rw [hIdx]
      have hh:∀j:Fin a,J (actualPlanePivot a c (Fin.last a)) j.castSucc=0:=by intro j;rw [hPiv];simp [Ne.symm (Fin.castSucc_ne_last j)]
      have hLast:J (actualPlanePivot a c (Fin.last a)) (Fin.last a)=1:=by rw [hPiv];simp
      simp_rw [hh,hLast]
      simp [concatAmbient,scalarPoint,actualLowerSlopeLine]
    | right i=>
      have hIdx:Fin.natAdd a (Fin.natAdd 1 i)=actualPlaneFreeRow a c i:=Fin.ext (by change a+(1+i.val)=a+1+i.val;omega)
      rw [hIdx]
      have hh:∀j:Fin a,J (actualPlaneFreeRow a c i) j.castSucc=0:=by
        intro j
        have H:=actual_lower_graph_nonlast h z hz (actualPlaneFreeRow a c i) j.castSucc (Fin.castSucc_ne_last j)
        have hNE:actualPlaneFreeRow a c i≠actualPlanePivot a c j.castSucc:=by
          intro H';have HH:=congrArg Fin.val H'
          change a+1+i.val=j.val at HH;omega
        simpa [J,hNE] using H
      have hLast:J (actualPlaneFreeRow a c i) (Fin.last a)=actualLowerSlopeTail c z i:=actual_lower_graph_last_tail h z i
      simp_rw [hh,hLast]
      simp [concatAmbient,scalarPoint,actualLowerSlopeLine,mul_comm]

end
end R604
