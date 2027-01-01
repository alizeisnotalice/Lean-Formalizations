module
public import Gap.Paper.FixedRankSmoothFamily

@[expose] public noncomputable section
namespace YauGap.Geometry
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
set_option maxHeartbeats 1600000
variable {n k:ℕ}

def fixedRankSlot (K:End n)(T:FixedRank n k):FixedRank n k:=
  fderiv ℝ (fun A:End n=>fixedRankPullback A T) 1 K

theorem fixedRankSlot_add (K:End n)(T U:FixedRank n k):fixedRankSlot K (T+U)=fixedRankSlot K T+fixedRankSlot K U:=by
  let F:End n→FixedRank n k:=fun A=>fixedRankPullback A T
  let G:End n→FixedRank n k:=fun A=>fixedRankPullback A U
  have hF:ContDiff ℝ ∞ F:=fixedRankPullback_smooth contDiff_id contDiff_const
  have hG:ContDiff ℝ ∞ G:=fixedRankPullback_smooth contDiff_id contDiff_const
  have he:(fun A:End n=>fixedRankPullback A (T+U))=F+G:=by ext1 A;exact map_add _ _ _
  unfold fixedRankSlot
  rw [he,fderiv_add (hF.differentiable (by simp) 1) (hG.differentiable (by simp) 1)]
  rfl

theorem fixedRankSlot_smul (K:End n)(r:ℝ)(T:FixedRank n k):fixedRankSlot K (r•T)=r•fixedRankSlot K T:=by
  let F:End n→FixedRank n k:=fun A=>fixedRankPullback A T
  have hF:ContDiff ℝ ∞ F:=fixedRankPullback_smooth contDiff_id contDiff_const
  have he:(fun A:End n=>fixedRankPullback A (r•T))=r•F:=by ext1 A;exact map_smul _ _ _
  unfold fixedRankSlot
  rw [he,fderiv_const_smul (hF.differentiable (by simp) 1)]
  rfl

def fixedRankSlotCLM (K:End n):FixedRank n k→L[ℝ]FixedRank n k:=
  ({toFun:=fixedRankSlot K,map_add':=fixedRankSlot_add K,map_smul':=fixedRankSlot_smul K}:
    FixedRank n k→ₗ[ℝ]FixedRank n k).toContinuousLinearMap

theorem fixedRankLieDerivative_decompose (K:End n){V:Amb n→FixedRank n k}
    (hV:ContDiff ℝ ∞ V)(x:Amb n):
    fixedRankLieDerivative K V x=fderiv ℝ V x (K x)+fixedRankSlotCLM K (V x):=by
  let F:End n×FixedRank n k→FixedRank n k:=fun p=>fixedRankPullback p.1 p.2
  let G:End n→End n×FixedRank n k:=fun A=>(A,V (A x))
  let A:End n→L[ℝ]Amb n:=ContinuousLinearMap.apply ℝ (Amb n) x
  have hF:ContDiff ℝ ∞ F:=fixedRankPullback_smooth contDiff_fst contDiff_snd
  have hVd:HasFDerivAt (fun K:End n=>V (K x)) ((fderiv ℝ V x).comp A) 1:=by
    have h:HasFDerivAt A A (1:End n):=A.hasFDerivAt
    change HasFDerivAt (fun K:End n=>K x) A 1 at h
    have h₁:=((hV.differentiable (by simp) x).hasFDerivAt)
    have hm:(1:End n) x=x:=rfl
    exact (hm.symm ▸ h₁).comp 1 h
  have hG:HasFDerivAt G ((ContinuousLinearMap.id ℝ (End n)).prod ((fderiv ℝ V x).comp A)) 1:=
    (hasFDerivAt_id (1:End n)).prodMk hVd
  have hFG:=((hF.differentiable (by simp) (G 1)).hasFDerivAt).comp 1 hG
  have hEval:(fixedRankLieDerivative K V x)=fderiv ℝ F (1,V x) (K,fderiv ℝ V x (K x)):=by
    unfold fixedRankLieDerivative
    change fderiv ℝ (F ∘ G) 1 K=_
    rw [hFG.fderiv]
    rfl
  rw [hEval,show (K,fderiv ℝ V x (K x))=(0,fderiv ℝ V x (K x))+(K,0) by simp,map_add,
    ←fderiv_prod_right_apply hF 1 (V x),←fderiv_prod_left_apply hF 1 K (V x)]
  have he:(fun T:FixedRank n k=>F (1,T))=id:=funext fixedRankPullback_one
  rw [he,fderiv_id]
  rfl

end YauGap.Geometry
