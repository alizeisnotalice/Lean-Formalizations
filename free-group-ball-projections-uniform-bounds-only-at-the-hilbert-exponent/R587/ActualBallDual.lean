module
public import R587.ActualRankBallTransfer
public import R587.ActualToeplitzTraceCrosswalk
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
open CStarMatrix
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

theorem ballVN_trace_pair (r N:ℕ)(X Y:GroupVNType (RankFree r)):
    groupVNComplexTrace.complexTrace (star (ballVN r N X)*Y)=
      groupVNComplexTrace.complexTrace (star X*ballVN r N Y):=by
  change groupVectorTrace (star (ballVN r N X:GroupOp (RankFree r))*(Y:GroupOp (RankFree r)))=
    groupVectorTrace (star (X:GroupOp (RankFree r))*(ballVN r N Y:GroupOp (RankFree r)))
  rw [groupVectorTrace_pair,groupVectorTrace_pair]
  apply tsum_congr
  intro g
  change star (groupVNCoeffCLM g (ballVN r N X))*groupVNCoeffCLM g Y=
    star (groupVNCoeffCLM g X)*groupVNCoeffCLM g (ballVN r N Y)
  rw [ballVN_coeff,ballVN_coeff]
  split_ifs <;> simp

theorem ballMatrix_trace_pair (r N:ℕ){k:ℕ}(hk:0<k)
    (X Y:CStarMatrix (Fin k) (Fin k) (GroupVNType (RankFree r))):
    (matrixTracialState groupVNComplexTrace hk).complexTrace (star (ballMatrix r N X)*Y)=
      (matrixTracialState groupVNComplexTrace hk).complexTrace (star X*ballMatrix r N Y):=by
  change matrixComplexTrace groupVNComplexTrace k (star (ballMatrix r N X)*Y)=
    matrixComplexTrace groupVNComplexTrace k (star X*ballMatrix r N Y)
  simp only [matrixComplexTrace_apply,CStarMatrix.mul_apply,CStarMatrix.star_eq_conjTranspose,CStarMatrix.conjTranspose_apply,map_sum,ballMatrix_entry]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  exact ballVN_trace_pair r N _ _

theorem trace_pair_dual_bounds {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
    (τ:ComplexTracialState A)(S:A→A)
    (hS:∀X Y,τ.complexTrace (star (S X)*Y)=τ.complexTrace (star X*S Y))
    {p q C:ℝ}(hp:1<p)(hq:1<q)(hpq:1/p+1/q=1)(hC:0≤C)
    (H:∀X,freeTracialNorm τ.realTrace (S X) p≤C*freeTracialNorm τ.realTrace X p):
    ∀Y,freeTracialNorm τ.realTrace (S Y) q≤C*freeTracialNorm τ.realTrace Y q:=by
  intro Y
  apply actual_tracial_norm_dual τ (S Y) hq hp (by linarith)
    (mul_nonneg hC (freeTracialNorm_nonneg τ _ (by linarith)))
  intro X
  rw [hS]
  exact (Complex.re_le_norm _).trans ((actual_tracial_Holder τ Y (S X) hq hp (by linarith)).trans
    (by calc
      _≤freeTracialNorm τ.realTrace Y q*(C*freeTracialNorm τ.realTrace X p):=mul_le_mul_of_nonneg_left (H X) (freeTracialNorm_nonneg τ _ (by linarith))
      _=_:=by ring))

theorem ordinaryBounds_dual {r N:ℕ}{p q C:ℝ}(hp:1<p)(hq:1<q)(hpq:1/p+1/q=1)
    (H:C∈ballOrdinaryBounds r N p):C∈ballOrdinaryBounds r N q:=by
  refine ⟨H.1,?_⟩
  intro A hA
  let Y:GroupVNType (RankFree r):=⟨A,hA⟩
  have H':∀X:GroupVNType (RankFree r),
      freeTracialNorm groupVNComplexTrace.realTrace (ballVN r N X) p≤
        C*freeTracialNorm groupVNComplexTrace.realTrace X p:=by
    intro X
    have h:=H.2 (X:GroupOp (RankFree r)) X.property
    change groupTracialLp p (ballVN r N X:GroupOp (RankFree r))≤C*groupTracialLp p (X:GroupOp (RankFree r)) at h
    rwa [ordinaryGroupLp_eq_tracialNorm _ (by linarith:0<p),ordinaryGroupLp_eq_tracialNorm _ (by linarith:0<p)] at h
  have h:=trace_pair_dual_bounds groupVNComplexTrace (ballVN r N) (ballVN_trace_pair r N)
    hp hq hpq H.1 H' Y
  change groupTracialLp q (ballVN r N Y:GroupOp (RankFree r))≤C*groupTracialLp q (Y:GroupOp (RankFree r))
  rwa [ordinaryGroupLp_eq_tracialNorm _ (by linarith:0<q),ordinaryGroupLp_eq_tracialNorm _ (by linarith:0<q)]

theorem amplifiedBounds_dual {r N:ℕ}{p q C:ℝ}(hp:1<p)(hq:1<q)(hpq:1/p+1/q=1)
    (H:C∈ballAmplifiedBounds r N p):C∈ballAmplifiedBounds r N q:=by
  refine ⟨H.1,?_⟩
  intro k hk A hA
  let Y:CStarMatrix (Fin k) (Fin k) (GroupVNType (RankFree r)):=ofMatrix (fun i j=>⟨A i j,hA i j⟩)
  let τ:=matrixTracialState (groupVNComplexTrace (Γ:=RankFree r)) hk
  have H':∀X:CStarMatrix (Fin k) (Fin k) (GroupVNType (RankFree r)),
      freeTracialNorm τ.realTrace (ballMatrix r N X) p≤C*freeTracialNorm τ.realTrace X p:=by
    intro X
    have h:=H.2 k hk (ampEntries X) (fun i j=>(X i j).property)
    rwa [←ampEntries_ballMatrix,ampTraceHom_Lp hk _ (by linarith:0<p),ampTraceHom_Lp hk _ (by linarith:0<p)] at h
  have h:=trace_pair_dual_bounds τ (ballMatrix r N) (ballMatrix_trace_pair r N hk) hp hq hpq H.1 H' Y
  change ampTracialLp q (actualAmplifiedBallProjection r N k (ampEntries Y))≤C*ampTracialLp q (ampEntries Y)
  rwa [←ampEntries_ballMatrix,ampTraceHom_Lp hk _ (by linarith:0<q),ampTraceHom_Lp hk _ (by linarith:0<q)]
end R587
