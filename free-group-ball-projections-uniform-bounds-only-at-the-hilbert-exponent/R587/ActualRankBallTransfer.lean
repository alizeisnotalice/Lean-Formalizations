module
public import R587.ActualCornerOrdinaryScale
public import R587.ActualCircleCBFinal
public import R587.ActualRankTransfer
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
open CStarMatrix
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

theorem ballVN_rank_transfer {r:ℕ}(hr:2≤r)(N:ℕ)(X:GroupVNType (RankFree 2)):
    ballVN r N (actualSubgroupVN (rankInclusion hr) (rankInclusion_injective hr) X)=
      actualSubgroupVN (rankInclusion hr) (rankInclusion_injective hr) (ballVN 2 N X):=by
  apply groupVNCoeff_ext
  intro g
  by_cases hg:g∈Set.range (rankInclusion hr)
  · obtain ⟨b,rfl⟩:=hg
    rw [actualSubgroupVN_coeff,ballVN_coeff,ballVN_coeff,rankInclusion_norm,actualSubgroupVN_coeff]
  · rw [ballVN_coeff,actualSubgroupVN_coeff_off _ _ _ hg,actualSubgroupVN_coeff_off _ _ _ hg,ite_self]

theorem ordinaryBounds_rank_transfer {r N:ℕ}(hr:2≤r){p C:ℝ}(hp:0<p)
    (hC:C∈ballOrdinaryBounds r N p):C∈ballOrdinaryBounds 2 N p:=by
  refine ⟨hC.1,?_⟩
  intro A hA
  let X:GroupVNType (RankFree 2):=⟨A,hA⟩
  let Y:=actualSubgroupVN (rankInclusion hr) (rankInclusion_injective hr) X
  have H:=hC.2 (Y:GroupOp (RankFree r)) Y.property
  change groupTracialLp p (ballVN r N Y:GroupOp (RankFree r))≤C*groupTracialLp p (Y:GroupOp (RankFree r)) at H
  rw [ordinaryGroupLp_eq_tracialNorm _ hp,ordinaryGroupLp_eq_tracialNorm _ hp] at H
  unfold Y at H
  rw [ballVN_rank_transfer hr,actualSubgroupVN_Lp _ _ _ hp,actualSubgroupVN_Lp _ _ _ hp] at H
  change groupTracialLp p (ballVN 2 N X:GroupOp (RankFree 2))≤C*groupTracialLp p (X:GroupOp (RankFree 2))
  rwa [ordinaryGroupLp_eq_tracialNorm _ hp,ordinaryGroupLp_eq_tracialNorm _ hp]

variable {A B:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
  [CStarAlgebra B][PartialOrder B][StarOrderedRing B]
variable {k:ℕ}

def matrixStarAlgLift (f:A→⋆ₐ[ℂ]B):
    CStarMatrix (Fin k) (Fin k) A→⋆ₐ[ℂ]CStarMatrix (Fin k) (Fin k) B where
  toFun X:=ofMatrix (fun i j=>f (X i j))
  map_one':=by apply CStarMatrix.ext;intro i j;change f ((1:CStarMatrix (Fin k) (Fin k) A) i j)=_;simp only [CStarMatrix.one_apply];split <;> simp
  map_zero':=by apply CStarMatrix.ext;intro i j;change f 0=0;simp
  map_add':=by intro X Y;apply CStarMatrix.ext;intro i j;change f (X i j+Y i j)=f (X i j)+f (Y i j);rw [map_add]
  map_mul':=by
    intro X Y;apply CStarMatrix.ext;intro i j
    change f ((X*Y) i j)=_
    rw [CStarMatrix.mul_apply,map_sum,CStarMatrix.mul_apply]
    apply Finset.sum_congr rfl
    intro b hb;rw [map_mul];rfl
  commutes':=by
    intro z;apply CStarMatrix.ext;intro i j
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    change f (z•((1:CStarMatrix (Fin k) (Fin k) A) i j))=_
    rw [map_smul]
    simp only [CStarMatrix.smul_apply,CStarMatrix.one_apply]
    split <;> simp
  map_star':=by
    intro X;apply CStarMatrix.ext;intro i j
    simp only [CStarMatrix.star_eq_conjTranspose,CStarMatrix.conjTranspose_apply]
    change f (star (X j i))=star (f (X j i))
    rw [map_star]

theorem matrixStarAlgLift_entry (f:A→⋆ₐ[ℂ]B)(X:CStarMatrix (Fin k) (Fin k) A)(i j:Fin k):
    matrixStarAlgLift f X i j=f (X i j):=rfl

theorem matrixStarAlgLift_trace (τ:ComplexTracialState A)(ρ:ComplexTracialState B)(f:A→⋆ₐ[ℂ]B)
    (hf:∀x,ρ.complexTrace (f x)=τ.complexTrace x)(hk:0<k)(X:CStarMatrix (Fin k) (Fin k) A):
    (matrixTracialState ρ hk).complexTrace (matrixStarAlgLift f X)=(matrixTracialState τ hk).complexTrace X:=by
  change matrixComplexTrace ρ k (matrixStarAlgLift f X)=matrixComplexTrace τ k X
  rw [matrixComplexTrace_apply,matrixComplexTrace_apply]
  simp_rw [matrixStarAlgLift_entry,hf]

theorem matrixStarAlgLift_Lp (τ:ComplexTracialState A)(ρ:ComplexTracialState B)(f:A→⋆ₐ[ℂ]B)
    (hf:∀x,ρ.complexTrace (f x)=τ.complexTrace x)(hk:0<k)(X:CStarMatrix (Fin k) (Fin k) A){p:ℝ}(hp:0<p):
    freeTracialNorm (matrixTracialState ρ hk).realTrace (matrixStarAlgLift f X) p=
      freeTracialNorm (matrixTracialState τ hk).realTrace X p:=by
  let e:=matrixStarAlgLift (k:=k) f
  letI : ContinuousFunctionalCalculus ℝ (CStarMatrix (Fin k) (Fin k) A) IsSelfAdjoint :=
    (IsSelfAdjoint.instIsometricContinuousFunctionalCalculus (A:=CStarMatrix (Fin k) (Fin k) A)).toContinuousFunctionalCalculus
  letI : ContinuousFunctionalCalculus ℝ (CStarMatrix (Fin k) (Fin k) B) IsSelfAdjoint :=
    (IsSelfAdjoint.instIsometricContinuousFunctionalCalculus (A:=CStarMatrix (Fin k) (Fin k) B)).toContinuousFunctionalCalculus
  have hE:Continuous e:=map_continuous e
  have H:=e.map_cfc (fun t:ℝ=>t^(p/2)) (star X*X)
      (Real.continuous_rpow_const (by positivity:0≤p/2)).continuousOn hE (IsSelfAdjoint.star_mul_self _)
      (by rw [map_mul,map_star];exact IsSelfAdjoint.star_mul_self _)
  rw [map_mul,map_star] at H
  unfold freeTracialNorm freeMoment
  change ((matrixTracialState ρ hk).realTrace (cfc (fun t:ℝ=>t^(p/2)) (star (e X)*e X)))^(1/p)=_
  rw [←H,←(matrixTracialState ρ hk).re_eq,matrixStarAlgLift_trace τ ρ f hf hk,(matrixTracialState τ hk).re_eq]
  rfl

theorem ballMatrix_rank_transfer {r:ℕ}(hr:2≤r)(N:ℕ)(X:CStarMatrix (Fin k) (Fin k) (GroupVNType (RankFree 2))):
    let e:=matrixStarAlgLift (actualSubgroupVNStarHom (rankInclusion hr) (rankInclusion_injective hr))
    ballMatrix r N (e X)=e (ballMatrix 2 N X):=by
  dsimp only
  apply CStarMatrix.ext
  intro i j
  rw [ballMatrix_entry,matrixStarAlgLift_entry,matrixStarAlgLift_entry,ballMatrix_entry]
  exact ballVN_rank_transfer hr N _

theorem amplifiedBounds_rank_transfer {r N:ℕ}(hr:2≤r){p C:ℝ}(hp:0<p)
    (hC:C∈ballAmplifiedBounds r N p):C∈ballAmplifiedBounds 2 N p:=by
  refine ⟨hC.1,?_⟩
  intro k hk X hX
  let Z:CStarMatrix (Fin k) (Fin k) (GroupVNType (RankFree 2)):=ofMatrix (fun i j=>⟨X i j,hX i j⟩)
  let f:=actualSubgroupVNStarHom (rankInclusion hr) (rankInclusion_injective hr)
  let Y:=matrixStarAlgLift f Z
  have H:=hC.2 k hk (ampEntries Y) (fun i j=>(Y i j).property)
  rw [←ampEntries_ballMatrix,ampTraceHom_Lp hk _ hp,ampTraceHom_Lp hk _ hp] at H
  change freeTracialNorm (matrixTracialState groupVNComplexTrace hk).realTrace (ballMatrix r N Y) p≤
    C*freeTracialNorm (matrixTracialState groupVNComplexTrace hk).realTrace Y p at H
  unfold Y f at H
  rw [ballMatrix_rank_transfer hr N Z,matrixStarAlgLift_Lp groupVNComplexTrace groupVNComplexTrace _
      (actualSubgroupVN_trace _ _) hk _ hp,
      matrixStarAlgLift_Lp groupVNComplexTrace groupVNComplexTrace _
      (actualSubgroupVN_trace _ _) hk _ hp] at H
  change ampTracialLp p (actualAmplifiedBallProjection 2 N k (ampEntries Z))≤C*ampTracialLp p (ampEntries Z)
  rwa [←ampEntries_ballMatrix,ampTraceHom_Lp hk _ hp,ampTraceHom_Lp hk _ hp]
end R587
