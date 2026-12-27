module

public import R450.HilbertWeights

@[expose] public section
namespace R450
open Matrix Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {𝕜:Type*}[RCLike 𝕜]
variable {H K:Type*}[NormedAddCommGroup H][InnerProductSpace 𝕜 H][CompleteSpace H]
  [NormedAddCommGroup K][InnerProductSpace 𝕜 K][CompleteSpace K]
variable {k:ℕ}

lemma adjoint_right_inverse (U:EuclideanSpace 𝕜 (Fin k)→L[𝕜]H)
    (hU:Function.Injective U):
    ∃R:EuclideanSpace 𝕜 (Fin k)→L[𝕜]H,∀z,U.adjoint (R z)=z:=by
  let F:∀i:Unit,EuclideanSpace 𝕜 (Fin ((fun _:Unit=>k) i))→L[𝕜]H:=fun _=>U
  obtain ⟨A⟩:=factorCompression_exists F
  obtain ⟨L,hL⟩:=matrix_left_inverse (A.A ()) (compression_injective A (fun _=>hU) ())
  let R:=A.J.toContinuousLinearMap ∘L matCLM Lᴴ
  refine ⟨R,?_⟩
  intro z
  have hcomp:=LinearIsometry.adjoint_comp_self A.J
  have he:U=A.J.toContinuousLinearMap ∘L matCLM (A.A ()):=A.exact_factor ()
  rw [he,ContinuousLinearMap.adjoint_comp,←matCLM_adjoint]
  have h: A.J.toContinuousLinearMap.adjoint (A.J (matCLM Lᴴ z))=matCLM Lᴴ z:=
    congrArg (fun f:EuclideanSpace 𝕜 (Fin A.d)→L[𝕜]EuclideanSpace 𝕜 (Fin A.d)=>f (matCLM Lᴴ z)) hcomp
  change matCLM (A.A ())ᴴ (A.J.toContinuousLinearMap.adjoint (A.J (matCLM Lᴴ z)))=z
  rw [h,←matCLM_comp,←Matrix.conjTranspose_mul,hL,Matrix.conjTranspose_one,matCLM_one]

lemma norm_weight_bound (U:EuclideanSpace 𝕜 (Fin k)→L[𝕜]H)
    (R:EuclideanSpace 𝕜 (Fin k)→L[𝕜]H)(hR:∀z,U.adjoint (R z)=z)
    {M:ℝ}(hM:0≤M){A:Matrix (Fin k) (Fin k) 𝕜}(hA:A.PosSemidef)
    (h:∀x:H,quadratic A (U.adjoint x)≤M*‖x‖^2):
    ‖A‖≤M*‖R‖^2:=by
  apply psd_norm_le_quadratic hA (mul_nonneg hM (sq_nonneg _))
  intro x
  have H:=h (R x)
  rw [hR] at H
  calc
    _≤M*‖R x‖^2:=H
    _≤M*(‖R‖*‖x‖)^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm x) 2) hM
    _=_:=by ring

abbrev MatrixPair (𝕜:Type*)(k:ℕ):=Matrix (Fin k) (Fin k) 𝕜 × Matrix (Fin k) (Fin k) 𝕜

def atomBox (U:EuclideanSpace 𝕜 (Fin k)→L[𝕜]H)
    (V:EuclideanSpace 𝕜 (Fin k)→L[𝕜]K)(M:ℝ):Set (MatrixPair 𝕜 k):=
  {Z | Z.1.PosSemidef ∧ Z.2.PosSemidef ∧ Z.1*Z.2=1 ∧
    (∀x:H,quadratic Z.1 (U.adjoint x)≤M*‖x‖^2) ∧
    (∀y:K,quadratic Z.2 (V.adjoint y)≤M*‖y‖^2)}

lemma atomBox_closed (U:EuclideanSpace 𝕜 (Fin k)→L[𝕜]H)
    (V:EuclideanSpace 𝕜 (Fin k)→L[𝕜]K)(M:ℝ):IsClosed (atomBox U V M):=by
  have he:atomBox U V M=
      (Prod.fst ⁻¹' {A:Matrix (Fin k) (Fin k) 𝕜|A.PosSemidef}) ∩
      (Prod.snd ⁻¹' {A:Matrix (Fin k) (Fin k) 𝕜|A.PosSemidef}) ∩
      ((fun Z:MatrixPair 𝕜 k=>Z.1*Z.2) ⁻¹' {1}) ∩
      (⋂x:H,{Z:MatrixPair 𝕜 k|quadratic Z.1 (U.adjoint x)≤M*‖x‖^2}) ∩
      (⋂y:K,{Z:MatrixPair 𝕜 k|quadratic Z.2 (V.adjoint y)≤M*‖y‖^2}):=by
    ext Z
    simp [atomBox,and_assoc]
  rw [he]
  apply IsClosed.inter
  · apply IsClosed.inter
    · apply IsClosed.inter
      · exact (isClosed_setOfPred_posSemidef.preimage continuous_fst).inter
          (isClosed_setOfPred_posSemidef.preimage continuous_snd)
      · exact isClosed_singleton.preimage (continuous_fst.mul continuous_snd)
    · exact isClosed_iInter fun x=>isClosed_Iic.preimage ((quadratic_continuous (U.adjoint x)).comp continuous_fst)
  · exact isClosed_iInter fun y=>isClosed_Iic.preimage ((quadratic_continuous (V.adjoint y)).comp continuous_snd)

lemma atomBox_compact (U:EuclideanSpace 𝕜 (Fin k)→L[𝕜]H)
    (V:EuclideanSpace 𝕜 (Fin k)→L[𝕜]K)(hU:Function.Injective U)(hV:Function.Injective V)
    {M:ℝ}(hM:0≤M):IsCompact (atomBox U V M):=by
  obtain ⟨R,hR⟩:=adjoint_right_inverse U hU
  obtain ⟨S,hS⟩:=adjoint_right_inverse V hV
  apply isCompact_iff_isClosed_bounded.mpr
  refine ⟨atomBox_closed U V M, (Metric.isBounded_closedBall (x:=(0:MatrixPair 𝕜 k))
    (r:=max (M*‖R‖^2) (M*‖S‖^2))).subset ?_⟩
  intro Z hZ
  change dist Z 0≤_
  rw [dist_zero_right,Prod.norm_def]
  exact max_le_max (norm_weight_bound U R hR hM hZ.1 hZ.2.2.2.1)
    (norm_weight_bound V S hS hM hZ.2.1 hZ.2.2.2.2)

end
end R450
