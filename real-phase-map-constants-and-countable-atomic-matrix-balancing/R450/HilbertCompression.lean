module

public import R450.SharpSupremum
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section
namespace R450
open Matrix Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {𝕜:Type*}[RCLike 𝕜]
variable {H K:Type*}[NormedAddCommGroup H][InnerProductSpace 𝕜 H][CompleteSpace H]
  [NormedAddCommGroup K][InnerProductSpace 𝕜 K][CompleteSpace K]
variable {ι:Type*}[Fintype ι]
variable {k:ι→ℕ}

structure FactorCompression (U:∀i,EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]H) where
  d:ℕ
  J:EuclideanSpace 𝕜 (Fin d)→ₗᵢ[𝕜]H
  A:∀i,Matrix (Fin d) (Fin (k i)) 𝕜
  exact_factor:∀i,U i=J.toContinuousLinearMap ∘L matCLM (A i)

lemma factorCompression_exists (U:∀i,EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]H):
    Nonempty (FactorCompression U):=by
  classical
  let f:((i:ι)×Fin (k i))→H:=fun p=>U p.1 (EuclideanSpace.single p.2 1)
  let S:=Submodule.span 𝕜 (Set.range f)
  letI:FiniteDimensional 𝕜 S:=FiniteDimensional.span_of_finite 𝕜 (Set.finite_range f)
  letI:CompleteSpace S:=FiniteDimensional.complete 𝕜 S
  let d:=Module.finrank 𝕜 S
  let b:=stdOrthonormalBasis 𝕜 S
  let J:EuclideanSpace 𝕜 (Fin d)→ₗᵢ[𝕜]H:=S.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  have hmem (i:ι)(x:EuclideanSpace 𝕜 (Fin (k i))):U i x∈S:=by
    have he:= (EuclideanSpace.basisFun (Fin (k i)) 𝕜).sum_repr x
    rw [←he,map_sum]
    apply Submodule.sum_mem
    intro j hj
    rw [map_smul]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    simpa [f,EuclideanSpace.basisFun_apply] using Set.mem_range_self (f:=f) ⟨i,j⟩
  have hJ (i:ι)(x:EuclideanSpace 𝕜 (Fin (k i))):
      J.toContinuousLinearMap (J.toContinuousLinearMap.adjoint (U i x))=U i x:=by
    let z:S:=⟨U i x,hmem i x⟩
    have he:J (b.repr z)=U i x:=by simp [J,z]
    have hcomp:=LinearIsometry.adjoint_comp_self J
    rw [←he]
    exact congrArg J (congrArg (fun L:EuclideanSpace 𝕜 (Fin d)→L[𝕜]EuclideanSpace 𝕜 (Fin d)=>L (b.repr z)) hcomp)
  let E (i:ι):Matrix (Fin d) (Fin (k i)) 𝕜≃ₗ[𝕜](EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]EuclideanSpace 𝕜 (Fin d)):=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  let A:=fun i:ι=>(E i).symm (J.toContinuousLinearMap.adjoint ∘L U i)
  have hc (i:ι):matCLM (A i)= J.toContinuousLinearMap.adjoint ∘L U i:=(E i).apply_symm_apply _
  refine ⟨⟨d,J,A,?_⟩⟩
  intro i
  apply ContinuousLinearMap.ext
  intro x
  rw [hc]
  exact (hJ i x).symm

lemma compression_injective {U:∀i,EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]H}(B:FactorCompression U)
    (hU:∀i,Function.Injective (U i))(i:ι):
    Function.Injective (B.A i).mulVec:=by
  intro x y h
  have he:matCLM (B.A i) (WithLp.toLp 2 x)=matCLM (B.A i) (WithLp.toLp 2 y):=by
    simp only [matCLM_mulVec,WithLp.ofLp_toLp,h]
  have hxy:=hU i (show U i (WithLp.toLp 2 x)=U i (WithLp.toLp 2 y) by rw [B.exact_factor i];exact congrArg B.J he)
  exact congrArg WithLp.ofLp hxy

lemma compression_dim_pos {U:∀i,EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]H}(B:FactorCompression U)
    (hU:∀i,Function.Injective (U i))(hn:∃i,0<k i):0<B.d:=by
  obtain ⟨i,hi⟩:=hn
  by_contra! h
  have hz:B.d=0:=by omega
  have hM:=compression_injective B hU i
  have hEq:(B.A i)*ᵥ(fun _=>1)=(B.A i)*ᵥ(fun _=>0):=by
    funext j
    exact (Fin.elim0 (Fin.cast hz j))
  have he:=congrFun (hM hEq) (⟨0,hi⟩:Fin (k i))
  exact one_ne_zero he

lemma compression_adjoint {U:∀i,EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]H}
    (B:FactorCompression U)(i:ι)(x:H):
    (U i).adjoint x=matCLM (B.A i)ᴴ (B.J.toContinuousLinearMap.adjoint x):=by
  rw [B.exact_factor i,ContinuousLinearMap.adjoint_comp,matCLM_adjoint]
  rfl

lemma compression_proj_norm {U:∀i,EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]H}
    (B:FactorCompression U)(x:H):‖B.J.toContinuousLinearMap.adjoint x‖≤‖x‖:=by
  have h:=B.J.toContinuousLinearMap.adjoint.le_opNorm x
  have hn:‖B.J.toContinuousLinearMap.adjoint‖=‖B.J.toContinuousLinearMap‖:=
    ContinuousLinearMap.adjoint.norm_map _
  rw [hn] at h
  exact h.trans (by simpa using mul_le_mul_of_nonneg_right B.J.norm_toContinuousLinearMap_le (norm_nonneg x))

lemma compression_atom {U:∀i,EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]H}
    {V:∀i,EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]K}
    (A:FactorCompression U)(B:FactorCompression V)(i:ι):
    V i ∘L (U i).adjoint = B.J.toContinuousLinearMap ∘L matCLM (B.A i*(A.A i)ᴴ) ∘L A.J.toContinuousLinearMap.adjoint:=by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.comp_apply,compression_adjoint A i,B.exact_factor i]
  simp only [ContinuousLinearMap.comp_apply,matCLM_comp]

lemma compression_phase_bound {U:∀i,EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]H}
    {V:∀i,EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]K}
    (A:FactorCompression U)(B:FactorCompression V){C:ℝ}(hC:0≤C)
    (h:∀z:ι→𝕜,(∀i,‖z i‖=1)→‖∑i,z i•(V i ∘L (U i).adjoint)‖≤C):
    phaseNorm (fun i=>B.A i*(A.A i)ᴴ)≤ENNReal.ofReal C:=by
  apply iSup_le
  intro z
  apply ENNReal.ofReal_le_ofReal
  apply opNorm_le_unit_re_pair (matCLM (∑i,z.1 i•(B.A i*(A.A i)ᴴ))) hC
  intro x y hx hy
  let x':=A.J x
  let y':=B.J y
  have hAdd:matCLM (∑i,z.1 i•(B.A i*(A.A i)ᴴ)) x=∑i,z.1 i•matCLM (B.A i*(A.A i)ᴴ) x:=by
    rw [matCLM_linear_sum]
    simp
  have hAtom (i:ι): (V i ∘L (U i).adjoint) x'=B.J (matCLM (B.A i*(A.A i)ᴴ) x):=by
    rw [compression_atom A B i]
    have hcomp:=LinearIsometry.adjoint_comp_self A.J
    have hh:A.J.toContinuousLinearMap.adjoint x'=x:=congrArg (fun L:EuclideanSpace 𝕜 (Fin A.d)→L[𝕜]EuclideanSpace 𝕜 (Fin A.d)=>L x) hcomp
    simp only [ContinuousLinearMap.comp_apply,hh]
    rfl
  have hPair:inner 𝕜 y (matCLM (∑i,z.1 i•(B.A i*(A.A i)ᴴ)) x)=
      inner 𝕜 y' ((∑i,z.1 i•(V i ∘L (U i).adjoint)) x'):=by
    rw [hAdd]
    have he: (∑i,z.1 i•(V i ∘L (U i).adjoint)) x'=∑i,z.1 i•((V i ∘L (U i).adjoint) x'):=by simp
    rw [he]
    simp_rw [hAtom]
    have hsum:B.J (∑i,z.1 i•matCLM (B.A i*(A.A i)ᴴ) x)=∑i,z.1 i•B.J (matCLM (B.A i*(A.A i)ᴴ) x):=by
      simp only [map_sum,map_smul]
    rw [←hsum]
    exact (B.J.inner_map_map _ _).symm
  rw [hPair]
  apply (RCLike.re_le_norm _).trans
  apply (norm_inner_le_norm (𝕜:=𝕜) _ _).trans
  have hx':‖x'‖=1:=(A.J.norm_map x).trans hx
  have hy':‖y'‖=1:=(B.J.norm_map y).trans hy
  rw [hy',one_mul]
  exact ((∑i,z.1 i•(V i ∘L (U i).adjoint)).le_opNorm x').trans (by rw [hx',mul_one];exact h z.1 z.2)

end
end R450
