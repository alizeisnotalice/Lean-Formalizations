module

public import R450.MinimalFactors
public import R450.GaussianNormalization

@[expose] public section
namespace R450
open Matrix Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace Finset
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace Cardinal
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {𝕜:Type*}[RCLike 𝕜]
variable {n m:Type*}[Fintype n][Fintype m][DecidableEq n][DecidableEq m]
variable {ι:Type*}[Fintype ι][DecidableEq ι]
variable {k:ι→ℕ}

/-- Literal manuscript infimum over positive definite A, with B=A⁻¹. -/
def literalBalance (U:∀i,Matrix n (Fin (k i)) 𝕜)(V:∀i,Matrix m (Fin (k i)) 𝕜):ℝ:=
  sInf {c|∃A:Internal 𝕜 k,(∀i,(A i).PosDef) ∧ c=√(costA U A*costA V (fun i=>(A i)⁻¹))}

lemma literalBalance_eq (U:∀i,Matrix n (Fin (k i)) 𝕜)(V:∀i,Matrix m (Fin (k i)) 𝕜):
    literalBalance U V=balanceCost U V:=by
  unfold literalBalance balanceCost
  congr 1
  ext c
  constructor
  · rintro ⟨A,hA,rfl⟩
    exact ⟨(A,fun i=>(A i)⁻¹),admissible_of_posDef hA,rfl⟩
  · rintro ⟨Z,hZ,rfl⟩
    refine ⟨Z.1,fun i=>(admissible_posDef hZ i).1,?_⟩
    have he:Z.2=fun i=>(Z.1 i)⁻¹:=funext fun i=>(admissible_posDef hZ i).2.2
    simp [costGeom,he]

lemma actual_finite_zero (U:∀i,Matrix n (Fin (k i)) 𝕜)(V:∀i,Matrix m (Fin (k i)) 𝕜)
    (hzero:∀i,k i=0):
    balanceCost U V=0 ∧ cbNorm (fun i=>V i*(U i)ᴴ)=0 ∧
      ∀ρ σ,densityMass (fun i=>V i*(U i)ᴴ) ρ σ=0 ∧
      ∀A:Internal 𝕜 k,costA U A=0 ∧ costA V A=0:=by
  classical
  have hU:∀i,U i=0:=fun i=>Matrix.ext fun a j=>Fin.elim0 (Fin.cast (hzero i) j)
  have hV:∀i,V i=0:=fun i=>Matrix.ext fun a j=>Fin.elim0 (Fin.cast (hzero i) j)
  have hc (A:Internal 𝕜 k):costA U A=0 ∧ costA V A=0:=by simp [costA,leftSum,hU,hV]
  refine ⟨?_,?_,?_⟩
  · unfold balanceCost
    have he:costGeom U V '' {Z:WeightPair 𝕜 k|admissible Z}={0}:=by
      ext c
      constructor
      · rintro ⟨Z,hZ,rfl⟩
        simp [costGeom,(hc Z.1).1,(hc Z.2).2]
      · intro h
        have hc0:c=0:=h
        subst c
        exact ⟨((fun _=>1),(fun _=>1)),admissible_one,by simp [costGeom,(hc _).1,(hc _).2]⟩
    rw [he,csInf_singleton]
  · simp [cbNorm,hU,hV]
  · intro ρ σ
    refine ⟨?_,hc⟩
    simp [densityMass,hU,hV,traceNorm,msqrt,rtrace]

/-- Literal Theorem 2, also including the entirely zero family. -/
theorem actual_finite_balancing_literal [Nonempty n][Nonempty m]
    (U:∀i,Matrix n (Fin (k i)) 𝕜)(V:∀i,Matrix m (Fin (k i)) 𝕜)
    (hU:∀i,Function.Injective (U i).mulVec)(hV:∀i,Function.Injective (V i).mulVec):
    let T:=fun i=>V i*(U i)ᴴ
    let D:=literalBalance U V
    cbNorm T=ENNReal.ofReal D ∧
    (∃A:Internal 𝕜 k,(∀i,(A i).PosDef) ∧ costA U A=D ∧ costA V (fun i=>(A i)⁻¹)=D) ∧
    ∃ρ σ,Density ρ∧Density σ∧densityMass T ρ σ=D ∧
      ∀ρ' σ',Density ρ'→Density σ'→densityMass T ρ' σ'≤D:=by
  dsimp only
  rw [literalBalance_eq]
  by_cases hn:∃i,0<k i
  · obtain ⟨hCB,⟨Z,hZ,hZA,hZB⟩,hState⟩:=actual_finite_balancing U V hU hV hn
    refine ⟨hCB,⟨Z.1,fun i=>(admissible_posDef hZ i).1,hZA,?_⟩,hState⟩
    have he:Z.2=fun i=>(Z.1 i)⁻¹:=funext fun i=>(admissible_posDef hZ i).2.2
    rwa [he] at hZB
  · have hz:∀i,k i=0:=fun i=>Nat.eq_zero_of_not_pos (fun h=>hn ⟨i,h⟩)
    obtain ⟨hD,hCB,h⟩:=actual_finite_zero U V hz
    obtain ⟨ρ,hρ⟩:=density_nonempty (𝕜:=𝕜) (n:=n)
    obtain ⟨σ,hσ⟩:=density_nonempty (𝕜:=𝕜) (n:=m)
    refine ⟨by rw [hD,hCB,ENNReal.ofReal_zero],?_,ρ,σ,hρ,hσ,by rw [hD,(h ρ σ).1],?_⟩
    · refine ⟨fun _=>1,fun i=>Matrix.PosDef.one,?_ ,?_⟩
      · rw [hD]
        exact ((h ρ σ).2 _).1
      · rw [hD]
        exact ((h ρ σ).2 _).2
    · intro ρ' σ' hρ' hσ'
      rw [hD,(h ρ' σ').1]

lemma matrix_rank_eq_clm (A:Matrix m n 𝕜):
    A.rank=Module.finrank 𝕜 (matCLM A).toLinearMap.range:=
  Matrix.rank_eq_finrank_range_toLin A (EuclideanSpace.basisFun m 𝕜).toBasis (EuclideanSpace.basisFun n 𝕜).toBasis

/-- Existence of minimal actual matrix factorizations with precisely the
rank-sized internal space. -/
theorem actual_matrix_minimal (T:Matrix m n 𝕜):
    ∃U:Matrix n (Fin T.rank) 𝕜,∃V:Matrix m (Fin T.rank) 𝕜,
      Function.Injective U.mulVec ∧ Function.Injective V.mulVec ∧ T=V*Uᴴ:=by
  have hRank:Module.rank 𝕜 (matCLM T).toLinearMap.range≤(T.rank:Cardinal):=by
    rw [←Module.finrank_eq_rank,←matrix_rank_eq_clm]
  obtain ⟨p,hp,U,V,hU,hV,hT⟩:=actual_minimal_factors (matCLM T) hRank
  have he:T.rank=p:=by
    rw [matrix_rank_eq_clm,hT]
    exact minimal_factor_rank U V hU hV
  subst p
  let EU:Matrix n (Fin T.rank) 𝕜≃ₗ[𝕜](EuclideanSpace 𝕜 (Fin T.rank)→L[𝕜]EuclideanSpace 𝕜 n):=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  let EV:Matrix m (Fin T.rank) 𝕜≃ₗ[𝕜](EuclideanSpace 𝕜 (Fin T.rank)→L[𝕜]EuclideanSpace 𝕜 m):=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  let A:=EU.symm U
  let B:=EV.symm V
  have hA:matCLM A=U:=EU.apply_symm_apply _
  have hB:matCLM B=V:=EV.apply_symm_apply _
  refine ⟨A,B,?_,?_,?_⟩
  · intro x y h
    exact congrArg WithLp.ofLp (hU (show U (WithLp.toLp 2 x)=U (WithLp.toLp 2 y) by
      rw [←hA,matCLM_mulVec,matCLM_mulVec];simp only [WithLp.ofLp_toLp,h]))
  · intro x y h
    exact congrArg WithLp.ofLp (hV (show V (WithLp.toLp 2 x)=V (WithLp.toLp 2 y) by
      rw [←hB,matCLM_mulVec,matCLM_mulVec];simp only [WithLp.ofLp_toLp,h]))
  · apply (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).injective
    change matCLM T=matCLM (B*Aᴴ)
    apply ContinuousLinearMap.ext
    intro x
    rw [matCLM_comp,matCLM_adjoint,hA,hB,hT]
    rfl

end
end R450
