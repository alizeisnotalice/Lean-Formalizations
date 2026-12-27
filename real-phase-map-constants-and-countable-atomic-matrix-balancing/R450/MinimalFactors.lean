module

public import R450.CountableActual

@[expose] public section
namespace R450
open Matrix Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace Finset
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace Cardinal
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {𝕜:Type*}[RCLike 𝕜]
variable {H K:Type*}[NormedAddCommGroup H][InnerProductSpace 𝕜 H][CompleteSpace H]
  [NormedAddCommGroup K][InnerProductSpace 𝕜 K][CompleteSpace K]

/-- A finite-rank actual bounded operator admits a minimal injective pair,
including the zero-rank case, without separability of either Hilbert space. -/
theorem actual_minimal_factors (T:H→L[𝕜]K){r:ℕ}
    (hR:Module.rank 𝕜 T.toLinearMap.range≤(r:Cardinal)):
    ∃k:ℕ,k≤r ∧ ∃U:EuclideanSpace 𝕜 (Fin k)→L[𝕜]H,
      ∃V:EuclideanSpace 𝕜 (Fin k)→L[𝕜]K,
        Function.Injective U ∧ Function.Injective V ∧ T=V ∘L U.adjoint :=by
  let S:=T.toLinearMap.range
  letI:FiniteDimensional 𝕜 S:=Module.rank_lt_aleph0_iff.mp (hR.trans_lt Cardinal.natCast_lt_aleph0)
  letI:CompleteSpace S:=FiniteDimensional.completeSpace 𝕜 S
  let k:=Module.finrank 𝕜 S
  let b:=stdOrthonormalBasis 𝕜 S
  let J:EuclideanSpace 𝕜 (Fin k)→ₗᵢ[𝕜]K:=S.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let V:=J.toContinuousLinearMap
  let U:=T.adjoint ∘L V
  have hk:k≤r:=by
    have he:(k:Cardinal)=Module.rank 𝕜 S:=Module.finrank_eq_rank _ _
    exact_mod_cast he.le.trans hR
  have hv:Function.Injective V:=J.injective
  have hu:Function.Injective U:=by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hx':T.adjoint (V x)=0:=hx
    have hvR:V x∈T.toLinearMap.range:=(b.repr.symm x).2
    obtain ⟨y,hy⟩:=hvR
    have he:inner 𝕜 (V x) (V x)=0:=by
      have hz:inner 𝕜 (V x) (T y)=0:=by rw [←ContinuousLinearMap.adjoint_inner_left,hx',inner_zero_left]
      simpa only [hy] using (show inner 𝕜 (V x) (T.toLinearMap y)=0 from hz)
    have hzero:=inner_self_eq_zero.mp he
    exact hv (hzero.trans (map_zero V).symm)
  refine ⟨k,hk,U,V,hu,hv,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  let y:S:=⟨T x,LinearMap.mem_range_self T.toLinearMap x⟩
  have hy:V (b.repr y)=T x:=by simp [V,J,y]
  have hcomp:=LinearIsometry.adjoint_comp_self J
  have hc:V.adjoint (V (b.repr y))=b.repr y:=congrArg
    (fun L:EuclideanSpace 𝕜 (Fin k)→L[𝕜]EuclideanSpace 𝕜 (Fin k)=>L (b.repr y)) hcomp
  change T x=V (U.adjoint x)
  rw [show U.adjoint=V.adjoint ∘L T by simp [U,ContinuousLinearMap.adjoint_comp]]
  rw [ContinuousLinearMap.comp_apply,←hy,hc]

lemma minimal_factor_rank {k:ℕ}
    (U:EuclideanSpace 𝕜 (Fin k)→L[𝕜]H)(V:EuclideanSpace 𝕜 (Fin k)→L[𝕜]K)
    (hU:Function.Injective U)(hV:Function.Injective V):
    Module.finrank 𝕜 (V ∘L U.adjoint).toLinearMap.range=k:=by
  obtain ⟨R,hR⟩:=adjoint_right_inverse U hU
  have he:(V ∘L U.adjoint).toLinearMap.range=V.toLinearMap.range:=by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨U.adjoint y,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨R y,by change V (U.adjoint (R y))=V y;rw [hR]⟩
  rw [he,LinearMap.finrank_range_of_inj hV,finrank_euclideanSpace_fin]

lemma minimal_factor_rank_bound {k r:ℕ}
    (U:EuclideanSpace 𝕜 (Fin k)→L[𝕜]H)(V:EuclideanSpace 𝕜 (Fin k)→L[𝕜]K)
    (hU:Function.Injective U)(hV:Function.Injective V)
    (hR:Module.rank 𝕜 (V ∘L U.adjoint).toLinearMap.range≤(r:Cardinal)):k≤r:=by
  letI:FiniteDimensional 𝕜 (V ∘L U.adjoint).toLinearMap.range:=
    Module.rank_lt_aleph0_iff.mp (hR.trans_lt Cardinal.natCast_lt_aleph0)
  have he:=minimal_factor_rank U V hU hV
  rw [←he]
  exact_mod_cast (Module.finrank_eq_rank 𝕜 (V ∘L U.adjoint).toLinearMap.range).le.trans hR

theorem actual_countable_minimal_existence {r:ℕ}(T:ℕ→H→L[𝕜]K)
    (hR:∀i,Module.rank 𝕜 (T i).toLinearMap.range≤(r:Cardinal)):
    ∃k:ℕ→ℕ,(∀i,k i≤r) ∧ ∃U:∀i,EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]H,
      ∃V:∀i,EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]K,
        (∀i,Function.Injective (U i)) ∧ (∀i,Function.Injective (V i)) ∧ T=atomOperator U V:=by
  classical
  choose k hk U V hU hV hT using fun i=>actual_minimal_factors (T i) (hR i)
  exact ⟨k,hk,U,V,hU,hV,funext hT⟩

end
end R450
