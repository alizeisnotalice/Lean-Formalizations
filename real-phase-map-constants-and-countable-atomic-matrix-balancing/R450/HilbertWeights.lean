module

public import R450.HilbertCompression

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
variable {ι:Type*}[Fintype ι][DecidableEq ι]
variable {k:ι→ℕ}
variable {n m:Type*}[Fintype n][Fintype m][DecidableEq n][DecidableEq m]

def quadratic (A:Matrix n n 𝕜)(x:EuclideanSpace 𝕜 n):ℝ:=
  RCLike.re (inner 𝕜 x (matCLM A x))

lemma quadratic_sqrt_norm {A:Matrix n n 𝕜}(hA:A.PosSemidef)(x:EuclideanSpace 𝕜 n):
    quadratic A x=‖matCLM (msqrt A) x‖^2:=by
  rw [norm_sq_eq_re_inner (𝕜:=𝕜)]
  unfold quadratic
  rw [←ContinuousLinearMap.adjoint_inner_right,←matCLM_adjoint,
    msqrt_hermitian,←matCLM_comp,msqrt_sq hA]

lemma quadratic_nonneg {A:Matrix n n 𝕜}(hA:A.PosSemidef)(x:EuclideanSpace 𝕜 n):
    0≤ quadratic A x:=by rw [quadratic_sqrt_norm hA];positivity

lemma quadratic_continuous (x:EuclideanSpace 𝕜 n):
    Continuous (fun A:Matrix n n 𝕜=>quadratic A x):=by
  unfold quadratic
  exact RCLike.continuous_re.comp (continuous_const.inner (continuous_matCLM.clm_apply continuous_const))

lemma quadratic_weight_transport (U:Matrix m n 𝕜)(A:Matrix n n 𝕜)(x:EuclideanSpace 𝕜 m):
    quadratic (U*A*Uᴴ) x=quadratic A (matCLM Uᴴ x):=by
  unfold quadratic
  rw [matCLM_comp,matCLM_comp,←ContinuousLinearMap.adjoint_inner_left,←matCLM_adjoint]

lemma quadratic_sum (A:ι→Matrix n n 𝕜)(x:EuclideanSpace 𝕜 n):
    quadratic (∑i,A i) x=∑i,quadratic (A i) x:=by
  unfold quadratic
  have he:matCLM (∑i,A i) x=∑i,matCLM (A i) x:=by simp [matCLM]
  rw [he,inner_sum]
  exact map_sum (RCLike.reLm (K:=𝕜)) _ _

lemma quadratic_norm_bound (A:Matrix n n 𝕜)(x:EuclideanSpace 𝕜 n):
    quadratic A x≤‖A‖*‖x‖^2:=by
  unfold quadratic
  calc
    _≤‖inner 𝕜 x (matCLM A x)‖:=RCLike.re_le_norm _
    _≤‖x‖*‖matCLM A x‖:=norm_inner_le_norm _ _
    _≤‖x‖*(‖A‖*‖x‖):=mul_le_mul_of_nonneg_left ((matCLM A).le_opNorm x) (norm_nonneg _)
    _=_:=by ring

lemma psd_norm_le_quadratic {A:Matrix n n 𝕜}(hA:A.PosSemidef){M:ℝ}(hM:0≤M)
    (h:∀x,quadratic A x≤M*‖x‖^2):‖A‖≤M:=by
  apply psd_norm_le_of_le_smul hA hM
  apply (psd_le_scalar_iff hA M).mpr
  intro i
  let v:=hA.isHermitian.eigenvectorBasis i
  have hv:‖v‖=1:=hA.isHermitian.eigenvectorBasis.orthonormal.norm_eq_one i
  have he:hA.isHermitian.eigenvalues i=quadratic A v:=by
    rw [hA.isHermitian.eigenvalues_eq i,quadratic,EuclideanSpace.inner_eq_star_dotProduct,matCLM_mulVec]
    simp [v,dotProduct_comm]
  rw [he]
  simpa only [hv,one_pow,mul_one] using h v

lemma compression_quadratic_norm_sum {U:∀i,EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]H}
    (B:FactorCompression U)(A:Internal 𝕜 k)(x:H):
    (∑i,quadratic (A i) ((U i).adjoint x))≤costA B.A A*‖x‖^2:=by
  let y:=B.J.toContinuousLinearMap.adjoint x
  simp_rw [compression_adjoint B _ x,←quadratic_weight_transport]
  rw [←quadratic_sum]
  exact (quadratic_norm_bound (leftSum B.A A) y).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (compression_proj_norm B x) 2) (norm_nonneg _))

/-- Genuine finite-dimensional compression and optimally bounded positive
matrix weights for finite-rank atoms on arbitrary (not necessarily separable)
Hilbert spaces. -/
theorem finite_hilbert_weights {r:ℕ}[NeZero r]
    (U:∀i,EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]H)
    (V:∀i,EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]K)
    (hU:∀i,Function.Injective (U i))(hV:∀i,Function.Injective (V i))
    (hr:∀i,k i≤r){C:ℝ}(hC:0≤C)
    (hPhase:∀z:ι→𝕜,(∀i,‖z i‖=1)→‖∑i,z i•(V i ∘L (U i).adjoint)‖≤C):
    ∃Z:WeightPair 𝕜 k,admissible Z ∧
      (∀x:H,∑i,quadratic (Z.1 i) ((U i).adjoint x)≤uniformConst 𝕜 r*C*‖x‖^2) ∧
      (∀y:K,∑i,quadratic (Z.2 i) ((V i).adjoint y)≤uniformConst 𝕜 r*C*‖y‖^2):=by
  have hM:0≤uniformConst 𝕜 r*C:=by
    have h1:=gammaMean_pos 𝕜 (by norm_num:0<1)
    have hr':=gammaMean_pos 𝕜 (Nat.pos_of_ne_zero (NeZero.ne r))
    unfold uniformConst
    positivity
  by_cases hn:∃i,0<k i
  · obtain ⟨A⟩:=factorCompression_exists U
    obtain ⟨B⟩:=factorCompression_exists V
    letI:NeZero A.d:=⟨(compression_dim_pos A hU hn).ne'⟩
    letI:NeZero B.d:=⟨(compression_dim_pos B hV hn).ne'⟩
    obtain ⟨hCB,⟨Z,hZ,hZA,hZB⟩,_⟩:=actual_finite_balancing A.A B.A
      (compression_injective A hU) (compression_injective B hV) hn
    have hRank (i:ι):(B.A i*(A.A i)ᴴ).rank≤r:=
      ((Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width (B.A i))).trans (hr i)
    have hph:=compression_phase_bound A B hC hPhase
    have hphR:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hph
    rw [ENNReal.toReal_ofReal hC] at hphR
    have hCb:=uniform_finite_upper (fun i=>B.A i*(A.A i)ᴴ) hRank
    rw [hCB] at hCb
    have hD:0≤balanceCost A.A B.A:=hZA ▸ costA_nonneg _ _
    have hB:balanceCost A.A B.A≤uniformConst 𝕜 r*C:=by
      have h1:=gammaMean_pos 𝕜 (by norm_num:0<1)
      have hr':=gammaMean_pos 𝕜 (Nat.pos_of_ne_zero (NeZero.ne r))
      have hU':0≤uniformConst 𝕜 r:=by unfold uniformConst;positivity
      have H:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hCb
      rw [ENNReal.toReal_ofReal hD,ENNReal.toReal_ofReal (mul_nonneg hU' ENNReal.toReal_nonneg)] at H
      exact H.trans (mul_le_mul_of_nonneg_left hphR hU')
    refine ⟨Z,hZ,?_,?_⟩
    · intro x
      apply (compression_quadratic_norm_sum A Z.1 x).trans
      rw [hZA]
      exact mul_le_mul_of_nonneg_right hB (sq_nonneg _)
    · intro y
      apply (compression_quadratic_norm_sum B Z.2 y).trans
      rw [hZB]
      exact mul_le_mul_of_nonneg_right hB (sq_nonneg _)
  · have hk:∀i,k i=0:=fun i=>Nat.eq_zero_of_not_pos (fun h=>hn ⟨i,h⟩)
    refine ⟨((fun _=>1),(fun _=>1)),admissible_one,?_,?_⟩
    · intro x
      have h0 (i:ι):(U i).adjoint x=0:=by ext j;exact Fin.elim0 (Fin.cast (hk i) j)
      simpa [h0,quadratic] using mul_nonneg hM (sq_nonneg ‖x‖)
    · intro y
      have h0 (i:ι):(V i).adjoint y=0:=by ext j;exact Fin.elim0 (Fin.cast (hk i) j)
      simpa [h0,quadratic] using mul_nonneg hM (sq_nonneg ‖y‖)

end
end R450
