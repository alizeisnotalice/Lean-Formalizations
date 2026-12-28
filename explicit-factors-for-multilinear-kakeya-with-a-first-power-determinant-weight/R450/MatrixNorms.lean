module

public import R450.MatrixCore

@[expose] public section
namespace R450
open Matrix Set Filter
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

variable {𝕜:Type*} [RCLike 𝕜]

section Hilbert
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- A Hilbert norm is detected by its real unit-vector pairings. -/
lemma norm_le_unit_re_inner (z:F) {M:ℝ}(hM:0≤M)
    (h:∀y:F,‖y‖=1→RCLike.re (inner 𝕜 y z)≤M):‖z‖≤M := by
  by_cases hz:z=0
  · simpa [hz] using hM
  let y:=(‖z‖:𝕜)⁻¹ • z
  have hy:‖y‖=1:=by
    unfold y
    rw [norm_smul,norm_inv,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have H:=h y hy
  have he:inner 𝕜 y z=(‖z‖:𝕜):=by
    unfold y
    rw [inner_smul_left,inner_self_eq_norm_sq_to_K,←RCLike.ofReal_pow,RCLike.conj_inv]
    simp only [RCLike.conj_ofReal,← RCLike.ofReal_inv,←RCLike.ofReal_mul]
    congr 1
    field_simp [norm_ne_zero_iff.mpr hz] <;> ring
  rwa [he,RCLike.ofReal_re] at H

lemma opNorm_le_unit_re_pair (T:E→L[𝕜]F){M:ℝ}(hM:0≤M)
    (h:∀x:E,∀y:F,‖x‖=1→‖y‖=1→RCLike.re (inner 𝕜 y (T x))≤M):
    ‖T‖≤M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro x
  by_cases hx:x=0
  · simp [hx]
  let v:=(‖x‖:𝕜)⁻¹ • x
  have hv:‖v‖=1:=by
    unfold v
    rw [norm_smul,norm_inv,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have he:(‖x‖:𝕜) • v=x:=by
    unfold v
    rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr hx),one_smul]
  have hV:=norm_le_unit_re_inner (𝕜:=𝕜) (T v) hM (fun y hy=>h v y hv hy)
  conv_lhs => rw [←he,map_smul,norm_smul,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hV (norm_nonneg x)).trans_eq (mul_comm _ _)

lemma unit_phase_alignment (z:𝕜):∃ a:𝕜,‖a‖=1 ∧ a*z=(‖z‖:𝕜) := by
  by_cases hz:z=0
  · exact ⟨1,by simp,by simp [hz]⟩
  let a:=star z/(‖z‖:𝕜)
  refine ⟨a,?_,?_⟩
  · unfold a
    rw [norm_div,norm_star,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hz)]
  · unfold a
    rw [mul_comm,←mul_div_assoc]
    change z*(starRingEnd 𝕜) z/(‖z‖:𝕜)=_
    rw [RCLike.mul_conj]
    field_simp [show (‖z‖:𝕜)≠0 by exact_mod_cast norm_ne_zero_iff.mpr hz] <;> ring

end Hilbert

variable {ι:Type*} [Fintype ι]
variable {n m:Type*}[Fintype n][Fintype m][DecidableEq n][DecidableEq m]

/-- Literal supremum of the spectral norms of all finite unimodular sums. -/
def phaseNorm (T:ι→Matrix m n 𝕜):ℝ≥0∞ :=
  ⨆ z:{z:ι→𝕜//∀i,‖z i‖=1}, ENNReal.ofReal ‖∑ i,z.1 i • T i‖

/-- Actual tensor amplification, using the Euclidean spectral norm on the
literal Kronecker product (with positive matrix level). -/
def cbNorm (T:ι→Matrix m n 𝕜):ℝ≥0∞ :=
  ⨆ l:{l:ℕ//0<l}, ⨆ W:{W:ι→Matrix (Fin l.1) (Fin l.1) 𝕜//∀i,‖W i‖≤1},
    ENNReal.ofReal ‖∑i,W.1 i ⊗ₖ T i‖

lemma phaseNorm_fin (T:ι→Matrix m n 𝕜):phaseNorm T<⊤ := by
  refine (show phaseNorm T≤ENNReal.ofReal (∑ i,‖T i‖) from ?_).trans_lt ENNReal.ofReal_lt_top
  apply iSup_le
  intro z
  apply ENNReal.ofReal_le_ofReal
  exact (norm_sum_le _ _).trans (by simp only [norm_smul,z.2,one_mul,le_refl])

lemma matCLM_mulVec (A:Matrix m n 𝕜) (x:EuclideanSpace 𝕜 n):
    matCLM A x=WithLp.toLp 2 (A*ᵥ(fun i=>x i)):=rfl

lemma matCLM_linear_sum (T:ι→Matrix m n 𝕜) (z:ι→𝕜) :
    matCLM (∑i,z i • T i)=∑i,z i • matCLM (T i) := by
  simp only [matCLM,map_sum,map_smul]

/-- The supremum over phases bounds every scalar pairing of the real operators. -/
lemma phase_pair_bound (T:ι→Matrix m n 𝕜) (x:EuclideanSpace 𝕜 n) (y:EuclideanSpace 𝕜 m) :
    ∑i,‖inner 𝕜 y (matCLM (T i) x)‖ ≤ (phaseNorm T).toReal*‖x‖*‖y‖ := by
  classical
  choose z hz he using (fun i:ι=>unit_phase_alignment (inner 𝕜 y (matCLM (T i) x)))
  have hEq : inner 𝕜 y (matCLM (∑i,z i • T i) x)=
      ((∑i,‖inner 𝕜 y (matCLM (T i) x)‖:ℝ):𝕜) := by
    rw [matCLM_linear_sum]
    simp [inner_sum,inner_smul_right]
    apply Finset.sum_congr rfl
    intro i hi
    exact he i
  have hh:‖∑i,z i • T i‖≤(phaseNorm T).toReal:=by
    rw [←ENNReal.toReal_ofReal (norm_nonneg (∑i,z i • T i))]
    apply ENNReal.toReal_mono (phaseNorm_fin T).ne
    exact le_iSup (fun z:{z:ι→𝕜//∀i,‖z i‖=1}=>ENNReal.ofReal ‖∑i,z.1 i•T i‖) ⟨z,hz⟩
  have h0:0≤∑i,‖inner 𝕜 y (matCLM (T i) x)‖:=Finset.sum_nonneg fun i _=>norm_nonneg _
  have h1:=norm_inner_le_norm (𝕜:=𝕜) y (matCLM (∑i,z i • T i) x)
  rw [hEq,RCLike.norm_ofReal,abs_of_nonneg h0] at h1
  calc
    _≤‖y‖*‖matCLM (∑i,z i • T i) x‖:=h1
    _≤‖y‖*(‖∑i,z i•T i‖*‖x‖):=mul_le_mul_of_nonneg_left
      ((matCLM (∑i,z i•T i)).le_opNorm x) (norm_nonneg _)
    _≤‖y‖*((phaseNorm T).toReal*‖x‖):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (norm_nonneg _)) (norm_nonneg _)
    _=_:=by ring

lemma phaseNorm_le_of_pair_bound (T:ι→Matrix m n 𝕜) {C:ℝ}(hC:0≤C)
    (h:∀x:EuclideanSpace 𝕜 n,∀y:EuclideanSpace 𝕜 m,‖x‖=1→‖y‖=1→
      ∑i,‖inner 𝕜 y (matCLM (T i) x)‖≤C):phaseNorm T≤ENNReal.ofReal C := by
  apply iSup_le
  intro z
  apply ENNReal.ofReal_le_ofReal
  apply opNorm_le_unit_re_pair (matCLM (∑ i,z.1 i • T i)) hC
  intro x y hx hy
  have he:inner 𝕜 y (matCLM (∑ i,z.1 i • T i) x)=∑i,z.1 i*inner 𝕜 y (matCLM (T i) x):=by
    rw [matCLM_linear_sum]
    simp [inner_sum,inner_smul_right]
  rw [he]
  apply (RCLike.re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  simpa only [norm_mul,z.2,one_mul] using h x y hx hy

end
end R450
