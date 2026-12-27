module

public import R450.GaussianRank

@[expose] public section
namespace R450
open Matrix Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {𝕜:Type*} [RCLike 𝕜]

theorem gaussian_density_upper {d:ℕ}[NeZero d](ρ:Matrix (Fin d) (Fin d) 𝕜)(hρ:Density ρ):
    (∫x,‖matCLM (msqrt ρ) x‖ ∂gaussian 𝕜 (Fin d))≤gammaMean 𝕜 d/√(d:ℝ):=by
  let B:=msqrt ρ
  have hB:Bᴴ*B=ρ:=by rw [show Bᴴ=B from msqrt_hermitian _,show B=msqrt ρ from rfl,msqrt_sq hρ.1]
  have hH:=Matrix.isHermitian_conjTranspose_mul_self B
  have htr:∑i,hH.eigenvalues i=1:=by
    have hspec:Bᴴ*B=(hH.eigenvectorUnitary:Matrix (Fin d) (Fin d) 𝕜)*rdiag hH.eigenvalues*hH.eigenvectorUnitary.valᴴ:=by
      simpa only [rdiag,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def] using hH.spectral_theorem
    rw [←rtrace_rdiag (𝕜:=𝕜)]
    have he:hH.eigenvectorUnitary.valᴴ*hH.eigenvectorUnitary.val=1:=Unitary.coe_star_mul_self _
    rw [←one_mul (rdiag hH.eigenvalues:Matrix (Fin d) (Fin d) 𝕜),←he,←rtrace_mul_cycle,←hspec,hB,rtrace,hρ.2,RCLike.one_re]
  change (∫x,‖matCLM B x‖ ∂gaussian 𝕜 (Fin d))≤_
  rw [gaussian_spectral_length]
  exact gaussian_diagonal_upper _ (Matrix.eigenvalues_conjTranspose_mul_self_nonneg B) htr

def scalarRow {d:ℕ}(v:EuclideanSpace 𝕜 (Fin d)):Matrix (Fin 1) (Fin d) 𝕜:=
  fun _ i=>star (v i)

lemma scalarRow_gram {d:ℕ}(v:EuclideanSpace 𝕜 (Fin d))(hv:‖v‖=1):
    scalarRow v*(scalarRow v)ᴴ=1:=by
  ext i j
  have hij:i=j:=Subsingleton.elim _ _
  simp only [Matrix.mul_apply,scalarRow,Matrix.conjTranspose_apply,star_star,Matrix.one_apply,hij,ite_true]
  have hnorm: ∑i,star (v i)*v i=(‖v‖^2:ℝ):=by
    rw [RCLike.ofReal_pow,←inner_self_eq_norm_sq_to_K (𝕜:=𝕜),EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct,mul_comm]
  rw [hnorm,hv,one_pow,RCLike.ofReal_one]

lemma scalarRow_norm {d:ℕ}(v x:EuclideanSpace 𝕜 (Fin d)):
    ‖matCLM (scalarRow v) x‖=‖inner 𝕜 v x‖:=by
  rw [PiLp.norm_eq_of_L2]
  simp [matCLM_mulVec,scalarRow,Matrix.mulVec,dotProduct,EuclideanSpace.inner_eq_star_dotProduct,mul_comm]

/-- Exact scalar first moment for any vector, not just coordinate projections. -/
theorem gaussian_scalar_moment {d:ℕ}(v:EuclideanSpace 𝕜 (Fin d)):
    (∫x,‖inner 𝕜 v x‖ ∂gaussian 𝕜 (Fin d))=gammaMean 𝕜 1*‖v‖:=by
  by_cases hv:v=0
  · simp [hv]
  let u:EuclideanSpace 𝕜 (Fin d):=(‖v‖:𝕜)⁻¹ • v
  have hu:‖u‖=1:=by
    unfold u
    rw [norm_smul,norm_inv,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hvu:v=(‖v‖:𝕜) • u:=by
    unfold u
    rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr hv),one_smul]
  have hM:=gaussian_coisometry (scalarRow u) (scalarRow_gram u hu)
  have he: (∫x,‖inner 𝕜 u x‖ ∂gaussian 𝕜 (Fin d))=gammaMean 𝕜 1:=by
    unfold gammaMean
    rw [←hM.map_eq,integral_map hM.measurable.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    filter_upwards with x
    exact (scalarRow_norm u x).symm
  have hpoint (x:EuclideanSpace 𝕜 (Fin d)):‖inner 𝕜 v x‖=‖v‖*‖inner 𝕜 u x‖:=by
    conv_lhs => rw [hvu,inner_smul_left,norm_mul,RCLike.conj_ofReal,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg v)]
  simp_rw [hpoint]
  rw [integral_const_mul,he,mul_comm]

end
end R450
