module

public import R450.TraceNorm

@[expose] public section
namespace R450
open Matrix Set Filter Metric
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma density_norm_le_one {D:Matrix n n 𝕜} (hD:Density D) : ‖D‖≤1 := by
  have hs:∑i,hD.1.isHermitian.eigenvalues i=1 := by
    have h:=hD.1.isHermitian.trace_eq_sum_eigenvalues
    have hh:=congrArg RCLike.re (hD.2.symm.trans h)
    simp only [RCLike.one_re,← RCLike.reLm_coe,map_sum] at hh
    simpa [RCLike.reLm_coe] using hh.symm
  apply psd_norm_le_of_le_smul hD.1 zero_le_one
  apply (psd_le_scalar_iff hD.1 1).mpr
  intro i
  have hh:=Finset.single_le_sum (f:=hD.1.isHermitian.eigenvalues)
    (fun j _=>hD.1.eigenvalues_nonneg j) (Finset.mem_univ i)
  rwa [hs] at hh

theorem density_compact : IsCompact {D:Matrix n n 𝕜 | Density D} := by
  apply isCompact_iff_isClosed_bounded.mpr
  constructor
  · exact isClosed_setOfPred_posSemidef.inter
      (isClosed_singleton.preimage (show Continuous (fun D:Matrix n n 𝕜=>D.trace) by fun_prop))
  · refine Metric.isBounded_closedBall (x:=(0:Matrix n n 𝕜)) (r:=1) |>.subset ?_
    intro D hD
    show dist D (0:Matrix n n 𝕜)≤1
    rw [dist_zero_right]
    exact density_norm_le_one hD

theorem density_convex : Convex ℝ {D:Matrix n n 𝕜 | Density D} := by
  intro X hX Y hY a b ha hb hab
  have hx : (a • X).PosSemidef := hX.1.smul ha
  have hy : (b • Y).PosSemidef := hY.1.smul hb
  refine ⟨hx.add hy,?_⟩
  rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,hX.2,hY.2]
  rw [RCLike.real_smul_eq_coe_mul,RCLike.real_smul_eq_coe_mul,mul_one,mul_one,
    ←RCLike.ofReal_add,hab,RCLike.ofReal_one]

/-- A genuine trace-one PSD state reaches the operator norm of every PSD matrix. -/
theorem density_trace_attained [Nonempty n] {A:Matrix n n 𝕜} (hA:A.PosSemidef) :
    ∃ ρ:Matrix n n 𝕜,Density ρ ∧ rtrace (A*ρ)=‖A‖ := by
  classical
  let H:=hA.isHermitian
  let U:=H.eigenvectorUnitary
  let vals:n→ℝ:=H.eigenvalues
  obtain ⟨i,_,hi⟩:=Finset.exists_max_image Finset.univ vals Finset.univ_nonempty
  have hnorm:‖A‖=vals i := by
    apply le_antisymm
    · rw [psd_norm_spectral hA]
      apply (pi_norm_le_iff_of_nonneg (hA.eigenvalues_nonneg i)).mpr
      intro j
      simpa only [RCLike.norm_ofReal,abs_of_nonneg (hA.eigenvalues_nonneg j)] using hi j (Finset.mem_univ j)
    · have hh:=norm_le_pi_norm (fun j=>(vals j:𝕜)) i
      rw [←psd_norm_spectral hA] at hh
      exact (le_abs_self (vals i)).trans (by simpa only [RCLike.norm_ofReal] using hh)
  let e:n→ℝ:=fun j=>if j=i then 1 else 0
  let ρ:Matrix n n 𝕜:=(U:Matrix n n 𝕜)*rdiag e*Uᴴ
  have hU1:(U:Matrix n n 𝕜)ᴴ*U=1:=Unitary.coe_star_mul_self U
  have hU2:(U:Matrix n n 𝕜)*Uᴴ=1:=Unitary.coe_mul_star_self U
  have hρ:ρ.PosSemidef:=(rdiag_psd (𝕜:=𝕜) (a:=e) (fun j=>by unfold e;split <;> norm_num)).mul_mul_conjTranspose_same _
  have htr:ρ.trace=1 := by
    unfold ρ
    rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,hU1,Matrix.one_mul]
    simp [rdiag,Matrix.trace_diagonal,e,apply_ite]
  refine ⟨ρ,⟨hρ,htr⟩,?_⟩
  have hspec:A=(U:Matrix n n 𝕜)*rdiag vals*Uᴴ := by
    simpa only [rdiag,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,U,vals,Function.comp_def] using H.spectral_theorem
  rw [hnorm,hspec]
  unfold ρ
  calc
    rtrace ((U:Matrix n n 𝕜)*rdiag vals*Uᴴ*((U:Matrix n n 𝕜)*rdiag e*Uᴴ))
        =rtrace ((U:Matrix n n 𝕜)*rdiag vals*(Uᴴ*(U:Matrix n n 𝕜))*rdiag e*Uᴴ) := by simp only [Matrix.mul_assoc]
    _=rtrace (rdiag vals * (rdiag e:Matrix n n 𝕜)) := by
      rw [hU1,Matrix.mul_one,rtrace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,hU1,Matrix.one_mul]
    _=vals i := by rw [rdiag_mul,rtrace_rdiag];simp [e,mul_ite]

theorem density_nonempty [Nonempty n] : Set.Nonempty {D:Matrix n n 𝕜 | Density D} := by
  obtain ⟨D,hD,_⟩:=density_trace_attained (𝕜:=𝕜) (n:=n) (Matrix.PosSemidef.one)
  exact ⟨D,hD⟩

end
end R450
