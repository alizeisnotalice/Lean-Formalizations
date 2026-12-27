module

public import R450.MatrixCore

@[expose] public section
namespace R450
open Matrix Set Filter
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

variable {𝕜 : Type*} [RCLike 𝕜]
variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]

/-- Real diagonal matrix in either scalar field. -/
def rdiag (v:n→ℝ) : Matrix n n 𝕜 := Matrix.diagonal (fun i=>(v i:𝕜))

lemma rdiag_mul (a b:n→ℝ) :
    (rdiag a:Matrix n n 𝕜)*rdiag b=rdiag (fun i=>a i*b i) := by
  simp [rdiag,Matrix.diagonal_mul_diagonal]

lemma rdiag_hermitian (a:n→ℝ) : (rdiag a:Matrix n n 𝕜)ᴴ=rdiag a := by
  simp [rdiag, Matrix.diagonal_conjTranspose, RCLike.star_def]

lemma rdiag_psd {a:n→ℝ} (ha:∀i,0≤a i) :
    (rdiag a:Matrix n n 𝕜).PosSemidef := by
  exact Matrix.posSemidef_diagonal_iff.mpr (fun i=>RCLike.nonneg_iff.mpr ⟨by simpa using ha i,by simp⟩)

lemma rdiag_norm_le {a:n→ℝ} {M:ℝ} (hM:0≤M) (ha:∀i,|a i|≤M) :
    ‖(rdiag a:Matrix n n 𝕜)‖≤M := by
  unfold rdiag
  rw [Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hM).mpr (fun i=>by simpa using ha i)

lemma rtrace_rdiag (a:n→ℝ) : rtrace (rdiag a:Matrix n n 𝕜)=∑i,a i :=
  rtrace_diagonal a

lemma traceNorm_spectral (B:Matrix m n 𝕜) :
    traceNorm B = ∑ i,Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self B).eigenvalues i) := by
  classical
  unfold traceNorm msqrt
  rw [CFC.sqrt_eq_cfc,cfc_nnreal_eq_real _ _ (Matrix.posSemidef_conjTranspose_mul_self B).nonneg, (Matrix.isHermitian_conjTranspose_mul_self B).cfc_eq]
  simp only [Matrix.IsHermitian.cfc, Real.coe_sqrt,Real.coe_toNNReal',
    Unitary.conjStarAlgAut_apply]
  rw [rtrace_mul_cycle,Unitary.coe_star_mul_self,one_mul]
  change rtrace (rdiag (fun i=>Real.sqrt (max ((Matrix.isHermitian_conjTranspose_mul_self B).eigenvalues i) 0)):Matrix n n 𝕜) = _
  rw [rtrace_rdiag]
  simp_rw [max_eq_left (Matrix.eigenvalues_conjTranspose_mul_self_nonneg B _)]

lemma right_unitary_norm (A:Matrix m n 𝕜) (U:unitary (Matrix n n 𝕜)) :
    ‖A*(U:Matrix n n 𝕜)‖=‖A‖ := by
  rw [← Matrix.l2_opNorm_conjTranspose (A*(U:Matrix n n 𝕜)),
    Matrix.conjTranspose_mul,← Matrix.star_eq_conjTranspose,← Unitary.coe_star,
    norm_unitary_mul,Matrix.l2_opNorm_conjTranspose]

lemma zero_column_of_gram_diag {B:Matrix m n 𝕜} {i:n}
    (h:(Bᴴ*B) i i=0) : ∀ j,B j i=0 := by
  have hsum:∑j:m,‖B j i‖^2=0 := by
    have hh := congrArg RCLike.re h
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,RCLike.star_def,
      ← RCLike.reLm_coe,map_sum,RCLike.conj_mul,map_zero] at hh
    simpa [RCLike.reLm_coe] using hh
  intro j
  have hh := Finset.single_le_sum (f:=fun j:m=>‖B j i‖^2)
    (fun _ _=>sq_nonneg _) (Finset.mem_univ j)
  rw [hsum] at hh
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (B j i)])

/-- Actual (possibly singular) rectangular polar construction by
diagonalizing BᴴB and normalizing only its nonzero columns. -/
theorem matrix_svd_partial (B:Matrix m n 𝕜) :
    ∃ (Q:unitary (Matrix n n 𝕜)) (F:Matrix m n 𝕜) (s:n→ℝ),
      (∀ i,0≤s i) ∧ ‖F‖≤1 ∧
      B=F*(rdiag s:Matrix n n 𝕜)*(Q:Matrix n n 𝕜)ᴴ ∧
      Fᴴ*F=rdiag (fun i=>if s i=0 then 0 else 1) ∧
      msqrt (Bᴴ*B)=(Q:Matrix n n 𝕜)*rdiag s*(Q:Matrix n n 𝕜)ᴴ ∧
      traceNorm B=∑ i,s i := by
  classical
  let H:=Matrix.isHermitian_conjTranspose_mul_self B
  let Q:=H.eigenvectorUnitary
  let s:n→ℝ:=fun i=>Real.sqrt (H.eigenvalues i)
  let X:=B*(Q:Matrix n n 𝕜)
  let D:Matrix n n 𝕜:=rdiag (fun i=>s i)
  let E:Matrix n n 𝕜:=rdiag (fun i=>(s i)⁻¹)
  have hs:∀i,0≤s i:=fun i=>Real.sqrt_nonneg _
  have hsq:∀i,s i*s i=H.eigenvalues i:=fun i=>Real.mul_self_sqrt (Matrix.eigenvalues_conjTranspose_mul_self_nonneg B i)
  have hQ1 : (Q:Matrix n n 𝕜)ᴴ*Q=1 := Unitary.coe_star_mul_self Q
  have hQ2 : (Q:Matrix n n 𝕜)*Qᴴ=1 := Unitary.coe_mul_star_self Q
  have hspec : Bᴴ*B=(Q:Matrix n n 𝕜)*rdiag (fun i=>H.eigenvalues i)*Qᴴ := by
    simpa only [rdiag,Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,Q,Function.comp_def] using H.spectral_theorem
  have hX : Xᴴ*X=rdiag (fun i=>s i*s i) := by
    simp only [X,Matrix.conjTranspose_mul]
    rw [← Matrix.mul_assoc,Matrix.mul_assoc ((Q:Matrix n n 𝕜)ᴴ),hspec,
      ← Matrix.mul_assoc ((Q:Matrix n n 𝕜)ᴴ),← Matrix.mul_assoc ((Q:Matrix n n 𝕜)ᴴ),
      hQ1,one_mul,Matrix.mul_assoc,hQ1]
    simp [one_mul,mul_one,hsq]
  let F:=X*E
  have hE:Eᴴ=E:=rdiag_hermitian _
  have hF:Fᴴ*F=rdiag (fun i=>if s i=0 then 0 else 1) := by
    simp only [F,Matrix.conjTranspose_mul,hE]
    calc
      E*Xᴴ*(X*E)=E*(Xᴴ*X)*E := by simp only [Matrix.mul_assoc]
      _=rdiag (fun i=>if s i=0 then 0 else 1) := by
        rw [hX,show E=rdiag (fun i=>(s i)⁻¹) from rfl,rdiag_mul,rdiag_mul]
        congr 1
        funext i
        by_cases h:s i=0
        · simp [h]
        · rw [if_neg h,← mul_assoc (s i)⁻¹ (s i) (s i),inv_mul_cancel₀ h,one_mul,mul_inv_cancel₀ h]
  have hFn:‖F‖≤1 := by
    have hh : ‖Fᴴ*F‖≤1 := by
      rw [hF]
      apply rdiag_norm_le zero_le_one
      intro i
      split <;> norm_num
    rw [Matrix.l2_opNorm_conjTranspose_mul_self] at hh
    nlinarith [norm_nonneg F]
  have hFD:F*D=X := by
    rw [show F=X*E from rfl,Matrix.mul_assoc]
    ext j i
    simp only [D,E,rdiag,Matrix.diagonal_mul_diagonal,Matrix.mul_diagonal]
    by_cases hi:s i=0
    · have hz:(Xᴴ*X) i i=0:=by rw [hX];simp [rdiag,hi]
      simp [hi,zero_column_of_gram_diag hz j]
    · simp [hi, inv_mul_cancel₀]
  have hB:B=F*D*(Q:Matrix n n 𝕜)ᴴ := by
    rw [hFD,show X=B*(Q:Matrix n n 𝕜) from rfl,Matrix.mul_assoc,hQ2,Matrix.mul_one]
  have hSQ : msqrt (Bᴴ*B)=(Q:Matrix n n 𝕜)*D*Qᴴ := by
    apply msqrt_unique ((rdiag_psd hs).mul_mul_conjTranspose_same _)
    calc
      (Q:Matrix n n 𝕜)*D*Qᴴ*((Q:Matrix n n 𝕜)*D*Qᴴ)
          = (Q:Matrix n n 𝕜)*D*(Qᴴ*(Q:Matrix n n 𝕜))*D*Qᴴ := by simp only [Matrix.mul_assoc]
      _=(Q:Matrix n n 𝕜)*(D*D)*Qᴴ := by rw [hQ1,Matrix.mul_one,Matrix.mul_assoc (Q:Matrix n n 𝕜) D D]
      _=Bᴴ*B := by rw [show D*D=rdiag (fun i=>H.eigenvalues i) by rw [show D=rdiag s from rfl,rdiag_mul];simp [hsq],← hspec]
  refine ⟨Q,F,s,hs,hFn,hB,hF,hSQ,?_⟩
  unfold traceNorm
  rw [hSQ,rtrace_mul_cycle,hQ1,one_mul]
  exact rtrace_rdiag s

/-- Trace-norm duality against every genuine rectangular operator contraction. -/
theorem traceNorm_dual_bound (B W:Matrix m n 𝕜) (hW:‖W‖≤1) :
    rtrace (Wᴴ*B) ≤ traceNorm B := by
  obtain ⟨Q,F,s,hs,hF,hB,_,_,htr⟩:=matrix_svd_partial B
  let L:Matrix n n 𝕜:=(Q:Matrix n n 𝕜)ᴴ*Wᴴ*F
  have hL:‖L‖≤1 := by
    unfold L
    exact (Matrix.l2_opNorm_mul _ _).trans <| by
      have hh := Matrix.l2_opNorm_mul ((Q:Matrix n n 𝕜)ᴴ) Wᴴ
      rw [Matrix.l2_opNorm_conjTranspose,Matrix.l2_opNorm_conjTranspose] at hh
      have hq:=CStarRing.norm_coe_unitary_le_one Q
      have ha:‖(Q:Matrix n n 𝕜)ᴴ*Wᴴ‖≤1 :=
        hh.trans (mul_le_one₀ hq (norm_nonneg _) hW)
      exact mul_le_one₀ ha (norm_nonneg _) hF
  rw [htr]
  calc
    rtrace (Wᴴ*B)=rtrace (L*rdiag s) := by
      rw [hB]
      rw [← Matrix.mul_assoc (Wᴴ) (F*(rdiag s:Matrix n n 𝕜)) ((Q:Matrix n n 𝕜)ᴴ),
        ← Matrix.mul_assoc (Wᴴ) F (rdiag s:Matrix n n 𝕜),rtrace_mul_comm]
      unfold L
      simp only [Matrix.mul_assoc]
    _≤∑i,s i := by
      unfold rtrace
      simp only [Matrix.trace,Matrix.diag,Matrix.mul_diagonal,rdiag,← RCLike.reLm_coe,map_sum,RCLike.reLm_coe]
      apply Finset.sum_le_sum
      intro i _
      rw [RCLike.mul_re]
      simp only [RCLike.ofReal_re,RCLike.ofReal_im,mul_zero,sub_zero]
      have hir:(RCLike.re (L i i))≤1:=
        (RCLike.re_le_norm _).trans ((Matrix.norm_apply_le_l2_opNorm L i i).trans hL)
      nlinarith [mul_le_mul_of_nonneg_right hir (hs i)]

theorem traceNorm_dual_attained (B:Matrix m n 𝕜) :
    ∃ W:Matrix m n 𝕜, ‖W‖≤1 ∧ Wᴴ*B=msqrt (Bᴴ*B) := by
  obtain ⟨Q,F,s,hs,hF,hB,hGram,hSQ,_⟩:=matrix_svd_partial B
  refine ⟨F*(Q:Matrix n n 𝕜)ᴴ,?_,?_⟩
  · exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_one₀ hF (norm_nonneg _) (by simpa [Matrix.l2_opNorm_conjTranspose] using CStarRing.norm_coe_unitary_le_one Q))
  · rw [hSQ]
    have h : (rdiag (fun i=>if s i=0 then 0 else 1):Matrix n n 𝕜)*rdiag s=rdiag s := by
      rw [rdiag_mul]
      congr 1
      funext i
      split <;> simp_all
    conv_lhs => rw [hB,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      (Q:Matrix n n 𝕜)*Fᴴ*(F*rdiag s*Qᴴ) =
          (Q:Matrix n n 𝕜)*(Fᴴ*F*rdiag s)*Qᴴ := by simp only [Matrix.mul_assoc]
      _=(Q:Matrix n n 𝕜)*rdiag s*Qᴴ := by rw [hGram,h]

end
end R450
