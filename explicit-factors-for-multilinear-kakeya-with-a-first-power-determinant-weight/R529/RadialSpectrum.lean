module

public import R529.RadialUpdate

@[expose] public section
namespace R529
open Set MeasureTheory Filter Finset Matrix
open scoped Topology NNReal ENNReal BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

variable {n d:ℕ}

lemma eigenvector_clm {M:RadialMatrix n d}(hM:M.IsHermitian)(i:Mono n d):
    R450.matCLM M (hM.eigenvectorBasis i)=hM.eigenvalues i • hM.eigenvectorBasis i:=by
  rw [R450.matCLM_mulVec]
  have he:=hM.mulVec_eigenvectorBasis i
  ext j
  exact congrFun he j

lemma eigenvector_norm {M:RadialMatrix n d}(hM:M.IsHermitian)(i:Mono n d):
    ‖hM.eigenvectorBasis i‖=1:=hM.eigenvectorBasis.orthonormal.1 i

lemma gram_eigenvalue_norm (A:RadialMatrix n d)(i:Mono n d):
    ‖R450.matCLM A ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorBasis i)‖^2 =
      (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i:=by
  let H:=Matrix.isHermitian_conjTranspose_mul_self A
  let v:=H.eigenvectorBasis i
  have hE:=eigenvector_clm H i
  change R450.matCLM (Aᴴ*A) v=H.eigenvalues i • v at hE
  have h: inner ℝ (R450.matCLM A v) (R450.matCLM A v)=inner ℝ (R450.matCLM (Aᴴ*A) v) v:=by
    rw [radial_matCLM_comp,radial_matCLM_adjoint,ContinuousLinearMap.adjoint_inner_left]
  have hv:‖v‖=1:=eigenvector_norm H i
  rw [hE,real_inner_smul_left] at h
  simp only [real_inner_self_eq_norm_sq,hv,one_pow,mul_one] at h
  exact h

lemma gram_eigenvalue_pos (A:RadialMatrix n d)(hA:IsUnit A)(i:Mono n d):
    0<(Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i:=by
  rw [←gram_eigenvalue_norm]
  have hv:(Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorBasis i≠0:=by
    intro h
    have hh:=eigenvector_norm (Matrix.isHermitian_conjTranspose_mul_self A) i
    rw [h,norm_zero] at hh;norm_num at hh
  have hAv:R450.matCLM A ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorBasis i)≠0:=by
    intro he
    apply hv
    apply radial_matCLM_injective A hA
    simpa using he
  exact sq_pos_of_pos (norm_pos_iff.mpr hAv)

lemma gram_eigenvector_bound (A:RadialMatrix n d)(hA:IsUnit A)(i:Mono n d)(b:CoeffSpace n d):
    (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i*
      |inner ℝ ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorBasis i) b|^2≤
      ‖R450.matCLM A b‖^2:=by
  let H:=Matrix.isHermitian_conjTranspose_mul_self A
  let v:=H.eigenvectorBasis i
  let lam:=H.eigenvalues i
  have hlam:0<lam:=gram_eigenvalue_pos A hA i
  have hAv:‖R450.matCLM A v‖^2=lam:=gram_eigenvalue_norm A i
  have h:inner ℝ (R450.matCLM A v) (R450.matCLM A b)=lam*inner ℝ v b:=by
    rw [←ContinuousLinearMap.adjoint_inner_left,←radial_matCLM_adjoint,←radial_matCLM_comp,eigenvector_clm H i,real_inner_smul_left]
  have hCS:=norm_inner_le_norm (𝕜:=ℝ) (R450.matCLM A v) (R450.matCLM A b)
  rw [h,Real.norm_eq_abs,abs_mul,abs_of_pos hlam] at hCS
  have hCS2:=pow_le_pow_left₀ (by positivity) hCS 2
  rw [mul_pow,mul_pow,hAv] at hCS2
  change lam*|inner ℝ v b|^2≤_
  apply (le_of_mul_le_mul_left ?_ hlam)
  nlinarith only [hCS2]

lemma gram_logdet_bound (A:RadialMatrix n d)(hA:IsUnit A)(i:Mono n d)
    (hi:∀j,(Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues j≤
      (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i):
    (2:ℝ)*Real.log |A.det|≤(monoCount n d:ℝ)*
      Real.log ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i):=by
  let H:=Matrix.isHermitian_conjTranspose_mul_self A
  have hDet:A.det≠0:=isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hA)
  have hProd:(Aᴴ*A).det=∏j,H.eigenvalues j:=by simpa using H.det_eq_prod_eigenvalues
  have he:|A.det|^2=∏j,H.eigenvalues j:=by
    rw [←hProd,Matrix.det_mul,Matrix.det_conjTranspose,star_trivial,sq_abs,pow_two]
  have hLog:=congrArg Real.log he
  rw [Real.log_pow,Real.log_prod (fun j _=>(gram_eigenvalue_pos A hA j).ne')] at hLog
  norm_num at hLog
  rw [Real.log_abs,hLog]
  apply (Finset.sum_le_sum (g:=fun _:Mono n d=>Real.log (H.eigenvalues i)) (fun j hj=>?_)).trans_eq
    (by simp [monoCount,nsmul_eq_mul])
  exact Real.log_le_log (gram_eigenvalue_pos A hA j) (hi j)

theorem gram_max_eigenvector (A:RadialMatrix n d)(hA:IsUnit A):
    ∃v:CoeffSpace n d,∃lam:ℝ,‖v‖=1 ∧ 0<lam ∧
      (∀b:CoeffSpace n d,lam*|inner ℝ v b|^2≤‖R450.matCLM A b‖^2) ∧
      2*Real.log |A.det|≤(monoCount n d:ℝ)*Real.log lam:=by
  letI:Nonempty (Mono n d):=⟨constantMono n d⟩
  let H:=Matrix.isHermitian_conjTranspose_mul_self A
  obtain ⟨i,hi,hmax⟩:=Finset.exists_max_image Finset.univ H.eigenvalues Finset.univ_nonempty
  exact ⟨H.eigenvectorBasis i,H.eigenvalues i,eigenvector_norm H i,gram_eigenvalue_pos A hA i,
    gram_eigenvector_bound A hA i,gram_logdet_bound A hA i (fun j=>hmax j (Finset.mem_univ _))⟩

end
end R529
