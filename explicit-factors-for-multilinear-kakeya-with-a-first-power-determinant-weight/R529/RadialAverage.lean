module

public import R529.RadialSpectrum

@[expose] public section
namespace R529
open Set MeasureTheory Filter Finset Matrix
open scoped Topology NNReal ENNReal BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

variable {n d:ℕ}

lemma unitary_clm_norm (U:unitary (RadialMatrix n d))(x:CoeffSpace n d):
    ‖R450.matCLM U.val x‖=‖x‖:=by
  have hU:U.valᴴ*U.val=1:=by rw [←Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have H:‖R450.matCLM U.val x‖^2=‖x‖^2:=by
    rw [←real_inner_self_eq_norm_sq,←ContinuousLinearMap.adjoint_inner_left,←radial_matCLM_adjoint,←radial_matCLM_comp,
      hU,radial_matCLM_one,real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (R450.matCLM U.val x),norm_nonneg x]

lemma diagonal_clm_apply (a:Mono n d→ℝ)(x:CoeffSpace n d)(i:Mono n d):
    R450.matCLM (Matrix.diagonal a) x i=a i*x i:=by
  rw [R450.matCLM_mulVec]
  change (Matrix.diagonal a*ᵥfun j=>x j) i=_
  simp [Matrix.mulVec,dotProduct,Matrix.diagonal_apply]

lemma eigen_adjoint_coordinate {M:RadialMatrix n d}(hM:M.IsHermitian)(x:CoeffSpace n d)(i:Mono n d):
    R450.matCLM ((hM.eigenvectorUnitary:RadialMatrix n d)ᴴ) x i=
      inner ℝ (hM.eigenvectorBasis i) x:=by
  rw [R450.matCLM_mulVec,EuclideanSpace.inner_eq_star_dotProduct]
  change (((hM.eigenvectorUnitary:RadialMatrix n d)ᴴ)*ᵥfun j=>x j) i=_
  simp only [Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,star_trivial,hM.eigenvectorUnitary_apply]
  apply Finset.sum_congr rfl
  intro j hj
  ring_nf <;> rfl

lemma eigenConj_norm_sq {M:RadialMatrix n d}(hM:M.PosSemidef)(a:Mono n d→ℝ)(x:CoeffSpace n d):
    ‖R450.matCLM (eigenConj hM a) x‖^2=
      ∑i,(a i)^2*|inner ℝ (hM.isHermitian.eigenvectorBasis i) x|^2:=by
  rw [eigenConj,radial_matCLM_comp,radial_matCLM_comp,unitary_clm_norm,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i hi
  rw [diagonal_clm_apply,eigen_adjoint_coordinate,Real.norm_eq_abs,abs_mul,mul_pow,sq_abs]

lemma moment_eigen_integral (A:RadialMatrix n d)(hA:IsUnit A)(μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ]
    (i:Mono n d):
    (∫x,|inner ℝ ((momentMatrix_hermitian A μ).eigenvectorBasis i) (radialCoords A x)|^2 ∂μ)=
      (momentMatrix_hermitian A μ).eigenvalues i:=by
  let H:=momentMatrix_hermitian A μ
  let v:=H.eigenvectorBasis i
  have h:=momentMatrix_quadratic A hA μ (fun j=>v j)
  have hV:((momentMatrix A μ)*ᵥfun j=>v j)=(H.eigenvalues i) • (fun j=>v j):=
    H.mulVec_eigenvectorBasis i
  rw [hV,dotProduct_smul] at h
  have hDot:(fun j=>v j) ⬝ᵥ (fun j=>v j)=inner ℝ v v:=by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  have hv:‖v‖=1:=eigenvector_norm H i
  rw [hDot,real_inner_self_eq_norm_sq,hv,one_pow,smul_eq_mul,mul_one] at h
  -- rewrite the actual real inner product in coordinates
  have hEq (x:Fin n→ℝ): |inner ℝ v (radialCoords A x)|^2=(∑j,v j*radialCoords A x j)^2:=by
    rw [sq_abs,EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct,star_trivial]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    ring
  change (∫x,|inner ℝ v (radialCoords A x)|^2 ∂μ)=_
  simp_rw [hEq]
  exact h.symm

def stepRatio (A:RadialMatrix n d)(hA:IsUnit A)(μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ]
    (x:Fin n→ℝ):ℝ:=
  ‖R450.matCLM (stepInverseRoot (momentMatrix_psd A hA μ)) (radialCoords A x)‖^2

lemma stepRatio_pos (A:RadialMatrix n d)(hA:IsUnit A)(μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ]
    (x:Fin n→ℝ):0<stepRatio A hA μ x:=by
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro h
  have hS: IsUnit (stepInverseRoot (momentMatrix_psd A hA μ)):=
    (stepInverseRoot_posDef _).isUnit
  have hz:=radial_matCLM_injective _ hS (show R450.matCLM (stepInverseRoot (momentMatrix_psd A hA μ)) (radialCoords A x)=
    R450.matCLM (stepInverseRoot (momentMatrix_psd A hA μ)) 0 by simpa using h)
  have hh:=radialCoords_norm A hA x
  rw [hz,norm_zero] at hh
  norm_num at hh

lemma stepRatio_integrable (A:RadialMatrix n d)(hA:IsUnit A)(μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ]:
    Integrable (stepRatio A hA μ) μ:=by
  let S:=stepInverseRoot (momentMatrix_psd A hA μ)
  apply (integrable_const (‖S‖^2)).mono'
  · exact (((R450.matCLM S).continuous.comp (radialCoords_continuous A hA)).norm.pow 2).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have H:‖R450.matCLM S (radialCoords A x)‖≤‖S‖*‖radialCoords A x‖:=
      (R450.matCLM S).le_opNorm _
    rw [radialCoords_norm A hA x,mul_one] at H
    exact pow_le_pow_left₀ (norm_nonneg _) H 2

lemma stepRatio_integral (A:RadialMatrix n d)(hA:IsUnit A)(μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ]:
    (∫x,stepRatio A hA μ x ∂μ)=∑i,
      (momentMatrix_hermitian A μ).eigenvalues i/(stepEigen (momentMatrix_psd A hA μ) i):=by
  let hM:=momentMatrix_psd A hA μ
  have he(x:Fin n→ℝ):stepRatio A hA μ x=∑i,(stepEigen hM i)⁻¹*
      |inner ℝ ((momentMatrix_hermitian A μ).eigenvectorBasis i) (radialCoords A x)|^2:=by
    unfold stepRatio stepInverseRoot
    rw [eigenConj_norm_sq]
    apply Finset.sum_congr rfl
    intro i hi
    change ((√(stepEigen hM i))⁻¹)^2 * _=_
    rw [inv_pow,Real.sq_sqrt (stepEigen_pos hM i).le]
  simp_rw [he]
  have hI(i:Mono n d):Integrable (fun x=>|inner ℝ ((momentMatrix_hermitian A μ).eigenvectorBasis i) (radialCoords A x)|^2) μ:=by
    apply (integrable_const (1:ℝ)).mono'
    · exact (((continuous_const.inner (radialCoords_continuous A hA)).abs).pow 2).aestronglyMeasurable
    · filter_upwards with x
      have H:=norm_inner_le_norm (𝕜:=ℝ) ((momentMatrix_hermitian A μ).eigenvectorBasis i) (radialCoords A x)
      rw [Real.norm_eq_abs,eigenvector_norm,radialCoords_norm A hA,mul_one] at H
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (abs_nonneg _) H 2).trans_eq (by norm_num)
  rw [integral_finsetSum _ (fun i _=>(hI i).const_mul _)]
  simp_rw [integral_const_mul,moment_eigen_integral A hA μ,div_eq_mul_inv,mul_comm]
  
theorem stepRatio_average_le_one (A:RadialMatrix n d)(hA:IsUnit A)(μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ]:
    (∫x,stepRatio A hA μ x ∂μ)≤1:=by
  let D:=monoCount n d
  letI:Nonempty (Mono n d):=⟨constantMono n d⟩
  have hD:0<(D:ℝ):=by exact_mod_cast monoCount_pos n d
  let t:Mono n d→ℝ:=fun i=>(D:ℝ)*(momentMatrix_hermitian A μ).eigenvalues i
  have ht:∀i,0≤t i:=fun i=>mul_nonneg (Nat.cast_nonneg _) ((momentMatrix_psd A hA μ).eigenvalues_nonneg i)
  have hTrace:∑i,(momentMatrix_hermitian A μ).eigenvalues i=1:=by
    simpa using ((momentMatrix_hermitian A μ).trace_eq_sum_eigenvalues).symm.trans (momentMatrix_trace A hA μ)
  have hSum:∑i,t i=Fintype.card (Mono n d):=by
    unfold t
    rw [←Finset.mul_sum,hTrace,mul_one]
    rfl
  rw [stepRatio_integral A hA μ]
  apply le_trans _ (update_trace_le_one t ht hSum)
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  have hpos:0<1+t i:=by linarith [ht i]
  change _≤2*t i/(1+t i)/(D:ℝ)
  unfold t stepEigen
  have hPos:1+(D:ℝ)*(momentMatrix_hermitian A μ).eigenvalues i≠0:=hpos.ne'
  change (momentMatrix_hermitian A μ).eigenvalues i / ((1+(D:ℝ)*(momentMatrix_hermitian A μ).eigenvalues i)/2)≤_
  field_simp [hD.ne',hPos]
  ring_nf <;> rfl

end
end R529
