module

public import R529.RadialPotential
public import R529.RadialAverage

@[expose] public section
namespace R529
open Set MeasureTheory Filter Finset Matrix
open scoped Topology NNReal ENNReal BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

variable {n d:ℕ}

/-- One *actual* radial-isotropy step, equal to the manuscript's inverse
positive square root of (I + D M)/2, applied to A. -/
def radialStep (A:RadialMatrix n d)(hA:IsUnit A)(μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ]:RadialMatrix n d:=
  stepInverseRoot (momentMatrix_psd A hA μ)*A

lemma radialStep_eq (A:RadialMatrix n d)(hA:IsUnit A)(μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ]:
    radialStep A hA μ=(R450.msqrt (stepCov (momentMatrix A μ)))⁻¹*A:=by
  rw [radialStep,stepInverseRoot_eq]

lemma radialStep_unit (A:RadialMatrix n d)(hA:IsUnit A)(μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ]:
    IsUnit (radialStep A hA μ):=(stepInverseRoot_posDef _).isUnit.mul hA

lemma stepRatio_eq_div (A:RadialMatrix n d)(hA:IsUnit A)(μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ]
    (x:Fin n→ℝ):
    stepRatio A hA μ x=‖transformedEval (radialStep A hA μ) (WithLp.toLp 2 x)‖^2/
      ‖transformedEval A (WithLp.toLp 2 x)‖^2:=by
  unfold stepRatio radialCoords radialEval
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),mul_pow,inv_pow]
  unfold transformedEval radialStep
  rw [radial_matCLM_comp,div_eq_mul_inv,mul_comm]

lemma stepRatio_log_eq (A:RadialMatrix n d)(hA:IsUnit A)(μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ]
    (x:Fin n→ℝ):
    Real.log (stepRatio A hA μ x)=transformedLog (radialStep A hA μ) x-transformedLog A x:=by
  rw [stepRatio_eq_div,Real.log_div
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (transformedEval_ne _ (radialStep_unit A hA μ) _)))
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (transformedEval_ne _ hA _)))]
  rfl

lemma radial_t_mean (A:RadialMatrix n d)(hA:IsUnit A)(μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ]:
    ∑i:Mono n d,(monoCount n d:ℝ)*(momentMatrix_hermitian A μ).eigenvalues i=monoCount n d:=by
  have hTrace:∑i,(momentMatrix_hermitian A μ).eigenvalues i=1:=by
    simpa using ((momentMatrix_hermitian A μ).trace_eq_sum_eigenvalues).symm.trans (momentMatrix_trace A hA μ)
  rw [←Finset.mul_sum,hTrace,mul_one]

lemma radialPotential_step_identity (A:RadialMatrix n d)(hA:IsUnit A)(μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ]
    (hI:Integrable (transformedLog A) μ)(hJ:Integrable (transformedLog (radialStep A hA μ)) μ):
    radialPotential (radialStep A hA μ) μ=radialPotential A μ+
      (∫x,Real.log (stepRatio A hA μ x) ∂μ)+
      (∑i,Real.log (stepEigen (momentMatrix_psd A hA μ) i))/(monoCount n d:ℝ):=by
  have hD:0<(monoCount n d:ℝ):=by exact_mod_cast monoCount_pos n d
  have hAdet:A.det≠0:=isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hA)
  have hSdet:(stepInverseRoot (momentMatrix_psd A hA μ)).det≠0:=isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (stepInverseRoot_posDef _).isUnit)
  unfold radialPotential
  simp_rw [stepRatio_log_eq A hA μ]
  rw [integral_sub hJ hI]
  have hdet:Real.log |(radialStep A hA μ).det|=Real.log |A.det|-
      (∑i,Real.log (stepEigen (momentMatrix_psd A hA μ) i))/2:=by
    rw [radialStep,Matrix.det_mul,abs_mul,Real.log_mul (abs_ne_zero.mpr hSdet) (abs_ne_zero.mpr hAdet),stepInverseRoot_logdet]
    ring
  rw [hdet]
  field_simp [hD.ne']
  ring

def radialGap (n d:ℕ):ℝ:=((1:ℝ)/2-Real.log (3/2))/(monoCount n d:ℝ)

lemma radialGap_pos (n d:ℕ):0<radialGap n d:=div_pos radial_gap_pos (by exact_mod_cast monoCount_pos n d)

def radialTarget {n d:ℕ}(A:RadialMatrix n d)(μ:Measure (Fin n→ℝ)):Prop:=
    momentMatrix A μ≤(2/(monoCount n d:ℝ)) • (1:RadialMatrix n d)

theorem radialPotential_failed_step (A:RadialMatrix n d)(hA:IsUnit A)(μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ]
    (hI:Integrable (transformedLog A) μ)(hJ:Integrable (transformedLog (radialStep A hA μ)) μ)
    (hBad:¬radialTarget A μ):
    radialPotential (radialStep A hA μ) μ≤radialPotential A μ-radialGap n d:=by
  let hM:=momentMatrix_psd A hA μ
  have hD:0<(monoCount n d:ℝ):=by exact_mod_cast monoCount_pos n d
  let t:Mono n d→ℝ:=fun i=>(monoCount n d:ℝ)*hM.isHermitian.eigenvalues i
  have ht:∀i,0≤t i:=fun i=>mul_nonneg (Nat.cast_nonneg _) (hM.eigenvalues_nonneg i)
  have hSum:∑i,t i=Fintype.card (Mono n d):=radial_t_mean A hA μ
  have hBad':∃i,2<t i:=by
    unfold radialTarget at hBad
    rw [R450.psd_le_scalar_iff hM] at hBad
    push_neg at hBad
    obtain ⟨i,hi⟩:=hBad
    exact ⟨i,by unfold t;have hh:2<(hM.isHermitian.eigenvalues i)*(monoCount n d:ℝ):=(div_lt_iff₀ hD).mp hi;linarith⟩
  obtain ⟨i,hi⟩:=hBad'
  have hDef:=defect_sum_large (fun j=>(1+t j)/2) (update_positive t ht) i (by linarith)
  have hLog:(∑j,Real.log (stepEigen hM j))=-(∑j,defect ((1+t j)/2)):=by
    have H:=log_update_product t ht hSum
    rw [Real.log_prod (fun j _=>(update_positive t ht j).ne')] at H
    exact H
  have hILog:Integrable (fun x=>Real.log (stepRatio A hA μ x)) μ:=by
    simp_rw [stepRatio_log_eq A hA μ]
    exact hJ.sub hI
  have hAvg:=integral_log_le_zero _ (stepRatio_integrable A hA μ) hILog (Eventually.of_forall (stepRatio_pos A hA μ))
    (stepRatio_average_le_one A hA μ)
  rw [radialPotential_step_identity A hA μ hI hJ,hLog]
  have hBound:=div_le_div_of_nonneg_right (neg_le_neg hDef) hD.le
  unfold radialGap
  have hh:(-(∑ j,defect ((1+t j)/2)))/(monoCount n d:ℝ)≤ -(((1:ℝ)/2-Real.log (3/2))/(monoCount n d:ℝ)):=by
    rw [←neg_div]
    exact hBound
  linarith only [hh,hAvg]

/-- The entire deterministic exact-integral sequence, with an actual
positive-definite inverse square root at each step. -/
def radialSequence (μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ]:
    ℕ→{A:RadialMatrix n d//IsUnit A}
  | 0 => ⟨1,isUnit_one⟩
  | k+1 => let A:=radialSequence μ k
    ⟨radialStep A.val A.property μ,radialStep_unit A.val A.property μ⟩

theorem radial_iteration_actual {ι:Type*}[Fintype ι]
    (a:ι→Fin n→ℝ)(w:ι→ℝ){s R:ℝ}(hs:0<s)(hR:0≤R)(hw:∀i,0≤w i)(hw1:∑i,w i=1)
    (ha:∀i j,-R≤a i j)(hb:∀i j,a i j+s≤R)(N:ℕ)
    (hN:2*Real.log (monoCount n d:ℝ)+2*n*d*logScale s R+2*d*Real.log (1+R+s)<
      (N:ℝ)*radialGap n d):
    letI:=cubeMixture_probability a w hs hw hw1
    ∃k≤N,radialTarget (radialSequence (n:=n) (d:=d) (cubeMixture a w s) k).1 (cubeMixture a w s):=by
  let μ:=cubeMixture a w s
  letI:IsProbabilityMeasure μ:=cubeMixture_probability a w hs hw hw1
  let P:ℕ→ℝ:=fun k=>radialPotential (radialSequence (d:=d) μ k).1 μ
  let lower:ℝ:=-Real.log (monoCount n d:ℝ)-2*n*d*logScale s R
  let upper:ℝ:=Real.log (monoCount n d:ℝ)+2*d*Real.log (1+R+s)
  have hLower(k:ℕ):lower≤P k:=radialPotential_lower _ (radialSequence μ k).property a w hs hR hw hw1 ha hb
  have hUpper:P 0≤upper:=radialPotential_upper a w hs hR hw hw1 ha hb
  have hI(k:ℕ):Integrable (transformedLog (radialSequence (d:=d) μ k).1) μ:=
    cubeMixture_continuous_integrable a w hs hR ha hb hw hw1 _ (transformedLog_continuous _ (radialSequence μ k).property)
  have hStep(k:ℕ)(hk:¬radialTarget (radialSequence (d:=d) μ k).1 μ):P (k+1)≤P k-radialGap n d:=
    radialPotential_failed_step _ (radialSequence μ k).property μ (hI k) (hI (k+1)) hk
  have hBudget:upper<lower+(N:ℝ)*radialGap n d:=by dsimp [upper,lower];linarith
  obtain ⟨k,hk,hDone⟩:=radial_iteration_stops P (fun k=>¬radialTarget (radialSequence (d:=d) μ k).1 μ)
    (radialGap n d) lower upper (radialGap_pos n d) hLower hUpper hStep hBudget
  exact ⟨k,hk,not_not.mp hDone⟩

end
end R529
