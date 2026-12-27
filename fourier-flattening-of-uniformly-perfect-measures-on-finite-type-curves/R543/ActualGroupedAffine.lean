module

public import R543.ActualGroupedMeasure
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

def affineMeasure {d:ℕ}(ν:Measure (EVec d))(v:EVec d)(A:EVec d →L[ℝ] EVec d) : Measure (EVec d) :=
  ν.map (fun x=>v+A x)

instance affineMeasure_finite {d:ℕ}(ν:Measure (EVec d))[IsFiniteMeasure ν](v:EVec d)(A:EVec d →L[ℝ] EVec d):
    IsFiniteMeasure (affineMeasure ν v A):=inferInstanceAs (IsFiniteMeasure (ν.map (fun x=>v+A x)))

theorem affineMeasure_fourier_norm {d:ℕ}(ν:Measure (EVec d))(v:EVec d)(A:EVec d →L[ℝ] EVec d)(ξ:EVec d):
    ‖fourierMeasure (affineMeasure ν v A) ξ‖=‖fourierMeasure ν (A.adjoint ξ)‖ := by
  unfold affineMeasure fourierMeasure
  simp only [charFun_apply]
  rw [integral_map (by fun_prop) (by fun_prop)]
  have he : (fun x:EVec d=>Complex.exp (⟪v+A x,-(2*Real.pi)•ξ⟫*Complex.I)) =
      fun x=>Complex.exp (⟪v,-(2*Real.pi)•ξ⟫*Complex.I)*
        Complex.exp (⟪x,-(2*Real.pi)•A.adjoint ξ⟫*Complex.I) := by
    funext x
    rw [inner_add_left,←A.adjoint_inner_right,map_smul,Complex.ofReal_add,add_mul,Complex.exp_add]
  rw [he,integral_const_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem adjoint_determinant_real {d:ℕ}(A:EVec d →L[ℝ] EVec d):
    LinearMap.det A.adjoint.toLinearMap=LinearMap.det A.toLinearMap := by
  let b:=EuclideanSpace.basisFun (Fin d) ℝ
  rw [←LinearMap.det_toMatrix b.toBasis A.adjoint.toLinearMap,←LinearMap.det_toMatrix b.toBasis A.toLinearMap]
  have h:=LinearMap.toMatrix_adjoint b b A.toLinearMap
  change LinearMap.toMatrix b.toBasis b.toBasis A.adjoint.toLinearMap = _ at h
  rw [h,Matrix.det_conjTranspose]
  simp

theorem adjoint_ball_image {d:ℕ}(A:EVec d →L[ℝ] EVec d){R C:ℝ}(hR:0≤R)(hC:‖A‖≤C):
    ∀x∈closedBall (0:EVec d) R,A.adjoint x∈closedBall 0 (C*R) := by
  intro x hx
  simp only [mem_closedBall,dist_zero_right] at *
  have hn:‖A.adjoint‖=‖A‖:=LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A
  have h:=A.adjoint.le_opNorm x
  rw [hn] at h
  exact h.trans (mul_le_mul hC hx (norm_nonneg _) ((norm_nonneg _).trans hC))

theorem adjoint_restricted_volume_map_le {d:ℕ}(A:EVec d →L[ℝ] EVec d)
    (hdet:LinearMap.det A.toLinearMap≠0){R C:ℝ}(hR:0≤R)(hC:‖A‖≤C):
    ((volume:Measure (EVec d)).restrict (closedBall 0 R)).map A.adjoint ≤
      ENNReal.ofReal |(LinearMap.det A.toLinearMap)⁻¹| • volume.restrict (closedBall 0 (C*R)) := by
  have hmap:(volume:Measure (EVec d)).map A.adjoint =
      ENNReal.ofReal |(LinearMap.det A.toLinearMap)⁻¹| • volume := by
    have hd:LinearMap.det A.adjoint.toLinearMap≠0:=by rw [adjoint_determinant_real];exact hdet
    rw [show (A.adjoint:EVec d→EVec d)=A.adjoint.toLinearMap from rfl,
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd,adjoint_determinant_real]
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.map_apply A.adjoint.continuous.measurable hS,Measure.restrict_apply (A.adjoint.continuous.measurable hS),
      smul_apply,smul_eq_mul,Measure.restrict_apply hS]
  have hSub:A.adjoint ⁻¹' S∩closedBall 0 R ⊆ A.adjoint ⁻¹' (S∩closedBall 0 (C*R)) :=
      fun x hx=>⟨hx.1,adjoint_ball_image A hR hC x hx.2⟩
  refine (measure_mono hSub).trans_eq ?_
  rw [←Measure.map_apply A.adjoint.continuous.measurable (hS.inter measurableSet_closedBall),hmap,smul_apply,smul_eq_mul]

/-- Actual affine image Fourier moment, with literal inverse determinant. -/
theorem affineMeasure_ball_moment {d:ℕ}(ν:Measure (EVec d))[IsFiniteMeasure ν]
    (v:EVec d)(A:EVec d →L[ℝ] EVec d)(hdet:LinearMap.det A.toLinearMap≠0)
    {R C:ℝ}(hR:0≤R)(hC:‖A‖≤C)(n:ℕ):
    (∫ξ in closedBall 0 R,‖fourierMeasure (affineMeasure ν v A) ξ‖^n) ≤
      |(LinearMap.det A.toLinearMap)⁻¹| *(∫ξ in closedBall 0 (C*R),‖fourierMeasure ν ξ‖^n) := by
  let ω:Measure (EVec d):=volume.restrict (closedBall 0 R)
  let τ:Measure (EVec d):=volume.restrict (closedBall 0 (C*R))
  letI : IsFiniteMeasure ω:=⟨by unfold ω;rw [Measure.restrict_apply MeasurableSet.univ,univ_inter];exact measure_closedBall_lt_top⟩
  letI : IsFiniteMeasure τ:=⟨by unfold τ;rw [Measure.restrict_apply MeasurableSet.univ,univ_inter];exact measure_closedBall_lt_top⟩
  have hm:Measurable (fun ξ=>‖fourierMeasure ν ξ‖^n):=(measurable_charFun.comp (by fun_prop)).norm.pow_const _
  simp_rw [affineMeasure_fourier_norm]
  change (∫ξ,‖fourierMeasure ν (A.adjoint ξ)‖^n ∂ω) ≤ |(LinearMap.det A.toLinearMap)⁻¹| *(∫ξ,‖fourierMeasure ν ξ‖^n ∂τ)
  rw [←integral_map A.adjoint.continuous.aemeasurable hm.aestronglyMeasurable]
  let c:=|(LinearMap.det A.toLinearMap)⁻¹|
  letI:IsFiniteMeasure (ENNReal.ofReal c•τ):=τ.smul_finite ENNReal.ofReal_ne_top
  calc
    _ ≤ ∫ξ,‖fourierMeasure ν ξ‖^n ∂(ENNReal.ofReal c•τ) := by
      exact integral_mono_measure (adjoint_restricted_volume_map_le A hdet hR hC)
        (Filter.Eventually.of_forall fun _=>by positivity) (fourierMoment_integrable _ _ _)
    _ = _ := by rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (abs_nonneg _)]

end
end R543.Actual
