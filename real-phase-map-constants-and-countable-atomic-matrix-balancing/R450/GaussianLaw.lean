module

public import R450.AmplificationDensity
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.RCLike.Lemmas
public import R369.ActualGaussRadial

@[expose] public section
namespace R450
open Matrix Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {𝕜:Type*} [RCLike 𝕜]
variable {n m p:Type*}[Fintype n][Fintype m][Fintype p]
variable [DecidableEq n][DecidableEq m][DecidableEq p]

lemma gaussCoeff_stdGaussian (d:ℕ):
    R356.Actual.gaussCoeff d=stdGaussian (EuclideanSpace ℝ (Fin d)):=by
  have h:= (R356.Actual.gaussCoeff_coord_product d).symm
    ((MeasurableEquiv.toLp 2 (Fin d→ℝ)).symm)
  rw [←ProbabilityTheory.map_pi_eq_stdGaussian]
  exact h.map_eq.symm

local instance (priority:=80) eucRealNormed (𝕜:Type*)[RCLike 𝕜] (n:Type*)[Fintype n]:
    NormedSpace ℝ (EuclideanSpace 𝕜 n) where
  toModule := inferInstance
  norm_smul_le a x := by
    rw [RCLike.real_smul_eq_coe_smul (K:=𝕜),norm_smul,RCLike.norm_ofReal,Real.norm_eq_abs]

local instance (priority:=2000) eucRealInner (𝕜:Type*)[RCLike 𝕜] (n:Type*)[Fintype n]:
    InnerProductSpace ℝ (EuclideanSpace 𝕜 n) where
  toNormedSpace := inferInstance
  inner x y := RCLike.re (inner 𝕜 x y)
  norm_sq_eq_re_inner x := by simpa using (norm_sq_eq_re_inner (𝕜:=𝕜) x)
  conj_inner_symm x y := by simpa using (inner_re_symm (𝕜:=𝕜) y x)
  add_left x y z := by simp only [inner_add_left,map_add]
  smul_left x y r := by
    rw [RCLike.real_smul_eq_coe_smul (K:=𝕜),inner_smul_left,RCLike.conj_ofReal,RCLike.re_ofReal_mul]
    rfl

local instance (priority:=80) eucRealFinrank (𝕜:Type*)[RCLike 𝕜] (n:Type*)[Fintype n]:
    FiniteDimensional ℝ (EuclideanSpace 𝕜 n):=FiniteDimensional.trans ℝ 𝕜 _

/-- The genuine real standard Gaussian (variance one) or circular complex
standard Gaussian (E |G_j|²=1), via the underlying real Euclidean space. -/
def gaussianScale (𝕜:Type*)[RCLike 𝕜]:ℝ:=(Real.sqrt (Module.finrank ℝ 𝕜:ℝ))⁻¹

def gaussian (𝕜:Type*)[RCLike 𝕜] (n:Type*)[Fintype n]:Measure (EuclideanSpace 𝕜 n):= by
  letI : FiniteDimensional ℝ (EuclideanSpace 𝕜 n) := eucRealFinrank 𝕜 n
  exact (stdGaussian (EuclideanSpace 𝕜 n)).map (fun x=>gaussianScale 𝕜 • x)

instance gaussian_probability (𝕜:Type*)[RCLike 𝕜] (n:Type*)[Fintype n]:
    IsProbabilityMeasure (gaussian 𝕜 n):=by
  unfold gaussian
  letI : FiniteDimensional ℝ (EuclideanSpace 𝕜 n) := eucRealFinrank 𝕜 n
  infer_instance

lemma gaussianScale_pos (𝕜:Type*)[RCLike 𝕜]:0<gaussianScale 𝕜:=by
  have hdim : 0<Module.finrank ℝ 𝕜 := Module.finrank_pos
  unfold gaussianScale
  positivity

lemma matCLM_comp (A:Matrix m n 𝕜)(B:Matrix n p 𝕜)(x:EuclideanSpace 𝕜 p):
    matCLM (A*B) x=matCLM A (matCLM B x):=by
  rw [matCLM_mulVec,matCLM_mulVec,matCLM_mulVec]
  simp [Matrix.mulVec_mulVec]

lemma matCLM_one (x:EuclideanSpace 𝕜 n):
    matCLM (1:Matrix n n 𝕜) x=x:=by
  rw [matCLM_mulVec]
  simp

lemma matCLM_adjoint (A:Matrix m n 𝕜):
    matCLM Aᴴ=(matCLM A).adjoint:=by
  exact congrArg LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A)
    |>.trans (LinearMap.adjoint_toContinuousLinearMap A.toEuclideanLin)

lemma coisometry_adjoint_norm (A:Matrix m n 𝕜)(hA:A*Aᴴ=1)(v:EuclideanSpace 𝕜 m):
    ‖matCLM Aᴴ v‖=‖v‖:=by
  have he:‖matCLM Aᴴ v‖^2=‖v‖^2:=by
    rw [norm_sq_eq_re_inner (𝕜:=𝕜),norm_sq_eq_re_inner (𝕜:=𝕜)]
    change RCLike.re (inner 𝕜 (matCLM Aᴴ v) (matCLM Aᴴ v))=
      RCLike.re (inner 𝕜 v v)
    rw [matCLM_adjoint A,ContinuousLinearMap.adjoint_inner_left,←matCLM_adjoint A,
      ←matCLM_comp,hA,matCLM_one]
  nlinarith [norm_nonneg (matCLM Aᴴ v),norm_nonneg v]

/-- Actual Gaussian coisometry law; in particular all orthogonal/unitary
rotations and every orthogonal coordinate projection. -/
theorem gaussian_coisometry (A:Matrix m n 𝕜)(hA:A*Aᴴ=1):
    MeasurePreserving (matCLM A) (gaussian 𝕜 n) (gaussian 𝕜 m):=by
  letI : FiniteDimensional ℝ (EuclideanSpace 𝕜 n) := eucRealFinrank 𝕜 n
  letI : FiniteDimensional ℝ (EuclideanSpace 𝕜 m) := eucRealFinrank 𝕜 m
  have hg:(stdGaussian (EuclideanSpace 𝕜 n)).map (matCLM A)=stdGaussian (EuclideanSpace 𝕜 m):=by
    apply Measure.ext_of_charFun
    ext t
    have he:charFun ((stdGaussian (EuclideanSpace 𝕜 n)).map (matCLM A)) t=
        charFun (stdGaussian (EuclideanSpace 𝕜 n)) (matCLM Aᴴ t):=by
      rw [charFun_apply,charFun_apply,integral_map (matCLM A).continuous.aemeasurable (by fun_prop)]
      apply integral_congr_ae
      filter_upwards with x
      congr 1
      congr 1
      apply congrArg Complex.ofReal
      change RCLike.re (inner 𝕜 (matCLM A x) t)=RCLike.re (inner 𝕜 x (matCLM Aᴴ t))
      rw [matCLM_adjoint,ContinuousLinearMap.adjoint_inner_right]
    rw [he,charFun_stdGaussian,charFun_stdGaussian,coisometry_adjoint_norm A hA]
  refine ⟨(matCLM A).continuous.measurable,?_⟩
  unfold gaussian
  rw [Measure.map_map (matCLM A).continuous.measurable (by fun_prop),←hg,
      Measure.map_map (by fun_prop) (matCLM A).continuous.measurable]
  congr 1
  funext x
  simp only [Function.comp_apply,RCLike.real_smul_eq_coe_smul (K:=𝕜),map_smul]

lemma gaussian_norm_integrable (𝕜:Type*)[RCLike 𝕜](n:Type*)[Fintype n]:
    Integrable (fun x:EuclideanSpace 𝕜 n=>‖x‖) (gaussian 𝕜 n):=by
  letI : FiniteDimensional ℝ (EuclideanSpace 𝕜 n) := eucRealFinrank 𝕜 n
  have h : Integrable (id:EuclideanSpace 𝕜 n→EuclideanSpace 𝕜 n) (stdGaussian (EuclideanSpace 𝕜 n)):=
    IsGaussian.integrable_id
  unfold gaussian
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def,norm_smul,Real.norm_eq_abs] using h.norm.const_mul |gaussianScale 𝕜|

def gammaMean (𝕜:Type*)[RCLike 𝕜](d:ℕ):ℝ:=
  ∫ x:EuclideanSpace 𝕜 (Fin d),‖x‖ ∂gaussian 𝕜 (Fin d)

lemma gammaMean_radial (𝕜:Type*)[RCLike 𝕜](d:ℕ):
    gammaMean 𝕜 d=gaussianScale 𝕜 * R369.Actual.gaussExpectedNorm (Module.finrank ℝ 𝕜*d):=by
  letI : FiniteDimensional ℝ (EuclideanSpace 𝕜 (Fin d)) := eucRealFinrank 𝕜 (Fin d)
  let D:=Module.finrank ℝ 𝕜*d
  have hdim:Module.finrank ℝ (EuclideanSpace 𝕜 (Fin d))=D:=by
    rw [←Module.finrank_mul_finrank ℝ 𝕜 (EuclideanSpace 𝕜 (Fin d)),finrank_euclideanSpace_fin]
  let E:EuclideanSpace ℝ (Fin D)≃ₗᵢ[ℝ]EuclideanSpace 𝕜 (Fin d):=
    ((stdOrthonormalBasis ℝ (EuclideanSpace 𝕜 (Fin d))).reindex (finCongr hdim)).repr.symm
  have hg:= stdGaussian_map (E:=EuclideanSpace ℝ (Fin D)) (F:=EuclideanSpace 𝕜 (Fin d)) E
  unfold gammaMean R369.Actual.gaussExpectedNorm gaussian
  rw [integral_map (by fun_prop) (by fun_prop),←hg,
    integral_map E.continuous.aemeasurable (by fun_prop),gaussCoeff_stdGaussian]
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (gaussianScale_pos 𝕜),E.norm_map]
  rw [integral_const_mul]

lemma gammaMean_pos (𝕜:Type*)[RCLike 𝕜]{d:ℕ}(hd:0<d):0<gammaMean 𝕜 d:=by
  rw [gammaMean_radial]
  have hd':0<Module.finrank ℝ 𝕜:=Module.finrank_pos
  exact mul_pos (gaussianScale_pos 𝕜) (R369.Actual.gaussExpectedNorm_pos (Nat.mul_pos hd' hd))

lemma gaussian_mat_integrable (A:Matrix m n 𝕜):
    Integrable (fun x=>‖matCLM A x‖) (gaussian 𝕜 n):=by
  apply ((gaussian_norm_integrable 𝕜 n).const_mul ‖A‖).mono'
  · fun_prop
  · filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact (matCLM A).le_opNorm x

end
end R450
