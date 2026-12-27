module

public import R450.GammaConstants

@[expose] public section
namespace R450
open Matrix Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {𝕜:Type*}[RCLike 𝕜]

section
attribute [local instance] eucRealNormed eucRealInner eucRealFinrank

lemma gaussian_integral_char {n:Type*}[Fintype n](t:EuclideanSpace 𝕜 n):
    (∫x,Complex.exp ((RCLike.re (inner 𝕜 x t):ℂ)*Complex.I) ∂gaussian 𝕜 n)=
      Complex.exp (-((gaussianScale 𝕜:ℂ)^2*(‖t‖:ℂ)^2/2)):=by
  change charFun (gaussian 𝕜 n) t=_
  unfold gaussian
  rw [charFun_map_smul,charFun_stdGaussian,norm_smul,Real.norm_eq_abs,abs_of_pos (gaussianScale_pos 𝕜)]
  push_cast
  ring_nf

lemma gaussian_second_norm (d:ℕ):
    (∫x:EuclideanSpace 𝕜 (Fin d),‖x‖^2 ∂gaussian 𝕜 (Fin d))=(d:ℝ):=by
  letI : FiniteDimensional ℝ (EuclideanSpace 𝕜 (Fin d)) := eucRealFinrank 𝕜 (Fin d)
  let D:=Module.finrank ℝ 𝕜*d
  have hdim:Module.finrank ℝ (EuclideanSpace 𝕜 (Fin d))=D:=by
    rw [←Module.finrank_mul_finrank ℝ 𝕜 (EuclideanSpace 𝕜 (Fin d)),finrank_euclideanSpace_fin]
  let E:EuclideanSpace ℝ (Fin D)≃ₗᵢ[ℝ]EuclideanSpace 𝕜 (Fin d):=
    ((stdOrthonormalBasis ℝ (EuclideanSpace 𝕜 (Fin d))).reindex (finCongr hdim)).repr.symm
  have hg:=stdGaussian_map (E:=EuclideanSpace ℝ (Fin D)) (F:=EuclideanSpace 𝕜 (Fin d)) E
  unfold gaussian
  rw [integral_map (by fun_prop) (by fun_prop),←hg,
    integral_map E.continuous.aemeasurable (by fun_prop),←gaussCoeff_stdGaussian]
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (gaussianScale_pos 𝕜),E.norm_map,mul_pow]
  rw [integral_const_mul,gaussExpectedNorm_second,gaussianScale,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  unfold D
  push_cast
  have hD:0<(Module.finrank ℝ 𝕜:ℝ):=by exact_mod_cast (Module.finrank_pos:0<Module.finrank ℝ 𝕜)
  field_simp [hD.ne']

end

/-- Standard scalar Gaussian of variance normalized to E|g|²=1. -/
def scalarGaussian (𝕜:Type*)[RCLike 𝕜]:Measure 𝕜:=
  (stdGaussian 𝕜).map (fun x=>gaussianScale 𝕜•x)
instance scalarGaussian_probability (𝕜:Type*)[RCLike 𝕜]:IsProbabilityMeasure (scalarGaussian 𝕜):=by
  unfold scalarGaussian
  infer_instance

lemma scalarGaussian_char (z:𝕜):charFun (scalarGaussian 𝕜) z=
    Complex.exp (-((gaussianScale 𝕜:ℂ)^2*(‖z‖:ℂ)^2/2)):=by
  unfold scalarGaussian
  rw [charFun_map_smul,charFun_stdGaussian,norm_smul,Real.norm_eq_abs,abs_of_pos (gaussianScale_pos 𝕜)]
  push_cast
  ring_nf

/-- Exact independence of the actual Gaussian coordinates, by characteristic
functions of the normalized scalar Gaussian product. -/
theorem gaussian_product_law (𝕜:Type*)[RCLike 𝕜](n:Type*)[Fintype n][DecidableEq n]:
    gaussian 𝕜 n=(Measure.pi (fun _:n=>scalarGaussian 𝕜)).map (WithLp.toLp 2):=by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_pi]
  have hChar:charFun (gaussian 𝕜 n) t=
      (∫x,Complex.exp ((RCLike.re (inner 𝕜 x t):ℂ)*Complex.I) ∂gaussian 𝕜 n):=by
    rw [charFun_apply]
    apply integral_congr_ae
    filter_upwards with x
    have he:inner ℝ x t=RCLike.re (inner 𝕜 x t):=by
      rw [PiLp.inner_apply,PiLp.inner_apply]
      simp only [←RCLike.reLm_coe,map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rfl
    rw [he]
  rw [hChar,gaussian_integral_char]
  simp_rw [scalarGaussian_char,←Complex.exp_sum]
  congr 1
  rw [Finset.sum_neg_distrib,←Finset.sum_div,←Finset.mul_sum]
  simp_rw [←Complex.ofReal_pow]
  rw [←Complex.ofReal_sum,←PiLp.norm_sq_eq_of_L2]

lemma scalarGaussian_second (𝕜:Type*)[RCLike 𝕜]:
    (∫x:𝕜,‖x‖^2 ∂scalarGaussian 𝕜)=1:=by
  have h:=gaussian_second_norm (𝕜:=𝕜) 1
  rw [gaussian_product_law] at h
  rw [integral_map (by fun_prop) (by fun_prop)] at h
  have he (x:Fin 1→𝕜):‖WithLp.toLp 2 x‖^2=‖x 0‖^2:=by simp [PiLp.norm_sq_eq_of_L2,Fintype.sum_unique]
  simp_rw [he] at h
  have hP:=Measure.pi_map_eval (μ:=fun _:Fin 1=>scalarGaussian 𝕜) 0
  have hP':Measure.map (fun x:Fin 1→𝕜=>x 0) (Measure.pi (fun _:Fin 1=>scalarGaussian 𝕜))=scalarGaussian 𝕜:=by simpa using hP
  have hi:=integral_map (μ:=Measure.pi (fun _:Fin 1=>scalarGaussian 𝕜)) (measurable_pi_apply 0).aemeasurable
    (f:=fun x:𝕜=>‖x‖^2) (by fun_prop)
  rw [hP'] at hi
  exact hi.trans (by simpa using h)

end
end R450
