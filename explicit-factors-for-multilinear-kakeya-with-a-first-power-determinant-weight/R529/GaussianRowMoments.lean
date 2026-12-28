module
public import R529.ProjectedDeterminant
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique

@[expose] public section
namespace R529
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace ProbabilityTheory
noncomputable section
set_option maxHeartbeats 500000

def gaussianAbsMass : ℝ≥0∞:=∫⁻t:ℝ,ENNReal.ofReal |t| ∂gaussianReal 0 1

lemma gaussianAbsMass_finite:gaussianAbsMass<∞:=by
  have h:Integrable (fun t:ℝ=>t) (gaussianReal 0 1):=memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ:=0) (v:=1) 1)
  have hh:=h.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at hh
  exact hh

lemma gaussianAbsMass_pos:0<gaussianAbsMass:=by
  apply bot_lt_iff_ne_bot.mpr
  intro h
  have hae:∀ᵐt ∂gaussianReal 0 1,ENNReal.ofReal |t|=0:=(lintegral_eq_zero_iff' (by fun_prop)).mp h
  have hzero:∀ᵐt ∂gaussianReal 0 1,t=0:=hae.mono fun t ht=>by
    have H:=ENNReal.ofReal_eq_zero.mp ht
    exact abs_eq_zero.mp (le_antisymm H (abs_nonneg _))
  have h0:gaussianReal 0 1 ({0}:Set ℝ)=0:=(gaussianReal_absolutelyContinuous 0 one_ne_zero) (by simp)
  have h1:gaussianReal 0 1 ({0}:Set ℝ)=1:=by
    rw [←measure_univ (μ:=gaussianReal 0 1)]
    apply measure_congr
    filter_upwards [hzero] with t ht
    simp [ht]
  rw [h0] at h1
  norm_num at h1

def gaussianAbsConstant:ℝ:=gaussianAbsMass.toReal

lemma gaussianAbsConstant_pos:0<gaussianAbsConstant:=ENNReal.toReal_pos gaussianAbsMass_pos.ne' gaussianAbsMass_finite.ne

lemma gaussian_abs_inner_lintegral {ι:Type*}[Fintype ι][DecidableEq ι](v:EuclideanSpace ℝ ι):
    ∫⁻z,ENNReal.ofReal |inner ℝ v z| ∂stdGaussian (EuclideanSpace ℝ ι)=ENNReal.ofReal ‖v‖*gaussianAbsMass:=by
  by_cases hv:v=0
  · subst v;simp
  · let u:=‖v‖⁻¹•v
    have hnorm:0<‖v‖:=norm_pos_iff.mpr hv
    have hu:‖u‖=1:=by dsimp [u];rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ hnorm.ne']
    have he:v=‖v‖•u:=by dsimp [u];rw [smul_smul,mul_inv_cancel₀ hnorm.ne',one_smul]
    have H:= (gaussian_unit_scalar_law u hu).lintegral_comp (f:=fun t:ℝ=>ENNReal.ofReal |t|) (by fun_prop)
    have hE(z:EuclideanSpace ℝ ι):ENNReal.ofReal |inner ℝ v z|=
        ENNReal.ofReal ‖v‖*ENNReal.ofReal |inner ℝ u z|:=by
      nth_rw 1 [he]
      rw [real_inner_smul_left,abs_mul,abs_of_nonneg hnorm.le,ENNReal.ofReal_mul hnorm.le]
    simp_rw [hE]
    rw [lintegral_const_mul (f:=fun z:EuclideanSpace ℝ ι=>ENNReal.ofReal |inner ℝ u z|) _ (by fun_prop),H]
    rfl

lemma gaussian_abs_inner_integral {ι:Type*}[Fintype ι][DecidableEq ι](v:EuclideanSpace ℝ ι):
    Integrable (fun z=>|inner ℝ v z|) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      (∫z,|inner ℝ v z| ∂stdGaussian (EuclideanSpace ℝ ι))=‖v‖*gaussianAbsConstant:=by
  have hf:Measurable (fun z:EuclideanSpace ℝ ι=>|inner ℝ v z|):=by fun_prop
  have hF:Integrable (fun z:EuclideanSpace ℝ ι=>|inner ℝ v z|) (stdGaussian (EuclideanSpace ℝ ι)):=by
    refine ⟨hf.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs,abs_abs,gaussian_abs_inner_lintegral]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top gaussianAbsMass_finite
  refine ⟨hF,?_⟩
  have H:=ofReal_integral_eq_lintegral_ofReal hF (Eventually.of_forall fun _=>abs_nonneg _)
  rw [gaussian_abs_inner_lintegral] at H
  have H':=(congrArg ENNReal.toReal H)
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _=>abs_nonneg _),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg _)] at H'
  exact H'

lemma radial_derivative_orthogonal {n d:ℕ}(A:RadialMatrix n d)(hA:IsUnit A)(x v:Space n):
    inner ℝ (radialEval A x) (fderiv ℝ (radialEval A) x v)=0:=by
  have hd:HasFDerivAt (radialEval A) (fderiv ℝ (radialEval A) x) x:=
    ((radialEval_contDiff A hA).differentiable (by simp) x).hasFDerivAt
  have hh:=HasFDerivAt.inner ℝ hd hd
  have he:(fun t=>inner ℝ (radialEval A t) (radialEval A t))=Function.const (Space n) (1:ℝ):=by
    funext t
    rw [real_inner_self_eq_norm_sq,radialEval_norm A hA]
    norm_num
  rw [he] at hh
  have Hz:=hh.fderiv
  rw [fderiv_const] at Hz
  have H:=congrArg (fun L:Space n→L[ℝ] ℝ=>L v) Hz
  change 0=(fderivInnerCLM ℝ (radialEval A x,radialEval A x)) ((fderiv ℝ (radialEval A) x v),(fderiv ℝ (radialEval A) x v)) at H
  rw [fderivInnerCLM_apply,real_inner_comm (radialEval A x)] at H
  linarith

lemma gaussian_value_gradient_independent {n d:ℕ}(A:RadialMatrix n d)(hA:IsUnit A)(x:Space n):
    IndepFun (fun z:CoeffSpace n d=>inner ℝ (radialEval A x) z)
      (fun z=>(fderiv ℝ (radialEval A) x).adjoint z) (stdGaussian (CoeffSpace n d)):=by
  let u:=radialEval A x
  let D:=fderiv ℝ (radialEval A) x
  let L:CoeffSpace n d→L[ℝ] (ℝ×Space n):=(innerSL ℝ u).prod D.adjoint
  have h0:HasGaussianLaw id (stdGaussian (CoeffSpace n d)):=IsGaussian.hasGaussianLaw_id
  have hJ:HasGaussianLaw (fun z:CoeffSpace n d=>(inner ℝ u z,D.adjoint z)) (stdGaussian (CoeffSpace n d)):=h0.map_fun L
  apply hJ.indepFun_of_covariance_inner
  intro a b
  have he1:(fun z:CoeffSpace n d=>inner ℝ a (inner ℝ u z))=(fun z=>inner ℝ (a•u) z):=by
    funext z
    rw [real_inner_smul_left,Real.inner_apply]
  have he2:(fun z:CoeffSpace n d=>inner ℝ b (D.adjoint z))=(fun z=>inner ℝ (D b) z):=by
    funext z
    exact D.adjoint_inner_right b z
  rw [he1,he2,←covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,covarianceBilin_stdGaussian,innerSL_apply_apply,real_inner_smul_left,
      radial_derivative_orthogonal A hA]
  ring

end
end R529
