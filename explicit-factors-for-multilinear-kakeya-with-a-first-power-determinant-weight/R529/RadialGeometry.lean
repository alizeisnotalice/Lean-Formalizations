module

public import R529.CubeCoeffLog
public import R450.MatrixNorms
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
namespace R529
open Set MeasureTheory Filter Finset Matrix
open scoped Topology NNReal ENNReal BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

abbrev RadialMatrix (n d:ℕ):=Matrix (Mono n d) (Mono n d) ℝ

-- Actual Euclidean matrix composition; same checked algebraic proof as R450.
lemma radial_matCLM_comp {m p q:Type*}[Fintype m][Fintype p][Fintype q]
    [DecidableEq m][DecidableEq p][DecidableEq q]
    (A:Matrix m p ℝ)(B:Matrix p q ℝ)(x:EuclideanSpace ℝ q):
    R450.matCLM (A*B) x=R450.matCLM A (R450.matCLM B x):=by
  rw [R450.matCLM_mulVec,R450.matCLM_mulVec,R450.matCLM_mulVec]
  simp [Matrix.mulVec_mulVec]

lemma radial_matCLM_one {m:Type*}[Fintype m][DecidableEq m](x:EuclideanSpace ℝ m):
    R450.matCLM (1:Matrix m m ℝ) x=x:=by
  rw [R450.matCLM_mulVec]
  simp

lemma radial_matCLM_adjoint {m p:Type*}[Fintype m][Fintype p][DecidableEq m][DecidableEq p]
    (A:Matrix m p ℝ):
    R450.matCLM Aᴴ=(R450.matCLM A).adjoint:=by
  exact congrArg LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A)
    |>.trans (LinearMap.adjoint_toContinuousLinearMap A.toEuclideanLin)

lemma radial_matCLM_injective {n d:ℕ}(A:RadialMatrix n d)(hA:IsUnit A):
    Function.Injective (R450.matCLM A):=by
  intro x y h
  have h1:=congrArg (R450.matCLM A⁻¹) h
  rw [←radial_matCLM_comp,←radial_matCLM_comp,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA),
    radial_matCLM_one,radial_matCLM_one] at h1
  exact h1

def transformedEval {n d:ℕ}(A:RadialMatrix n d)(x:Space n):CoeffSpace n d :=
  R450.matCLM A (evalVector n d x)

def radialEval {n d:ℕ}(A:RadialMatrix n d)(x:Space n):CoeffSpace n d :=
  ‖transformedEval A x‖⁻¹ • transformedEval A x

lemma transformedEval_ne {n d:ℕ}(A:RadialMatrix n d)(hA:IsUnit A)(x:Space n):
    transformedEval A x≠0:=by
  intro h
  apply evalVector_nonzero n d x
  apply radial_matCLM_injective A hA
  simpa [transformedEval] using h

lemma radialEval_norm {n d:ℕ}(A:RadialMatrix n d)(hA:IsUnit A)(x:Space n):‖radialEval A x‖=1:=by
  unfold radialEval
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (transformedEval_ne A hA x))]

lemma transformedEval_contDiff {n d:ℕ}(A:RadialMatrix n d):
    ContDiff ℝ ⊤ (transformedEval A):=(R450.matCLM A).contDiff.comp (evalVector_contDiff n d)

lemma radialEval_contDiff {n d:ℕ}(A:RadialMatrix n d)(hA:IsUnit A):
    ContDiff ℝ (↑(⊤:ℕ∞)) (radialEval A):=by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have h:=((transformedEval_contDiff A).of_le (show (↑(⊤:ℕ∞):WithTop ℕ∞)≤⊤ from le_top)).contDiffAt (x:=x)
  have hn:=h.norm ℝ (transformedEval_ne A hA x)
  have hInv:ContDiffAt ℝ (↑(⊤:ℕ∞)) (fun x=>‖transformedEval A x‖⁻¹) x:=
    hn.inv (norm_ne_zero_iff.mpr (transformedEval_ne A hA x))
  exact hInv.smul h

def radialCoords {n d:ℕ}(A:RadialMatrix n d)(x:Fin n→ℝ):CoeffSpace n d:=radialEval A (WithLp.toLp 2 x)

lemma radialCoords_norm {n d:ℕ}(A:RadialMatrix n d)(hA:IsUnit A)(x:Fin n→ℝ):‖radialCoords A x‖=1:=
  radialEval_norm A hA _

lemma radialCoords_continuous {n d:ℕ}(A:RadialMatrix n d)(hA:IsUnit A):
    Continuous (radialCoords A):=(radialEval_contDiff A hA).continuous.comp (PiLp.continuous_toLp 2 (fun _:Fin n=>ℝ))

lemma radialCoords_abs_le_one {n d:ℕ}(A:RadialMatrix n d)(hA:IsUnit A)(x:Fin n→ℝ)(i:Mono n d):
    |radialCoords A x i|≤1:=by
  have h:=PiLp.norm_apply_le (radialCoords A x) i
  rwa [Real.norm_eq_abs,radialCoords_norm A hA] at h

def momentMatrix {n d:ℕ}(A:RadialMatrix n d)(μ:Measure (Fin n→ℝ)):RadialMatrix n d:=
  fun i j=>∫x,radialCoords A x i*radialCoords A x j ∂μ

lemma momentEntry_integrable {n d:ℕ}(A:RadialMatrix n d)(hA:IsUnit A)(μ:Measure (Fin n→ℝ))[IsFiniteMeasure μ]
    (i j:Mono n d):Integrable (fun x=>radialCoords A x i*radialCoords A x j) μ:=by
  apply (integrable_const (1:ℝ)).mono'
  · have hC(k:Mono n d):Continuous (fun x=>radialCoords A x k):=
      (continuous_apply k).comp ((PiLp.continuous_ofLp 2 (fun _:Mono n d=>ℝ)).comp (radialCoords_continuous A hA))
    exact ((hC i).mul (hC j)).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (radialCoords_abs_le_one A hA x i) (radialCoords_abs_le_one A hA x j) (abs_nonneg _) zero_le_one).trans (by norm_num)

lemma momentMatrix_hermitian {n d:ℕ}(A:RadialMatrix n d)(μ:Measure (Fin n→ℝ)):
    (momentMatrix A μ).IsHermitian:=by
  ext i j
  simp [momentMatrix,Matrix.conjTranspose_apply,mul_comm]

lemma momentMatrix_trace {n d:ℕ}(A:RadialMatrix n d)(hA:IsUnit A)(μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ]:
    (momentMatrix A μ).trace=1:=by
  change (∑i,∫x,radialCoords A x i*radialCoords A x i ∂μ)=1
  rw [←integral_finsetSum _ (fun i _=>momentEntry_integrable A hA μ i i)]
  have he (x:Fin n→ℝ):∑i,radialCoords A x i*radialCoords A x i=1:=by
    have h:=PiLp.norm_sq_eq_of_L2 (fun _:Mono n d=>ℝ) (radialCoords A x)
    rw [radialCoords_norm A hA,one_pow] at h
    simp only [Real.norm_eq_abs,sq_abs] at h
    simpa only [pow_two] using h.symm
  simp_rw [he]
  simp

lemma momentMatrix_quadratic {n d:ℕ}(A:RadialMatrix n d)(hA:IsUnit A)(μ:Measure (Fin n→ℝ))[IsFiniteMeasure μ]
    (u:Mono n d→ℝ):
    u ⬝ᵥ (momentMatrix A μ *ᵥ u)=∫x,(∑i,u i*radialCoords A x i)^2 ∂μ:=by
  simp only [dotProduct,Matrix.mulVec,momentMatrix]
  simp_rw [Finset.mul_sum,←integral_mul_const,←integral_const_mul]
  have hInt(i j:Mono n d):Integrable (fun x=>u i*(radialCoords A x i*radialCoords A x j*u j)) μ:=
    ((momentEntry_integrable A hA μ i j).mul_const _).const_mul _
  have he (i:Mono n d):(∑j,∫x,u i*(radialCoords A x i*radialCoords A x j*u j) ∂μ)=
      ∫x,∑j,u i*(radialCoords A x i*radialCoords A x j*u j) ∂μ:=by
    rw [integral_finsetSum _ (fun j _=>hInt i j)]
  simp_rw [he]
  rw [←integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hInt i j))]
  apply integral_congr_ae
  filter_upwards with x
  rw [pow_two,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma momentMatrix_psd {n d:ℕ}(A:RadialMatrix n d)(hA:IsUnit A)(μ:Measure (Fin n→ℝ))[IsFiniteMeasure μ]:
    (momentMatrix A μ).PosSemidef:=by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨momentMatrix_hermitian A μ,fun u=>?_⟩
  rw [star_trivial,momentMatrix_quadratic A hA]
  exact integral_nonneg (fun _=>sq_nonneg _)

end
end R529
