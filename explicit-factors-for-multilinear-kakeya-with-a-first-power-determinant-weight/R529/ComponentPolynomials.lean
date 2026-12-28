module
public import R529.ActualStepBL
public import R529.RootCountGlobal

@[expose] public section
namespace R529
open MeasureTheory Set Filter Finset MvPolynomial
open scoped ENNReal Topology BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {n d:ℕ}

def shiftedMono (a:Mono n d)(z:Coord n):Poly n:=
  ∏j:Fin n,(X j+C (z j))^(monoExponent a j)

lemma shiftedMono_degree (a:Mono n d)(z:Coord n):(shiftedMono a z).totalDegree≤d:=by
  unfold shiftedMono
  apply (totalDegree_finsetProd _ _).trans
  apply (Finset.sum_le_sum fun j _=> (totalDegree_pow _ _).trans ?_).trans (monoExponent_sum_le a)
  have H:(X j+C (z j):Poly n).totalDegree≤1:=
    (totalDegree_add _ _).trans (by simp)
  simpa using Nat.mul_le_mul_left (monoExponent a j) H

lemma shiftedMono_eval (a:Mono n d)(x z:Coord n):
    MvPolynomial.eval x (shiftedMono a z)=monomialValue (WithLp.toLp 2 (x+z)) a:=by
  unfold shiftedMono monomialValue
  simp [Pi.add_apply]

def shiftedTransform (A:RadialMatrix n d)(z:Coord n)(i:Mono n d):Poly n:=
  ∑a:Mono n d,C (A i a)*shiftedMono a z

lemma shiftedTransform_degree (A:RadialMatrix n d)(z:Coord n)(i:Mono n d):
    (shiftedTransform A z i).totalDegree≤d:=by
  apply totalDegree_finsetSum_le
  intro a ha
  exact (totalDegree_mul _ _).trans (by simpa using shiftedMono_degree a z)

lemma shiftedTransform_eval (A:RadialMatrix n d)(x z:Coord n)(i:Mono n d):
    MvPolynomial.eval x (shiftedTransform A z i)=transformedEval A (WithLp.toLp 2 (x+z)) i:=by
  unfold shiftedTransform transformedEval
  rw [R450.matCLM_mulVec]
  simp [Matrix.mulVec,dotProduct,shiftedMono_eval,evalVector_apply]

def scalarNumerator (A:RadialMatrix n d)(z:Coord n)(Z:CoeffSpace n d):Poly n:=
  ∑i:Mono n d,C (Z i)*shiftedTransform A z i

lemma scalarNumerator_degree (A:RadialMatrix n d)(z:Coord n)(Z:CoeffSpace n d):
    (scalarNumerator A z Z).totalDegree≤d:=by
  apply totalDegree_finsetSum_le
  intro i hi
  exact (totalDegree_mul _ _).trans (by simpa using shiftedTransform_degree A z i)

lemma scalarNumerator_eval (A:RadialMatrix n d)(x z:Coord n)(Z:CoeffSpace n d):
    MvPolynomial.eval x (scalarNumerator A z Z)=inner ℝ (transformedEval A (WithLp.toLp 2 (x+z))) Z:=by
  unfold scalarNumerator
  simp only [map_sum,map_mul,eval_C,shiftedTransform_eval]
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i hi
  simp [real_inner_comm, mul_comm]

def scalarDenominator (A:RadialMatrix n d)(z:Coord n):Poly n:=
  ∑i:Mono n d,(shiftedTransform A z i)^2

lemma scalarDenominator_degree (A:RadialMatrix n d)(z:Coord n):
    (scalarDenominator A z).totalDegree≤2*d:=by
  apply totalDegree_finsetSum_le
  intro i hi
  exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (shiftedTransform_degree A z i))

lemma scalarDenominator_eval (A:RadialMatrix n d)(x z:Coord n):
    MvPolynomial.eval x (scalarDenominator A z)=‖transformedEval A (WithLp.toLp 2 (x+z))‖^2:=by
  unfold scalarDenominator
  simp only [map_sum,map_pow,shiftedTransform_eval]
  rw [PiLp.norm_sq_eq_of_L2 (fun _:Mono n d=>ℝ)]
  simp [Real.norm_eq_abs, sq_abs]

def gaussianComponent (A:RadialMatrix n d)(z:Coord n)(Z:CoeffSpace n d)(x:Space n):ℝ:=
  inner ℝ (radialEval A (x+WithLp.toLp 2 z)) Z

lemma gaussianComponent_contDiff (A:RadialMatrix n d)(hA:IsUnit A)(z:Coord n)(Z:CoeffSpace n d):
    ContDiff ℝ (↑(⊤:ℕ∞)) (gaussianComponent A z Z):=by
  unfold gaussianComponent
  exact ((radialEval_contDiff A hA).comp (contDiff_id.add contDiff_const)).inner ℝ contDiff_const

lemma gaussianComponent_hasFDerivAt (A:RadialMatrix n d)(hA:IsUnit A)(z:Coord n)(Z:CoeffSpace n d)(x:Space n):
    HasFDerivAt (gaussianComponent A z Z)
      (innerSL ℝ (gradientRow A x.ofLp z Z)) x:=by
  have ht:HasFDerivAt (fun y:Space n=>y+WithLp.toLp 2 z) (ContinuousLinearMap.id ℝ (Space n)) x:=
    (hasFDerivAt_id x).add_const _
  have hg:=(((radialEval_contDiff A hA).differentiable (by simp)).differentiableAt
    (x:=x+WithLp.toLp 2 z)).hasFDerivAt.comp x ht
  have hf:HasFDerivAt (fun y:Space n=>inner ℝ Z (radialEval A (y+WithLp.toLp 2 z)))
      (innerSL ℝ Z ∘L fderiv ℝ (radialEval A) (x+WithLp.toLp 2 z)) x:=by
    simpa only [ContinuousLinearMap.comp_id,Function.comp_def,innerSL_apply_apply] using
      (innerSL ℝ Z).hasFDerivAt.comp x hg
  have he:(fun y:Space n=>inner ℝ Z (radialEval A (y+WithLp.toLp 2 z)))=gaussianComponent A z Z:=by
    funext y
    exact real_inner_comm _ _
  rw [he] at hf
  have hD:(innerSL ℝ Z ∘L fderiv ℝ (radialEval A) (x+WithLp.toLp 2 z))=
      innerSL ℝ (gradientRow A x.ofLp z Z):=by
    apply ContinuousLinearMap.ext
    intro v
    exact (ContinuousLinearMap.adjoint_inner_left (fderiv ℝ (radialEval A) (x+WithLp.toLp 2 z)) v Z).symm
  rw [hD] at hf
  exact hf

def gaussianEquation (A:RadialMatrix n d)(z:Coord n)(Z:CoeffSpace n d)(t:ℝ):Poly n:=
  (scalarNumerator A z Z)^2-C (t^2)*scalarDenominator A z

lemma gaussianEquation_degree (A:RadialMatrix n d)(z:Coord n)(Z:CoeffSpace n d)(t:ℝ):
    (gaussianEquation A z Z t).totalDegree≤2*d:=by
  unfold gaussianEquation
  apply (totalDegree_sub _ _).trans
  apply max_le
  · exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (scalarNumerator_degree A z Z))
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add];exact scalarDenominator_degree A z)

lemma gaussianEquation_eval (A:RadialMatrix n d)(hA:IsUnit A)(z:Coord n)(Z:CoeffSpace n d)(t:ℝ)(x:Coord n):
    MvPolynomial.eval x (gaussianEquation A z Z t)=
      ‖transformedEval A (WithLp.toLp 2 (x+z))‖^2*
      (gaussianComponent A z Z (WithLp.toLp 2 x)^2-t^2):=by
  unfold gaussianEquation
  simp only [map_sub,map_pow,map_mul,eval_C,scalarNumerator_eval,scalarDenominator_eval]
  have hn:‖transformedEval A (WithLp.toLp 2 (x+z))‖≠0:=
    norm_ne_zero_iff.mpr (transformedEval_ne A hA _)
  rw [gaussianComponent]
  change _=‖transformedEval A (WithLp.toLp 2 (x+z))‖^2*
    (inner ℝ (radialEval A (WithLp.toLp 2 (x+z))) Z^2-t^2)
  unfold radialEval
  rw [real_inner_smul_left]
  field_simp
  <;> ring

lemma gaussianEquation_hasFDerivAt (A:RadialMatrix n d)(hA:IsUnit A)(z:Coord n)(Z:CoeffSpace n d)(t:ℝ)
    (x:Space n)(ht:gaussianComponent A z Z x=t):
    HasFDerivAt (fun y:Space n=>MvPolynomial.eval y.ofLp (gaussianEquation A z Z t))
      ((2*t*‖transformedEval A (x+WithLp.toLp 2 z)‖^2) •
      innerSL ℝ (gradientRow A x.ofLp z Z)) x:=by
  have hg:=gaussianComponent_hasFDerivAt A hA z Z x
  have hg2:HasFDerivAt (fun y=>gaussianComponent A z Z y^2-t^2)
      ((2*t) • innerSL ℝ (gradientRow A x.ofLp z Z)) x:=by
    convert (hg.pow 2).sub_const (t^2) using 1
    rw [ht]
    norm_num
  have hD:ContDiff ℝ 1 (fun y:Space n=>‖transformedEval A (y+WithLp.toLp 2 z)‖^2):=by
    exact ((transformedEval_contDiff A).of_le (show (1:WithTop ℕ∞)≤⊤ by simp)).comp
      (contDiff_id.add contDiff_const) |>.norm_sq ℝ
  have h:= (hD.differentiable (by simp)).differentiableAt.hasFDerivAt.mul hg2
  convert h using 1
  · funext y
    exact gaussianEquation_eval A hA z Z t y.ofLp
  · rw [ht]
    simp only [sub_self,zero_smul,add_zero,zero_add,smul_smul]
    congr 1
    ring

end
end R529
