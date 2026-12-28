module

public import R529.RadialGeometry
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
namespace R529
open Set MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped Topology BigOperators NNReal ENNReal InnerProductSpace Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 3000000

variable {m p:Type*}[Fintype m][Fintype p][DecidableEq m][DecidableEq p]

lemma standard_coisometry_adjoint_norm (A:Matrix m p ℝ)(hA:A*Aᴴ=1)(v:EuclideanSpace ℝ m):
    ‖R450.matCLM Aᴴ v‖=‖v‖:=by
  have H:‖R450.matCLM Aᴴ v‖^2=‖v‖^2:=by
    rw [←real_inner_self_eq_norm_sq,←ContinuousLinearMap.adjoint_inner_left,
      ←radial_matCLM_adjoint,Matrix.conjTranspose_conjTranspose,←radial_matCLM_comp,
      hA,radial_matCLM_one,real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (R450.matCLM Aᴴ v),norm_nonneg v]

/-- The genuine standard real Gaussian is pushed to a standard real Gaussian
by an actual coisometry. -/
theorem standard_gaussian_coisometry (A:Matrix m p ℝ)(hA:A*Aᴴ=1):
    MeasurePreserving (R450.matCLM A) (stdGaussian (EuclideanSpace ℝ p)) (stdGaussian (EuclideanSpace ℝ m)):=by
  refine ⟨(R450.matCLM A).continuous.measurable,?_⟩
  apply Measure.ext_of_charFun
  ext t
  have he:charFun ((stdGaussian (EuclideanSpace ℝ p)).map (R450.matCLM A)) t=
      charFun (stdGaussian (EuclideanSpace ℝ p)) (R450.matCLM Aᴴ t):=by
    rw [charFun_apply,charFun_apply,integral_map (R450.matCLM A).continuous.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    filter_upwards with x
    rw [radial_matCLM_adjoint,ContinuousLinearMap.adjoint_inner_right]
  rw [he,charFun_stdGaussian,charFun_stdGaussian,standard_coisometry_adjoint_norm A hA]

def orthogonalRows (v:m→EuclideanSpace ℝ p):Matrix m p ℝ:=fun i j=>v i j

lemma orthogonalRows_coisometry (v:m→EuclideanSpace ℝ p)(hv:Orthonormal ℝ v):
    orthogonalRows v*(orthogonalRows v)ᴴ=1:=by
  ext i j
  have h:(orthogonalRows v*(orthogonalRows v)ᴴ) i j=inner ℝ (v i) (v j):=by
    rw [Matrix.mul_apply,EuclideanSpace.inner_eq_star_dotProduct]
    simp only [orthogonalRows,Matrix.conjTranspose_apply,star_trivial,dotProduct]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [h,orthonormal_iff_ite.mp hv,Matrix.one_apply]

lemma orthogonalRows_apply (v:m→EuclideanSpace ℝ p)(x:EuclideanSpace ℝ p)(i:m):
    R450.matCLM (orthogonalRows v) x i=inner ℝ (v i) x:=by
  rw [R450.matCLM_mulVec,EuclideanSpace.inner_eq_star_dotProduct]
  change (orthogonalRows v *ᵥ fun j=>x j) i=_
  simp only [orthogonalRows,Matrix.mulVec,dotProduct,star_trivial]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem gaussian_orthonormal_coordinates (v:m→EuclideanSpace ℝ p)(hv:Orthonormal ℝ v):
    MeasurePreserving (fun x:EuclideanSpace ℝ p=>fun i=>inner ℝ (v i) x)
      (stdGaussian (EuclideanSpace ℝ p)) (Measure.pi fun _:m=>gaussianReal 0 1):=by
  have h:=standard_gaussian_coisometry (orthogonalRows v) (orthogonalRows_coisometry v hv)
  have hP:MeasurePreserving (WithLp.ofLp (p:=2):EuclideanSpace ℝ m→(m→ℝ))
      (stdGaussian (EuclideanSpace ℝ m)) (Measure.pi fun _:m=>gaussianReal 0 1):=by
    refine ⟨(PiLp.continuous_ofLp 2 (fun _:m=>ℝ)).measurable,?_⟩
    rw [←map_pi_eq_stdGaussian,Measure.map_map (PiLp.continuous_ofLp 2 (fun _:m=>ℝ)).measurable
      (PiLp.continuous_toLp 2 (fun _:m=>ℝ)).measurable]
    simp [Function.comp_def]
  have hh:=hP.comp h
  convert hh using 1
  funext x i
  exact (orthogonalRows_apply v x i).symm

theorem gaussian_unit_scalar_law (u:EuclideanSpace ℝ p)(hu:‖u‖=1):
    MeasurePreserving (fun x:EuclideanSpace ℝ p=>inner ℝ u x)
      (stdGaussian (EuclideanSpace ℝ p)) (gaussianReal 0 1):=by
  let v:Fin 1→EuclideanSpace ℝ p:=fun _=>u
  have hv:Orthonormal ℝ v:=by
    rw [orthonormal_iff_ite]
    intro i j
    have h:i=j:=Subsingleton.elim _ _
    simp [v,h,real_inner_self_eq_norm_sq,hu]
  have h:=gaussian_orthonormal_coordinates v hv
  have hP:MeasurePreserving (fun x:Fin 1→ℝ=>x 0) (Measure.pi fun _:Fin 1=>gaussianReal 0 1) (gaussianReal 0 1):=
    ⟨measurable_pi_apply _,by rw [Measure.pi_map_eval]; simp⟩
  exact hP.comp h

theorem gaussian_unit_pair_law (u v:EuclideanSpace ℝ p)(hu:‖u‖=1)(hv:‖v‖=1)(hUV:inner ℝ u v=0):
    MeasurePreserving (fun x:EuclideanSpace ℝ p=>(inner ℝ u x,inner ℝ v x))
      (stdGaussian (EuclideanSpace ℝ p)) ((gaussianReal 0 1).prod (gaussianReal 0 1)):=by
  let b:Fin 2→EuclideanSpace ℝ p:=![u,v]
  have hb:Orthonormal ℝ b:=by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [b,real_inner_self_eq_norm_sq,hu,hv,hUV,real_inner_comm u v]
  have h:=gaussian_orthonormal_coordinates b hb
  have hP:=measurePreserving_piFinTwo (fun _:Fin 2=>gaussianReal 0 1)
  have hh:=hP.comp h
  convert hh using 1
  ext x <;> rfl

end
end R529
