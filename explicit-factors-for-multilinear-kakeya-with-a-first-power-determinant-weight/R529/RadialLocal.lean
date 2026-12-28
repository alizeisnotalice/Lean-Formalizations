module
public import R529.LocalDeterminant
public import R529.RadialStopping

@[expose] public section
namespace R529
open MeasureTheory Set Finset Matrix Filter
open scoped Topology BigOperators ENNReal InnerProductSpace MatrixOrder
noncomputable section
set_option maxHeartbeats 5000000

variable {n d:ℕ}

def toSpaceCLM (n:ℕ):Coord n→L[ℝ] Space n:=
  (WithLp.linearEquiv 2 ℝ (Coord n)).symm.toLinearMap.toContinuousLinearMap

lemma radialCoords_contDiff (A:RadialMatrix n d)(hA:IsUnit A):ContDiff ℝ 1 (radialCoords A):=
  ((radialEval_contDiff A hA).of_le (by simp)).comp (toSpaceCLM n).contDiff

lemma radialCoords_speed (A:RadialMatrix n d)(hA:IsUnit A)(x v:Coord n):
    coordSpeed (radialCoords A) x v=directionalSpeed A (WithLp.toLp 2 x) (WithLp.toLp 2 v):=by
  have H:=((radialEval_contDiff A hA).differentiable (by simp) (toSpaceCLM n x)).hasFDerivAt.comp x (toSpaceCLM n).hasFDerivAt
  have HD:HasFDerivAt (radialCoords A) _ x:=H
  rw [coordSpeed,HD.fderiv,ContinuousLinearMap.comp_apply]
  rfl

lemma radialMoment_unit (A:RadialMatrix n d)(hA:IsUnit A)(ν:Measure (Coord n))[IsFiniteMeasure ν]
    (hM:radialTarget A ν)(u:CoeffSpace n d)(hu:‖u‖=1):
    (∫x,(inner ℝ u (radialCoords A x))^2 ∂ν)≤2/(monoCount n d:ℝ):=by
  let w:Mono n d→ℝ:=WithLp.ofLp u
  have hPSD:=Matrix.le_iff.mp hM
  have H:= (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPSD).2 w
  rw [star_trivial,Matrix.sub_mulVec,dotProduct_sub,smul_mulVec,Matrix.one_mulVec,dotProduct_smul,
    momentMatrix_quadratic A hA ν] at H
  have hw:w⬝ᵥw=1:=by
    have hh:=real_inner_self_eq_norm_sq u
    rw [hu,one_pow,EuclideanSpace.inner_eq_star_dotProduct,star_trivial] at hh
    exact hh
  rw [hw,smul_eq_mul,mul_one] at H
  have he(x:Coord n):inner ℝ u (radialCoords A x)=∑i,w i*radialCoords A x i:=by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct]
    apply sum_congr rfl
    intro i hi
    dsimp [w]
    ring
  simp_rw [he]
  linarith

lemma radialMoment_integrable (A:RadialMatrix n d)(hA:IsUnit A)(ν:Measure (Coord n))[IsFiniteMeasure ν]
    (u:CoeffSpace n d)(hu:‖u‖=1):Integrable (fun x=>(inner ℝ u (radialCoords A x))^2) ν:=by
  apply (integrable_const (1:ℝ)).mono'
  · exact (((innerSL ℝ u).continuous.comp (radialCoords_continuous A hA)).pow _).aestronglyMeasurable
  · filter_upwards with x
    have H:=abs_real_inner_le_norm u (radialCoords A x)
    rw [hu,radialCoords_norm A hA,one_mul] at H
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (inner ℝ u (radialCoords A x)),abs_nonneg (inner ℝ u (radialCoords A x))]

lemma radial_local_covariance (A:RadialMatrix n d)(hA:IsUnit A)(ν:Measure (Coord n))[IsFiniteMeasure ν]
    (hM:radialTarget A ν)(a:Coord n){s m:ℝ}(hm:0<m)
    (hDensity:ENNReal.ofReal m • volume.restrict (cubeRect a s)≤ν)
    (u:CoeffSpace n d)(hu:‖u‖=1):
    (∫x in cubeRect a s,(inner ℝ u (radialCoords A x))^2)≤2/(m*(monoCount n d:ℝ)):=by
  have H:=integral_mono_measure hDensity (Eventually.of_forall (fun x=>sq_nonneg (inner ℝ u (radialCoords A x))))
    (radialMoment_integrable A hA ν u hu)
  rw [integral_smul_measure,ENNReal.toReal_ofReal hm.le,smul_eq_mul] at H
  have HH:=H.trans (radialMoment_unit A hA ν hM u hu)
  apply (le_div_iff₀ (mul_pos hm (by exact_mod_cast monoCount_pos n d))).mpr
  have hD:0<(monoCount n d:ℝ):=by exact_mod_cast monoCount_pos n d
  have hp: m*(∫x in cubeRect a s,(inner ℝ u (radialCoords A x))^2)*(monoCount n d:ℝ)≤2:=(le_div_iff₀ hD).mp HH
  nlinarith only [hp]

/-- Original Lemma 5.1: genuine density domination on Q and the exact
radial-isotropy matrix inequality imply first-power local determinant. -/
theorem actual_local_determinant (hn:0<n)(A:RadialMatrix n d)(hA:IsUnit A)(ν:Measure (Coord n))[IsFiniteMeasure ν]
    (hM:radialTarget A ν)(a:Coord n){s m:ℝ}(hs:0<s)(hm:0<m)
    (hDensity:ENNReal.ofReal m • volume.restrict (cubeRect a s)≤ν)
    (v:Fin n→Space n)(hv:∀i,‖v i‖=1):
    (m*(monoCount n d:ℝ))*|(columns (fun i=>WithLp.ofLp (v i))).det|≤((2:ℝ)^22)^n*
      ∏i:Fin n,((n:ℝ)^2/s+(s^n)⁻¹*∫x in cubeRect a s,directionalSpeed A (WithLp.toLp 2 x) (v i)):=by
  have H:=actual_local_determinant_of_covariance hn (radialCoords_contDiff A hA)
    (radialCoords_norm A hA) a hs (mul_pos hm (by exact_mod_cast monoCount_pos n d))
    (fun i=>WithLp.ofLp (v i)) (fun i j=>by
      have H:=PiLp.norm_apply_le (v i) j
      rwa [Real.norm_eq_abs,hv i] at H) (radial_local_covariance A hA ν hM a hm hDensity)
  simp_rw [radialCoords_speed A hA,WithLp.toLp_ofLp] at H
  exact H

end
end R529
