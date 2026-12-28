module
public import R529.StepSampleBudget

@[expose] public section
namespace R529
open MeasureTheory MeasureTheory.Measure Set Filter Finset MvPolynomial
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {n k:ℕ}

def affinePlaneSet (E:Plane n k)(y:Space n):Set (Space n):={x|x-y∈E.val}

def affinePolynomial (E:Plane n k)(y:Space n)(i:Fin (n-k)):Poly n:=
  (∑j:Fin n,C (planeFrame (complementPlane E) i j)*X j)-
    C (inner ℝ (planeFrame (complementPlane E) i) y)

lemma affinePolynomial_degree (E:Plane n k)(y:Space n)(i:Fin (n-k)):
    (affinePolynomial E y i).totalDegree≤1:=by
  apply (totalDegree_sub_C_le _ _).trans
  apply totalDegree_finsetSum_le
  intro j hj
  exact (totalDegree_mul _ _).trans (by simp)

lemma affinePolynomial_eval (E:Plane n k)(y x:Space n)(i:Fin (n-k)):
    MvPolynomial.eval x.ofLp (affinePolynomial E y i)=inner ℝ (planeFrame (complementPlane E) i) (x-y):=by
  unfold affinePolynomial
  rw [inner_sub_right]
  simp only [map_sub,_root_.map_sum,map_mul,eval_C,eval_X]
  congr 1
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Real.inner_apply,mul_comm]

lemma affinePolynomial_map (E:Plane n k)(y:Space n):
    polynomialFiberMap (affinePolynomial E y)=fun x=>planeCoordinateMap (complementPlane E) (x-y):=by
  funext x
  ext i
  change MvPolynomial.eval x.ofLp (affinePolynomial E y i)=
    (planeBasis (complementPlane E)).repr ((complementPlane E).val.orthogonalProjectionOnto (x-y)) i
  rw [affinePolynomial_eval,OrthonormalBasis.repr_apply_apply]
  exact ((complementPlane E).val.inner_orthogonalProjectionOnto_eq_of_mem_left
    (planeBasis (complementPlane E) i) (x-y)).symm

lemma affinePolynomial_fderiv (E:Plane n k)(y x:Space n):
    fderiv ℝ (polynomialFiberMap (affinePolynomial E y)) x=planeCoordinateMap (complementPlane E):=by
  rw [affinePolynomial_map]
  exact ((planeCoordinateMap (complementPlane E)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)).fderiv.trans
    (ContinuousLinearMap.comp_id _)

lemma affineCoordinate_surj (E:Plane n k):Function.Surjective (planeCoordinateMap (complementPlane E)):=by
  intro z
  let r:=(planeBasis (complementPlane E)).repr.symm z
  refine ⟨r.val,?_⟩
  unfold planeCoordinateMap
  change (planeBasis (complementPlane E)).repr ((complementPlane E).val.orthogonalProjectionOnto r.val)=z
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact (planeBasis (complementPlane E)).repr.apply_symm_apply z

lemma affineCoordinate_ker (E:Plane n k):(planeCoordinateMap (complementPlane E)).ker=E.val:=by
  ext x
  change (planeBasis (complementPlane E)).repr ((complementPlane E).val.orthogonalProjectionOnto x)=0↔x∈E.val
  rw [←map_zero (planeBasis (complementPlane E)).repr, EmbeddingLike.apply_eq_iff_eq,
    Submodule.orthogonalProjectionOnto_eq_zero_iff]
  change x∈E.valᗮᗮ↔x∈E.val
  rw [Submodule.orthogonal_orthogonal]

lemma affinePolynomial_regular (E:Plane n k)(y:Space n):
    polynomialRegular (affinePolynomial E y)=affinePlaneSet E y:=by
  ext x
  have hs:x∈regularDomain (polynomialFiberMap (affinePolynomial E y)):=by
    change Function.Surjective (fderiv ℝ (polynomialFiberMap (affinePolynomial E y)) x)
    rw [affinePolynomial_fderiv]
    exact affineCoordinate_surj E
  change (polynomialFiberMap (affinePolynomial E y) x=0 ∧
    x∈regularDomain (polynomialFiberMap (affinePolynomial E y)))↔x-y∈E.val
  rw [and_iff_left hs,affinePolynomial_map]
  change x-y∈(planeCoordinateMap (complementPlane E)).ker↔_
  rw [affineCoordinate_ker]

lemma affinePolynomial_tangent (E:Plane n k)(y x:Space n):
    tangentPlane (polynomialFiberMap (affinePolynomial E y)) (Nat.sub_add_cancel (plane_dim_le E)) x=E:=by
  apply Subtype.ext
  rw [tangentPlane_eq _ _ (show x∈regularDomain (polynomialFiberMap (affinePolynomial E y)) from by
    change Function.Surjective (fderiv ℝ (polynomialFiberMap (affinePolynomial E y)) x)
    rw [affinePolynomial_fderiv]
    exact affineCoordinate_surj E),affinePolynomial_fderiv,affineCoordinate_ker]

lemma actual_step_affine_area (P:StepDensity n)(A:RadialMatrix n P.degree)(hA:IsUnit A)
    (E:Plane n k)(y:Space n):
    (∫⁻x in affinePlaneSet E y,P.higherRawFactor A k (x.ofLp,E) ∂μHE[k])≤
      rawFiberConstant n k*(2:ℝ≥0∞)^(n-k):=by
  have H:=actual_step_algebraic_area (Nat.sub_add_cancel (plane_dim_le E)) (affinePolynomial E y) P A hA
  rw [affinePolynomial_regular] at H
  simp_rw [affinePolynomial_tangent] at H
  apply H.trans
  gcongr
  have he:(∏i:Fin (n-k),((affinePolynomial E y i).totalDegree+1))≤2^(n-k):=by
    calc
      _ ≤∏i:Fin (n-k),(2:ℕ):=Finset.prod_le_prod' fun i _=>Nat.add_le_add_right (affinePolynomial_degree E y i) 1
      _ = _:=by simp
  exact_mod_cast he

def affinePlaneParam (E:Plane n k)(y:Space n)(u:E.val):Space n:=y+u.val

lemma affinePlaneParam_isometry (E:Plane n k)(y:Space n):Isometry (affinePlaneParam E y):=by
  apply Isometry.of_dist_eq
  intro a b
  simp [affinePlaneParam,dist_eq_norm,add_sub_add_left_eq_sub]

lemma affinePlaneParam_range (E:Plane n k)(y:Space n):
    Set.range (affinePlaneParam E y)=affinePlaneSet E y:=by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    change y+u.val-y∈E.val
    simpa using u.property
  · intro hx
    refine ⟨⟨x-y,hx⟩,?_⟩
    simp [affinePlaneParam]

lemma affinePlaneParam_measure (E:Plane n k)(y:Space n):
    Measure.map (affinePlaneParam E y) volume=(μHE[k]:Measure (Space n)).restrict (affinePlaneSet E y):=by
  let f:=affinePlaneParam E y
  have hf:=affinePlaneParam_isometry E y
  have hR:range f=affinePlaneSet E y:=affinePlaneParam_range E y
  ext s hs
  rw [Measure.map_apply hf.continuous.measurable hs,Measure.restrict_apply hs,←hR]
  have H:=hf.euclideanHausdorffMeasure_image (d:=k) (f⁻¹' s)
  have heμ:(μHE[k]:Measure E.val)=volume:=by
    exact (congrArg (fun j:ℕ=>(μHE[j]:Measure E.val)) E.property).symm.trans
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  rw [heμ] at H
  have he:f '' (f⁻¹' s)=s∩range f:=image_preimage_eq_inter_range
  rw [←he]
  exact H.symm

lemma affinePlane_lintegral (E:Plane n k)(y:Space n)(f:Space n→ℝ≥0∞)(hf:Measurable f):
    (∫⁻ x in affinePlaneSet E y,f x ∂μHE[k])=∫⁻u:E.val,f (affinePlaneParam E y u):=by
  rw [←affinePlaneParam_measure,lintegral_map hf (affinePlaneParam_isometry E y).continuous.measurable]

end
end R529
