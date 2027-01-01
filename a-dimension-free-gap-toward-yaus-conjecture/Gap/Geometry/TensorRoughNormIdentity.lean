module

public import Gap.Geometry.TensorHeatHilbertSchmidt
public import Gap.Geometry.TensorRoughMetric

/-! # The pointwise square-norm identity for the physical tensor connection -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace Submodule
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

/-- The squared Hilbert norm of the true covariant tensor gradient. -/
def tensorGradientSq (V : Amb n → End n) (x : Amb n) : ℝ :=
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  ∑ i, hsSq (covDTensor V x (e i))

theorem tensorGradientSq_eq_frame (hn : 0 < n) (V : Amb n → End n)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (b : OrthonormalBasis (Fin (n+1)) ℝ (roundTangent x)) :
    tensorGradientSq V x = ∑ i, hsSq (covDTensor V x (b i : Amb n)) := by
  let z := (Real.sqrt (n : ℝ))⁻¹ • x
  let e : Fin (n+2) → Amb n := Fin.cons z (fun i => b i)
  have he : Orthonormal ℝ e := by
    change Orthonormal ℝ (Matrix.vecCons z (fun i : Fin (n+1) => (b i : Amb n)))
    refine orthonormal_vecCons_iff.mpr ⟨norm_round_radial_unit hn hx,?_,b.orthonormal⟩
    intro i
    have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property
    simp only [z,real_inner_smul_left,h,mul_zero]
  have hSpan := he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  let B := OrthonormalBasis.mk he hSpan.ge
  have hB (i : Fin (n+2)) : B i = e i := congrFun (OrthonormalBasis.coe_mk he hSpan.ge) i
  let D : Amb n →ₗ[ℝ] TensorCoordinates n :=
    { toFun := fun u => tensorCoordinates (covDTensor V x u)
      map_add' := by intro u v; rw [covDTensor_add_slot,map_add]
      map_smul' := by intro a u; rw [covDTensor_smul_slot,map_smul]; rfl }
  let Q : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => ⟪D u,D v⟫_ℝ)
      (by intro u v w; simp only [map_add,inner_add_left])
      (by intro a u v; simp only [map_smul,real_inner_smul_left,smul_eq_mul])
      (by intro u v w; simp only [map_add,inner_add_right])
      (by intro a u v; simp only [map_smul,real_inner_smul_right,smul_eq_mul])
  have hQ (u : Amb n) : Q u u = hsSq (covDTensor V x u) := by
    change ⟪D u,D u⟫_ℝ = ‖D u‖^2
    exact real_inner_self_eq_norm_sq _
  have h := sum_bilinear_diagonal_basis_eq (EuclideanSpace.basisFun (Fin (n+2)) ℝ) B Q
  simp only [hB,hQ] at h
  rw [Fin.sum_univ_succ (f := fun i => hsSq (covDTensor V x (e i)))] at h
  change tensorGradientSq V x = hsSq (covDTensor V x z) +
    ∑ i : Fin (n+1), hsSq (covDTensor V x (b i : Amb n)) at h
  have hz : proj x z = 0 := by
    change proj x ((Real.sqrt (n : ℝ))⁻¹ • x) = 0
    rw [map_smul,proj_position_zero hn hx,smul_zero]
  have hDz : covDTensor V x z = 0 := by
    unfold covDTensor
    rw [hz,map_zero,ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero]
  simpa only [hDz,hsSq,map_zero,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_add] using h

private theorem coordinateRotation_hsSq_second (a b x : Amb n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) :
    let K := planeKilling a b
    deriv (deriv (fun t => hsSq (rotateTensor (coordinateRotation a b t) V x))) 0 =
      2 * ⟪tensorCoordinates (V x),
        tensorCoordinates (tensorLieDerivative K (tensorLieDerivative K V) x)⟫_ℝ +
      2 * hsSq (tensorLieDerivative K V x) := by
  let K := planeKilling a b
  let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  let W := fun t : ℝ => J (rotateTensor (coordinateRotation a b t) V x)
  let DW := fun t : ℝ => J (rotateTensor (coordinateRotation a b t) (tensorLieDerivative K V) x)
  have hD (t : ℝ) : HasDerivAt W (DW t) t :=
    J.hasFDerivAt.comp_hasDerivAt t (coordinateRotation_tensor_derivative a b x hV t)
  have hDD (t : ℝ) :
      HasDerivAt DW (J (rotateTensor (coordinateRotation a b t)
        (tensorLieDerivative K (tensorLieDerivative K V)) x)) t :=
    J.hasFDerivAt.comp_hasDerivAt t (coordinateRotation_tensor_derivative a b x (tensorLieDerivative_contDiff K hV) t)
  have hDer : deriv (fun t => ‖W t‖^2) = fun t => 2 * ⟪W t,DW t⟫_ℝ := by
    funext t
    rw [(hD t).norm_sq.deriv,real_inner_comm]
  change deriv (deriv (fun t => ‖W t‖^2)) 0 = _
  rw [hDer]
  have h := ((hD 0).inner ℝ (hDD 0)).const_mul 2
  rw [h.deriv,real_inner_self_eq_norm_sq]
  have hI (T : Amb n → End n) : rotateTensor (coordinateRotation a b 0) T x = T x := by
    rw [coordinateRotation_zero]
    simp [rotateTensor]
  change 2*(⟪J (rotateTensor (coordinateRotation a b 0) V x),
      J (rotateTensor (coordinateRotation a b 0) (tensorLieDerivative K (tensorLieDerivative K V)) x)⟫_ℝ +
    ‖J (rotateTensor (coordinateRotation a b 0) (tensorLieDerivative K V) x)‖^2) = _
  rw [hI,hI,hI]
  change 2 * (⟪J (V x), J (tensorLieDerivative K (tensorLieDerivative K V) x)⟫_ℝ +
      hsSq (tensorLieDerivative K V x)) =
    2 * ⟪J (V x), J (tensorLieDerivative K (tensorLieDerivative K V) x)⟫_ℝ +
      2 * hsSq (tensorLieDerivative K V x)
  ring

/-- The rough Laplacian satisfies the actual metric square identity, with no
dimension factor in the tensor Dirichlet term. -/
theorem lapS_hsSq (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    lapS (fun y => hsSq (V y)) x =
      2 * ⟪tensorCoordinates (V x),tensorCoordinates (roughLapTensor V x)⟫_ℝ +
      2 * tensorGradientSq V x := by
  have hDim : Module.finrank ℝ (roundTangent x) = n+1 := by
    have : Fact (Module.finrank ℝ (Amb n) = (n+1)+1) := ⟨finrank_euclideanSpace_fin⟩
    apply Submodule.finrank_orthogonal_span_singleton
    intro h
    exact (Real.sqrt_pos.mpr (show (0 : ℝ) < n from by exact_mod_cast hn)).ne'
      (hx.symm.trans (by simp [h]))
  let b := (stdOrthonormalBasis ℝ (roundTangent x)).reindex (finCongr hDim)
  let w : Amb n := b 0
  have hw : ‖w‖ = 1 := b.orthonormal.norm_eq_one 0
  have hTan' (i : Fin (n+1)) : ⟪(b i : Amb n),x⟫_ℝ = 0 :=
    (real_inner_comm x (b i : Amb n)).trans
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property)
  have hproj : proj x w = w := by
    have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b 0).property
    change ⟪x,w⟫_ℝ = 0 at h
    rw [proj_apply,h,zero_smul,smul_zero,sub_zero]
  have hwP : ⟪w,proj x w⟫_ℝ = 1 := by rw [hproj,real_inner_self_eq_norm_sq,hw,one_pow]
  let f := fun y => hsSq (V y)
  let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  have hf : ContDiff ℝ ∞ f := (J.contDiff.comp hV).norm_sq ℝ
  let M := fun y => f y • proj y
  have hM : ContDiff ℝ ∞ M := hf.smul contDiff_proj
  have hMtan : TangentRoundTensor M := by
    intro y hy
    constructor
    · change f y • proj y y = 0
      rw [proj_position_zero hn hy,smul_zero]
    · intro u
      change ⟪f y • proj y u,y⟫_ℝ = 0
      rw [real_inner_smul_left,proj_tangent hn hy,mul_zero]
  let L := (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ (Amb n) w)
  have hSumL : (∑ i : Fin (n+1), L (covDTensor (fun y => covDTensor M y (b i : Amb n)) x (b i : Amb n))) =
      lapS f x := by
    rw [← map_sum]
    change L (roughLapTensorInFrame b M) = _
    rw [← roughLapTensor_eq_frame hn hM hx,roughLapTensor_scalar_metric hn hf hx]
    change ⟪w,lapS f x • proj x w⟫_ℝ = _
    rw [real_inner_smul_right,hwP,mul_one]
  have hLocal (i : Fin (n+1)) :
      L (covDTensor (fun y => covDTensor M y (b i : Amb n)) x (b i : Amb n)) =
        2 * ⟪J (V x), J (covDTensor (fun y => covDTensor V y (b i : Amb n)) x (b i : Amb n))⟫_ℝ +
        2 * hsSq (covDTensor V x (b i : Amb n)) := by
    let a := (n : ℝ)⁻¹ • x
    let u : Amb n := b i
    let K := planeKilling a u
    let g := fun t => coordinateRotation a u t
    have hK : K = (n : ℝ)⁻¹ • planeKilling x u := planeKilling_smul_first _ _ _
    have hxu : K x = u := hK ▸ (planeKilling_horizontal hn hx (hTan' i)).1
    have hKhor (v : Amb n) : proj x (K (proj x v)) = 0 := by
      rw [hK]
      exact DFunLike.congr_fun (planeKilling_horizontal hn hx (hTan' i)).2 v
    have h1 := coordinateRotation_tensorProbe_deriv2 a u x w w hM
    have h2 := coordinateRotation_hsSq_second a u x hV
    change deriv (deriv (fun t => hsSq (rotateTensor (g t) V x))) 0 = _ at h2
    have hProbe : (fun t => ⟪w,rotateTensor (g t) M x w⟫_ℝ) =
        fun t => hsSq (rotateTensor (g t) V x) := by
      funext t
      rw [rotateTensor_scalar_metric (g t) f x,hsSq_rotateTensor]
      change ⟪w, f ((g t : End n) x) • proj x w⟫_ℝ = f ((g t : End n) x)
      rw [real_inner_smul_right,hwP,mul_one]
    rw [hProbe,h2] at h1
    change _ = L (tensorLieDerivative K (tensorLieDerivative K M) x) at h1
    rw [tensorLieDerivative_of_horizontal_planar a u hV hTan hx hKhor] at h1
    rw [show planeKilling a u x = K x from rfl,hxu] at h1
    change 2 * ⟪J (V x), J (tensorLieDerivative K (tensorLieDerivative K V) x)⟫_ℝ +
      2 * hsSq (covDTensor V x u) = L (tensorLieDerivative K (tensorLieDerivative K M) x) at h1
    rw [hK, tensorLieDerivative_horizontal_second hn hV hTan hx (hTan' i),
      tensorLieDerivative_horizontal_second hn hM hMtan hx (hTan' i)] at h1
    exact h1.symm
  rw [← hSumL]
  simp_rw [hLocal,Finset.sum_add_distrib,← Finset.mul_sum,← inner_sum,← map_sum]
  rw [tensorGradientSq_eq_frame hn V hx b, roughLapTensor_eq_frame hn hV hx b]
  rfl

end YauGap.Geometry
