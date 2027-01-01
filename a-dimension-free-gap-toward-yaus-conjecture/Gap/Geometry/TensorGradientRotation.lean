module

public import Gap.Geometry.TensorRoughNormIdentity

/-! # Honest spherical covariant gradients under rotation averaging -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem covDTensor_rotateTensor (g : TensorRotationGroup n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (x u : Amb n) :
    covDTensor (rotateTensor g V) x u =
      rotateTensor g (fun y => covDTensor V y ((g : End n) u)) x := by
  let G := Unitary.linearIsometryEquiv g
  let C := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
  let L := (C (star g : End n)).comp (C.flip (g : End n))
  have hD := (L.hasFDerivAt.comp (G x) ((hV.differentiable (by simp) (G x)).hasFDerivAt)).comp x
    ((g : End n).hasFDerivAt)
  change HasFDerivAt (rotateTensor g V) _ x at hD
  ext1 v
  unfold covDTensor
  rw [hD.fderiv]
  change proj x (G.symm (fderiv ℝ V (G x) (G (proj x u)) (G (proj x v)))) =
    G.symm (proj (G x) (fderiv ℝ V (G x) (proj (G x) (G u)) (proj (G x) (G v))))
  have hPu : proj (G x) (G u) = G (proj x u) := proj_rotate g x u
  have hPv : proj (G x) (G v) = G (proj x v) := proj_rotate g x v
  rw [hPu,hPv]
  let w := fderiv ℝ V (G x) (G (proj x u)) (G (proj x v))
  have hP := proj_rotate (star g) (G x) w
  change proj (G.symm (G x)) (G.symm w) = G.symm (proj (G x) w) at hP
  rwa [G.symm_apply_apply] at hP

theorem covDTensor_tensorRotationHeat (hn : 0 < n) (t : NNReal)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (x u : Amb n) :
    covDTensor (tensorRotationHeat hn t V) x u =
      ∫ g : TensorRotationGroup n,
        rotateTensor g (fun y => covDTensor V y ((g : End n) u)) x ∂tensorHeatLaw n hn t := by
  let W := fun x (T : End n) => T.adjoint * V (T x) * T
  have hW : ContDiff ℝ ∞ (Function.uncurry W) := rotationTensor_contDiff_param hV
  let C := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
  let L₀ := ContinuousLinearMap.apply ℝ (End n) (proj x u)
  let L : (Amb n →L[ℝ] End n) →L[ℝ] End n :=
    ((C (proj x)).comp (C.flip (proj x))).comp L₀
  have hD := rotationHeat_fderiv hn t hW x
  have hI := rotationHeat_fderiv_integrable (F := End n) (k := W) hn t hW x
  change HasFDerivAt (tensorRotationHeat hn t V)
    (∫ g : TensorRotationGroup n, fderiv ℝ (fun y => W y (g : End n)) x ∂tensorHeatLaw n hn t) x at hD
  change L (fderiv ℝ (tensorRotationHeat hn t V) x) = _
  rw [hD.fderiv, ← L.integral_comp_comm hI]
  apply integral_congr_ae
  exact ae_of_all _ fun g => covDTensor_rotateTensor g hV x u

theorem continuous_tensorGradient_rotation
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (x u : Amb n) :
    Continuous (fun g : TensorRotationGroup n => rotateTensor g
      (fun y => covDTensor V y ((g : End n) u)) x) := by
  have hG : Continuous (fun g : TensorRotationGroup n => (g : End n)) := continuous_subtypeVal
  let arg : TensorRotationGroup n → Amb n × Amb n := fun g => ((g : End n) x,(g : End n) u)
  let B : Amb n × Amb n → End n := fun p => covDTensor V p.1 p.2
  have hArg : Continuous arg := (hG.clm_apply continuous_const).prodMk (hG.clm_apply continuous_const)
  have hB : Continuous B := (covDTensor_contDiff_joint hV).continuous
  have hC : Continuous (fun g : TensorRotationGroup n => covDTensor V ((g : End n) x) ((g : End n) u)) :=
    Continuous.comp (g := B) (f := arg) hB hArg
  have hA : Continuous (fun g : TensorRotationGroup n => (star g : End n)) :=
    (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp hG
  exact (hA.mul hC).mul hG

/-- A scalar probability Jensen argument applied to the full Hilbert norm
after transporting the two endomorphism slots geometrically. -/
theorem tensorRotationHeat_gradient_columnSq (hn : 0 < n) (t : NNReal)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (x u : Amb n) :
    hsSq (covDTensor (tensorRotationHeat hn t V) x u) ≤
      ∫ g : TensorRotationGroup n, hsSq (covDTensor V ((g : End n) x) ((g : End n) u))
        ∂tensorHeatLaw n hn t := by
  let μ := tensorHeatLaw n hn t
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn t
  let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  let G := fun g : TensorRotationGroup n => rotateTensor g (fun y => covDTensor V y ((g : End n) u)) x
  let F := fun g : TensorRotationGroup n => J (G g)
  have hG : Continuous G := continuous_tensorGradient_rotation hV x u
  have hF : Continuous F := J.continuous.comp hG
  have hi : Integrable (fun g => ‖F g‖) μ :=
    hF.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq : Integrable (fun g => ‖F g‖^2) μ :=
    (hF.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ := weighted_square_jensen (μ := μ) (k := fun _ => 1) (f := fun g => ‖F g‖)
    (integrable_const 1) (ae_of_all _ fun _ => zero_le_one)
    (by simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul])
    (by simpa only [one_mul] using hi) (by simpa only [one_mul] using hq)
  simp only [one_mul] at hJ
  have hA : ‖∫ g, F g ∂μ‖ ≤ ∫ g, ‖F g‖ ∂μ := norm_integral_le_integral_norm _
  have hB := (pow_le_pow_left₀ (norm_nonneg _) hA 2).trans hJ
  rw [covDTensor_tensorRotationHeat hn t hV]
  change ‖J (∫ g, G g ∂μ)‖^2 ≤ _
  have hG₁ : Integrable G μ := hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← J.integral_comp_comm hG₁]
  refine hB.trans_eq (integral_congr_ae (ae_of_all _ fun g => ?_))
  exact hsSq_rotateTensor g (fun y => covDTensor V y ((g : End n) u)) x

theorem tensorGradientSq_eq_orthonormalBasis (V : Amb n → End n) (x : Amb n)
    (b : OrthonormalBasis (Fin (n+2)) ℝ (Amb n)) :
    tensorGradientSq V x = ∑ i, hsSq (covDTensor V x (b i)) := by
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
  simpa only [tensorGradientSq,hQ] using
    sum_bilinear_diagonal_basis_eq (EuclideanSpace.basisFun (Fin (n+2)) ℝ) b Q

/-- The full covariant gradient Jensen bound with the actual scalar heat on
the right. No sum over the dimension is introduced into the constant. -/
theorem tensorRotationHeat_gradientSq (hn : 0 < n) (t : NNReal) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    tensorGradientSq (tensorRotationHeat hn t V) x ≤
      scalarRotationHeat hn t (tensorGradientSq V) x := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let μ := tensorHeatLaw n hn t
  let B := fun (i : Fin (n+2)) (g : TensorRotationGroup n) =>
    hsSq (covDTensor V ((g : End n) x) ((g : End n) (e i)))
  have hI (i : Fin (n+2)) : Integrable (B i) μ := by
    let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
    have hG : Continuous (fun g : TensorRotationGroup n => (g : End n)) := continuous_subtypeVal
    let P := fun g : TensorRotationGroup n => ((g : End n) x,(g : End n) (e i))
    have hP : Continuous P := (hG.clm_apply continuous_const).prodMk (hG.clm_apply continuous_const)
    have hC : Continuous (B i) := (J.continuous.comp ((covDTensor_contDiff_joint hV).continuous.comp hP)).norm.pow 2
    exact hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∑ i, hsSq (covDTensor (tensorRotationHeat hn t V) x (e i))) ≤ _
  calc
    _ ≤ ∑ i, ∫ g, B i g ∂μ :=
      Finset.sum_le_sum (fun i _ => tensorRotationHeat_gradient_columnSq hn t hV x (e i))
    _ = ∫ g, ∑ i, B i g ∂μ :=
      (integral_finsetSum Finset.univ (fun i _ => hI i)).symm
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      let G := Unitary.linearIsometryEquiv g
      exact (tensorGradientSq_eq_orthonormalBasis V (G x) (e.map G)).symm

end YauGap.Geometry
