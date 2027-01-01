module

public import Gap.Geometry.WeakRotationPair
public import Gap.Geometry.RankThreeIsometry
public import Gap.Geometry.TensorLieGreen

/-! # Concrete scalar, vector and tensor actions used by the weak angular identity -/

@[expose] public noncomputable section

open MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

def angularScalarAction (_g : TensorRotationGroup n) : ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.id ℝ ℝ

theorem angularScalarAction_continuous :
    Continuous (fun q : TensorRotationGroup n × ℝ => angularScalarAction q.1 q.2) := continuous_snd

theorem angularScalarAction_isometry (g : TensorRotationGroup n) : Isometry (angularScalarAction g) := isometry_id

def angularVectorAction (g : TensorRotationGroup n) : Amb n →L[ℝ] Amb n := (star g : End n)

theorem angularVectorAction_continuous :
    Continuous (fun q : TensorRotationGroup n × Amb n => angularVectorAction q.1 q.2) := by
  have hG : Continuous (fun g : TensorRotationGroup n => (g : End n)) := continuous_subtypeVal
  have hA : Continuous (fun g : TensorRotationGroup n => (star g : End n)) :=
    (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp hG
  exact (hA.comp continuous_fst).clm_apply continuous_snd

theorem angularVectorAction_isometry (g : TensorRotationGroup n) : Isometry (angularVectorAction g) :=
  (Unitary.linearIsometryEquiv (star g)).isometry

abbrev angularRankThreeAction (g : TensorRotationGroup n) : RankThree n →L[ℝ] RankThree n :=
  rankThreePullback (g : End n)

set_option maxHeartbeats 1500000 in
theorem rankThreePullback_joint_contDiff (n : ℕ) :
    ContDiff ℝ ∞ (fun q : End n × RankThree n => rankThreePullback q.1 q.2) := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  apply contDiff_euclidean.mpr
  rintro ⟨i,j,k⟩
  simp_rw [← rankThreePair_e (rankThreePullback _ _) i j k,rankThreePair_pullback]
  exact rankThreePair_contDiff contDiff_snd (contDiff_fst.clm_apply contDiff_const)
    (contDiff_fst.clm_apply contDiff_const) (contDiff_fst.clm_apply contDiff_const)

set_option maxHeartbeats 1500000 in
theorem angularRankThreeAction_continuous :
    Continuous (fun q : TensorRotationGroup n × RankThree n => angularRankThreeAction q.1 q.2) := by
  let j : TensorRotationGroup n × RankThree n → End n × RankThree n := fun q => (q.1,q.2)
  have hj₁ : Continuous (fun q : TensorRotationGroup n × RankThree n => (q.1 : End n)) :=
    continuous_subtypeVal.comp continuous_fst
  have hj : Continuous j := hj₁.prodMk continuous_snd
  have hg : Continuous (fun q : End n × RankThree n => rankThreePullback q.1 q.2) :=
    (rankThreePullback_joint_contDiff n).continuous
  change Continuous ((fun q : End n × RankThree n => rankThreePullback q.1 q.2) ∘ j)
  exact hg.comp hj

theorem angularRankThreeAction_isometry (g : TensorRotationGroup n) : Isometry (angularRankThreeAction g) :=
  AddMonoidHomClass.isometry_of_norm _ (rankThreePullback_norm g)

def endFromTensorCoordinates : TensorCoordinates n →ₗ[ℝ] End n where
  toFun U := ∑ i : Fin (n+2) × Fin (n+2), U.ofLp i •
    rankOne ℝ ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i.2) ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i.1)
  map_add' U V := by
    change (∑ i, (U.ofLp i+V.ofLp i) • _) = _
    simp only [add_smul,Finset.sum_add_distrib]
  map_smul' r U := by
    change (∑ i, (r*U.ofLp i) • _) = r • ∑ i,U.ofLp i • _
    simp only [mul_smul,Finset.smul_sum]

set_option maxHeartbeats 1200000 in
theorem tensorCoordinates_endFrom (U : TensorCoordinates n) :
    tensorCoordinates (endFromTensorCoordinates U) = U := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hB (i j : Fin (n+2)) : ⟪b i,b j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal i j
  ext ⟨i,j⟩
  change ⟪b j,(∑ k : Fin (n+2) × Fin (n+2),U.ofLp k • rankOne ℝ (b k.2) (b k.1)) (b i)⟫_ℝ = _
  rw [_root_.sum_apply,inner_sum,Fintype.sum_prod_type]
  calc
    _ = ∑ k : Fin (n+2),∑ l : Fin (n+2),
      U.ofLp (k,l)*(if k = i then 1 else 0)*(if j = l then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        change ⟪b j,U.ofLp (k,l) • (⟪b k,b i⟫_ℝ • b l)⟫_ℝ = _
        rw [smul_smul,real_inner_smul_right,hB k i,hB j l]
    _ = _ := by simp [mul_ite,ite_mul]

theorem endFrom_tensorCoordinates (U : End n) :
    endFromTensorCoordinates (tensorCoordinates U) = U := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have h : (endFromTensorCoordinates (tensorCoordinates U)).toLinearMap = U.toLinearMap := by
    apply b.toBasis.ext
    intro i
    apply b.repr.injective
    ext j
    rw [b.repr_apply_apply,b.repr_apply_apply]
    change (tensorCoordinates (endFromTensorCoordinates (tensorCoordinates U))).ofLp (i,j) =
      (tensorCoordinates U).ofLp (i,j)
    exact congrArg (fun W : TensorCoordinates n => W.ofLp (i,j)) (tensorCoordinates_endFrom (tensorCoordinates U))
  apply DFunLike.ext
  intro w
  exact congrArg (fun T : Amb n →ₗ[ℝ] Amb n => T w) h

def angularTensorAction (g : TensorRotationGroup n) : TensorCoordinates n →L[ℝ] TensorCoordinates n :=
  let L := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
  (tensorCoordinates (n := n)).toContinuousLinearMap.comp ((L.flip (g : End n)).comp
    ((L (star g : End n)).comp endFromTensorCoordinates.toContinuousLinearMap))

theorem angularTensorAction_continuous :
    Continuous (fun q : TensorRotationGroup n × TensorCoordinates n => angularTensorAction q.1 q.2) := by
  have hG : Continuous (fun q : TensorRotationGroup n × TensorCoordinates n => (q.1 : End n)) :=
    continuous_subtypeVal.comp continuous_fst
  have hA : Continuous (fun q : TensorRotationGroup n × TensorCoordinates n => (star q.1 : End n)) :=
    (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp hG
  have hT := endFromTensorCoordinates.toContinuousLinearMap.continuous.comp
    (continuous_snd : Continuous (Prod.snd : TensorRotationGroup n × TensorCoordinates n → TensorCoordinates n))
  change Continuous (fun q : TensorRotationGroup n × TensorCoordinates n =>
    tensorCoordinates (((star q.1 : End n)*endFromTensorCoordinates q.2)*(q.1 : End n)))
  exact (tensorCoordinates (n := n)).toContinuousLinearMap.continuous.comp ((hA.mul hT).mul hG)

theorem angularTensorAction_apply (g : TensorRotationGroup n) (V : Amb n → End n) (x : Amb n) :
    angularTensorAction g (tensorCoordinates (V ((g : End n) x))) =
      tensorCoordinates (rotateTensor g V x) := by
  change tensorCoordinates ((star g : End n)*(endFromTensorCoordinates (tensorCoordinates (V ((g : End n) x)))*
    (g : End n))) = _
  rw [endFrom_tensorCoordinates,rotateTensor,mul_assoc]

theorem angularTensorAction_isometry (g : TensorRotationGroup n) : Isometry (angularTensorAction g) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro U
  let V : Amb n → End n := fun _ => endFromTensorCoordinates U
  have hU : tensorCoordinates (V ((g : End n) (0 : Amb n))) = U := tensorCoordinates_endFrom U
  have h := hsSq_rotateTensor g V (0 : Amb n)
  unfold hsSq at h
  rw [← angularTensorAction_apply,hU] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end YauGap.Geometry
