module

public import Gap.Angular.TensorHeatTimeIdentity

open MeasureTheory Filter Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ}

theorem tensorRotationHeat_fderiv_joint_continuous (hn : 0 < n)
    {W : Amb n → End n} (hW : ContDiff ℝ ∞ W) :
    Continuous (fun p : ℝ × Amb n ↦ fderiv ℝ (tensorRotationHeat hn (Real.toNNReal p.1) W) p.2) := by
  let k (x : Amb n) (T : End n) := T.adjoint * W (T x) * T
  have hk : ContDiff ℝ ∞ (Function.uncurry k) := rotationTensor_contDiff_param hW
  have hD : ContDiff ℝ ∞ (fun p : Amb n × End n => fderiv ℝ (fun y => k y p.2) p.1) := by
    apply contDiffOn_univ.mp
    have hh : ContDiffOn ℝ (∞+1) (Function.uncurry k) (univ ×ˢ univ) := hk.contDiffOn
    simpa only [univ_prod_univ] using hh.fderiv_left (n := ∞) isOpen_univ
  let arg : Amb n × TensorRotationGroup n → Amb n × End n := fun p ↦ (p.1,(p.2 : End n))
  have hCo : Continuous (fun g : TensorRotationGroup n ↦ (g : End n)) := continuous_subtypeVal
  have hArg : Continuous arg := continuous_fst.prodMk (hCo.comp continuous_snd)
  have hh : Continuous (fun p : Amb n × TensorRotationGroup n ↦ fderiv ℝ (fun y => k y (p.2 : End n)) p.1) :=
    hD.continuous.comp hArg
  have he (p : ℝ × Amb n) :
      fderiv ℝ (tensorRotationHeat hn (Real.toNNReal p.1) W) p.2 =
        ∫ g : TensorRotationGroup n, fderiv ℝ (fun y ↦ k y (g : End n)) p.2 ∂tensorHeatLaw n hn (Real.toNNReal p.1) :=
    (rotationHeat_fderiv hn (Real.toNNReal p.1) hk p.2).fderiv
  rw [funext he]
  exact rotation_integral_joint_continuous (X := Amb n) (F := Amb n →L[ℝ] End n) hn
    (f := fun p ↦ fderiv ℝ (fun y ↦ k y (p.2 : End n)) p.1) hh

theorem tensorRotationHeat_div_joint_continuous (hn : 0 < n)
    {W : Amb n → End n} (hW : ContDiff ℝ ∞ W) :
    Continuous (fun p : ℝ × Amb n ↦ divTensor (tensorRotationHeat hn (Real.toNNReal p.1) W) p.2) := by
  let D := fun p : ℝ × Amb n ↦ fderiv ℝ (tensorRotationHeat hn (Real.toNNReal p.1) W) p.2
  have hD : Continuous D := tensorRotationHeat_fderiv_joint_continuous hn hW
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let P := fun p : ℝ × Amb n ↦ proj p.2
  have hP : Continuous P := continuous_proj.comp continuous_snd
  let L : End n ≃ₗᵢ[ℝ] End n := ContinuousLinearMap.adjoint
  change Continuous (fun p : ℝ × Amb n ↦ ∑ i, P p (L (D p (P p (b i))) (P p (b i))))
  exact continuous_finsetSum _ fun i _ ↦
    hP.clm_apply ((L.continuous.comp (hD.clm_apply (hP.clm_apply continuous_const))).clm_apply
      (hP.clm_apply continuous_const))

theorem tensorRotationHeat_halfCurl_joint_continuous (hn : 0 < n)
    {W : Amb n → End n} (hW : ContDiff ℝ ∞ W) :
    Continuous (fun p : ℝ × Amb n ↦ roundTensorHalfCurlSq (tensorRotationHeat hn (Real.toNNReal p.1) W) p.2) := by
  let D := fun p : ℝ × Amb n ↦ fderiv ℝ (tensorRotationHeat hn (Real.toNNReal p.1) W) p.2
  have hD : Continuous D := tensorRotationHeat_fderiv_joint_continuous hn hW
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let P := fun p : ℝ × Amb n ↦ proj p.2
  have hP : Continuous P := continuous_proj.comp continuous_snd
  have hC (i j k : Fin (n+2)) : Continuous (fun p : ℝ × Amb n ↦
      ⟪b i, covDTensor (tensorRotationHeat hn (Real.toNNReal p.1) W) p.2 (b j) (b k)⟫_ℝ) := by
    change Continuous (fun p : ℝ × Amb n ↦ ⟪b i,P p (D p (P p (b j)) (P p (b k)))⟫_ℝ)
    exact continuous_const.inner (hP.clm_apply ((hD.clm_apply (hP.clm_apply continuous_const)).clm_apply
      (hP.clm_apply continuous_const)))
  unfold roundTensorHalfCurlSq
  dsimp only
  refine continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ ?_)
  unfold columnCurl
  exact ((hC i j k).sub (hC j i k)).pow 2

end YauGap.Geometry
