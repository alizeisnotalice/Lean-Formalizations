module

public import Gap.Geometry.TensorHeatJointContinuity
public import Gap.Geometry.TensorGradientTrace

/-! # Joint space and time continuity of the derivatives of genuine rough heat -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

private theorem rotationHeat_fderiv_joint_continuous (hn : 0 < n) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Amb n → End n → F} (hW : ContDiff ℝ ∞ (Function.uncurry W)) :
    Continuous (fun p : ℝ × Amb n =>
      fderiv ℝ (fun y => ∫ g : TensorRotationGroup n, W y (g : End n)
        ∂tensorHeatLaw n hn (Real.toNNReal p.1)) p.2) := by
  let U : Amb n × End n → Amb n →L[ℝ] F :=
    fun p => fderiv ℝ (fun y => W y p.2) p.1
  have hU : ContDiff ℝ ∞ U := by
    apply contDiffOn_univ.mp
    have h : ContDiffOn ℝ (∞+1) (Function.uncurry W) (univ ×ˢ univ) := hW.contDiffOn
    simpa only [U,univ_prod_univ] using h.fderiv_left (n := ∞) isOpen_univ
  let i : Amb n × TensorRotationGroup n → Amb n × End n := fun p => (p.1,(p.2 : End n))
  have hi : Continuous i := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have h := tensorHeatLaw_integral_joint_continuous (F := Amb n →L[ℝ] F) hn (hU.continuous.comp hi)
  have hEq (p : ℝ × Amb n) :
      fderiv ℝ (fun y => ∫ g : TensorRotationGroup n, W y (g : End n)
        ∂tensorHeatLaw n hn (Real.toNNReal p.1)) p.2 =
      ∫ g : TensorRotationGroup n, (U ∘ i) (p.2,g)
        ∂tensorHeatLaw n hn (Real.toNNReal p.1) :=
    (rotationHeat_fderiv hn (Real.toNNReal p.1) hW p.2).fderiv
  simp_rw [hEq]
  exact h

theorem tensorRotationHeat_fderiv_joint_continuous (hn : 0 < n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) :
    Continuous (fun p : ℝ × Amb n => fderiv ℝ (tensorRotationHeat hn (Real.toNNReal p.1) V) p.2) :=
  rotationHeat_fderiv_joint_continuous hn (W := fun x T => T.adjoint * V (T x) * T)
    (rotationTensor_contDiff_param hV)

theorem scalarRotationHeat_fderiv_joint_continuous (hn : 0 < n)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (fun p : ℝ × Amb n => fderiv ℝ (scalarRotationHeat hn (Real.toNNReal p.1) f) p.2) :=
  rotationHeat_fderiv_joint_continuous hn (W := fun x T => f (T x))
    (hf.comp (contDiff_snd.clm_apply contDiff_fst))

private theorem tensorLieDerivative_second_joint_continuous (hn : 0 < n) (K : End n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) :
    Continuous (fun p : ℝ × Amb n =>
      tensorLieDerivative K (tensorLieDerivative K (tensorRotationHeat hn (Real.toNNReal p.1) V)) p.2) := by
  let W := fun x (T : End n) => T.adjoint * V (T x) * T
  let U : Amb n → End n → End n := fun x T => tensorLieDerivative K (fun y => W y T) x
  let U' : Amb n → End n → End n := fun x T => tensorLieDerivative K (fun y => U y T) x
  have hW : ContDiff ℝ ∞ (Function.uncurry W) := rotationTensor_contDiff_param hV
  have hU : ContDiff ℝ ∞ (Function.uncurry U) := tensorLieDerivative_smooth_family (W := W) hW K
  have hU' : ContDiff ℝ ∞ (Function.uncurry U') := tensorLieDerivative_smooth_family (W := U) hU K
  let arg : Amb n × TensorRotationGroup n → Amb n × End n := fun p => (p.1,(p.2 : End n))
  have hArg : Continuous arg := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hU0 : Continuous (Function.uncurry U') := hU'.continuous
  have hC : Continuous (fun p : Amb n × TensorRotationGroup n => U' p.1 (p.2 : End n)) :=
    Continuous.comp (g := Function.uncurry U') (f := arg) hU0 hArg
  have hEq (p : ℝ × Amb n) :
      tensorLieDerivative K (tensorLieDerivative K (tensorRotationHeat hn (Real.toNNReal p.1) V)) p.2 =
      ∫ g : TensorRotationGroup n, U' p.2 (g : End n) ∂tensorHeatLaw n hn (Real.toNNReal p.1) :=
    tensorLieDerivative_second_rotation_integral hn (Real.toNNReal p.1) (W := W) hW K p.2
  simp_rw [hEq]
  exact tensorHeatLaw_integral_joint_continuous hn hC

theorem tensorCasimirField_heat_joint_continuous (hn : 0 < n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) :
    Continuous (fun p : ℝ × Amb n =>
      tensorCasimirField (tensorRotationHeat hn (Real.toNNReal p.1) V) p.2) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  change Continuous (fun p : ℝ × Amb n => (1/(2*(n : ℝ))) • ∑ i, ∑ j,
    tensorLieDerivative (planeKilling (e i) (e j)) (tensorLieDerivative (planeKilling (e i) (e j))
      (tensorRotationHeat hn (Real.toNNReal p.1) V)) p.2)
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    tensorLieDerivative_second_joint_continuous hn _ hV).const_smul (1/(2*(n : ℝ)))

theorem roughLapTensor_roundRoughHeat_joint_continuous (hn : 0 < n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ a b, ⟪a,V y b⟫_ℝ = ⟪b,V y a⟫_ℝ) :
    ContinuousOn
      (fun p : ℝ × Amb n => roughLapTensor (roundRoughHeat hn (Real.toNNReal p.1) V) p.2)
      (univ ×ˢ {x | ‖x‖ = Real.sqrt (n : ℝ)}) := by
  let m := (n : ℝ)+1
  let q := fun t : ℝ => Real.exp (2*m*((Real.toNNReal t : NNReal) : ℝ)/(n : ℝ))
  let w := fun t => tensorRotationHeat hn (Real.toNNReal t) V
  let p := fun t => scalarRotationHeat hn (Real.toNNReal t) (roundTensorTrace V)
  let dp := fun t => scalarRotationHeat hn (Real.toNNReal t) (lapS (roundTensorTrace V))
  let B : ℝ × Amb n → End n := fun z => tensorCasimirField (w z.1) z.2 -
    (2/(n : ℝ)) • (p z.1 z.2 • proj z.2 - m • w z.1 z.2)
  let F : ℝ × Amb n → End n := fun z =>
    q z.1 • B z + ((1-q z.1)*m⁻¹) • (dp z.1 z.2 • proj z.2)
  have hq : Continuous q := by
    let J := NNReal.continuous_coe.comp continuous_real_toNNReal
    exact Real.continuous_exp.comp ((J.const_mul (2*m)).div_const (n : ℝ))
  have hqt := hq.comp (continuous_fst (X := ℝ) (Y := Amb n))
  have hp : ContDiff ℝ ∞ (roundTensorTrace V) := contDiff_roundTensorTrace hV
  have hpj := scalarRotationHeat_joint_continuous hn hp.continuous
  have hdp := scalarRotationHeat_joint_continuous hn (contDiff_lapS hp).continuous
  have hwj := tensorRotationHeat_joint_continuous hn hV.continuous
  have hPr : Continuous (fun z : ℝ × Amb n => proj z.2) := contDiff_proj.continuous.comp continuous_snd
  have hB : Continuous B := (tensorCasimirField_heat_joint_continuous hn hV).sub
    (((hpj.smul hPr).sub (hwj.const_smul m)).const_smul (2/(n : ℝ)))
  have hF : Continuous F := (hqt.smul hB).add
    (((continuous_const.sub hqt).mul continuous_const).smul (hdp.smul hPr))
  refine hF.continuousOn.congr fun z hz => ?_
  have hx : ‖z.2‖ = Real.sqrt (n : ℝ) := hz.2
  have hs : ContDiff ℝ ∞ (w z.1) := tensorRotationHeat_contDiff hn _ hV
  have hp' : ContDiff ℝ ∞ (p z.1) := scalarRotationHeat_contDiff hn _ hp
  have hPg : ContDiff ℝ ∞ (fun y => p z.1 y • proj y) := hp'.smul contDiff_proj
  have hL := roughLapTensor_add_smul hs hPg (q z.1) ((1-q z.1)*m⁻¹) z.2
  have hW : roundRoughHeat hn (Real.toNNReal z.1) V = fun y =>
      q z.1 • w z.1 y + ((1-q z.1)*m⁻¹) • (p z.1 y • proj y) := by
    funext y
    change q z.1 • w z.1 y + ((1-q z.1)*m⁻¹*p z.1 y) • proj y = _
    rw [smul_smul]
  rw [hW,hL,roughLapTensor_scalar_metric hn hp' hx]
  change _ = q z.1 • B z + ((1-q z.1)*m⁻¹) • (dp z.1 z.2 • proj z.2)
  have hpΔ : lapS (p z.1) z.2 = dp z.1 z.2 := lapS_rotationHeat hn _ hp z.2
  have hSym' := tensorRotationHeat_symmetric hn (Real.toNNReal z.1) hV.continuous hx hSym
  have hTan' := tensorRotationHeat_tangent hn (Real.toNNReal z.1) hV.continuous hTan hSym
  have hCas := tensorCasimirField_eq_rough hn hs hTan' hx hSym'
  have hTr : roundTensorTrace (w z.1) z.2 = p z.1 z.2 :=
    tensorRotationHeat_trace hn _ hV.continuous z.2
  change tensorCasimirField (w z.1) z.2 = roughLapTensor (w z.1) z.2 +
    (2/(n : ℝ)) • (roundTensorTrace (w z.1) z.2 • proj z.2 - m • w z.1 z.2) at hCas
  rw [hTr] at hCas
  have hB' : B z = roughLapTensor (w z.1) z.2 := by
    change tensorCasimirField (w z.1) z.2 - (2/(n : ℝ)) • (p z.1 z.2 • proj z.2 - m • w z.1 z.2) = _
    rw [hCas,add_sub_cancel_right]
  rw [hpΔ,hB']

end YauGap.Geometry
