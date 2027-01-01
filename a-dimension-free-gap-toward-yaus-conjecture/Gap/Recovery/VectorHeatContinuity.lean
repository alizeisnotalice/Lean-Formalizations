module

public import Gap.Recovery.VectorHeatSemigroup
public import Gap.Geometry.TensorHeatGeneratorContinuity
public import Gap.Angular.RotationJointContinuity

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

private theorem vectorLieDerivative_family_contDiff
    {W : Amb n → End n → Amb n} (hW : ContDiff ℝ ∞ (Function.uncurry W)) (K : End n) :
    ContDiff ℝ ∞ (fun p : Amb n × End n =>
      vectorLieDerivative K (fun y => W y p.2) p.1) := by
  have hD : ContDiff ℝ ∞ (fun p : Amb n × End n => fderiv ℝ (fun y => W y p.2) p.1) := by
    apply contDiffOn_univ.mp
    have hh : ContDiffOn ℝ (∞+1) (Function.uncurry W) (univ ×ˢ univ) := hW.contDiffOn
    simpa only [univ_prod_univ] using hh.fderiv_left (n := ∞) isOpen_univ
  exact (hD.clm_apply (K.contDiff.comp contDiff_fst)).sub (K.contDiff.comp hW)

private theorem vectorLieDerivative_integral (hn : 0 < n) (t : NNReal)
    {W : Amb n → End n → Amb n} (hW : ContDiff ℝ ∞ (Function.uncurry W))
    (K : End n) (x : Amb n) :
    vectorLieDerivative K (fun y => ∫ g : TensorRotationGroup n, W y (g : End n) ∂tensorHeatLaw n hn t) x =
      ∫ g : TensorRotationGroup n,
        vectorLieDerivative K (fun y => W y (g : End n)) x ∂tensorHeatLaw n hn t := by
  let μ := tensorHeatLaw n hn t
  let D := fun g : TensorRotationGroup n => fderiv ℝ (fun y => W y (g : End n)) x
  let F := fun g : TensorRotationGroup n => W x (g : End n)
  let L := ContinuousLinearMap.apply ℝ (Amb n) (K x)
  have hD := rotationHeat_fderiv hn t hW x
  have hiD := rotationHeat_fderiv_integrable (F := Amb n) (k := W) hn t hW x
  have hC : Continuous (W x) := hW.continuous.comp ((continuous_const (y := x)).prodMk continuous_id)
  have hiF : Integrable F μ := (rotationHeat_compact_param hn t).integrable hC
  unfold vectorLieDerivative
  rw [hD.fderiv]
  change L (∫ g, D g ∂μ) - K (∫ g, F g ∂μ) =
    ∫ g, L (D g) - K (F g) ∂μ
  rw [← L.integral_comp_comm hiD,← K.integral_comp_comm hiF]
  exact (integral_sub (L.integrable_comp hiD) (K.integrable_comp hiF)).symm

private theorem vectorLieDerivative_second_integral (hn : 0 < n) (t : NNReal)
    {W : Amb n → End n → Amb n} (hW : ContDiff ℝ ∞ (Function.uncurry W)) (K : End n) (x : Amb n) :
    vectorLieDerivative K
      (vectorLieDerivative K (fun y => ∫ g : TensorRotationGroup n, W y (g : End n) ∂tensorHeatLaw n hn t)) x =
      ∫ g : TensorRotationGroup n, vectorLieDerivative K (vectorLieDerivative K (fun y => W y (g : End n))) x
        ∂tensorHeatLaw n hn t := by
  let U : Amb n → End n → Amb n := fun x T => vectorLieDerivative K (fun y => W y T) x
  have hU : ContDiff ℝ ∞ (Function.uncurry U) := vectorLieDerivative_family_contDiff hW K
  rw [funext (vectorLieDerivative_integral hn t (W := W) hW K)]
  exact vectorLieDerivative_integral hn t (W := U) hU K x

theorem vectorRotationHeat_joint_continuous (hn : 0 < n)
    {Y : Amb n → Amb n} (hY : Continuous Y) :
    Continuous (fun p : ℝ × Amb n => vectorRotationHeat hn (Real.toNNReal p.1) Y p.2) := by
  let G := TensorRotationGroup n
  have hG : Continuous (fun g : G => (g : End n)) := continuous_subtypeVal
  have hA : Continuous (fun g : G => (star g : End n)) :=
    (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp hG
  have h : Continuous (fun p : Amb n × G => rotateVector p.2 Y p.1) :=
    (hA.comp continuous_snd).clm_apply (hY.comp ((hG.comp continuous_snd).clm_apply continuous_fst))
  exact rotation_integral_joint_continuous hn h

set_option maxHeartbeats 650000 in
theorem vectorCasimirField_heat_joint_continuous (hn : 0 < n)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) :
    Continuous (fun p : ℝ × Amb n => vectorCasimirField (vectorRotationHeat hn (Real.toNNReal p.1) Y) p.2) := by
  let k := fun (x : Amb n) (T : End n) => T.adjoint (Y (T x))
  have hk : ContDiff ℝ ∞ (Function.uncurry k) := rotationVector_contDiff_param hY
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let K := fun i j => planeKilling (e i) (e j)
  let F (i j : Fin (n+2)) (p : ℝ × Amb n) :=
    vectorLieDerivative (K i j) (vectorLieDerivative (K i j) (vectorRotationHeat hn (Real.toNNReal p.1) Y)) p.2
  have hStep (i j : Fin (n+2)) : Continuous (F i j) := by
    let K' := K i j
    let W := fun (y : Amb n) (T : End n) => vectorLieDerivative K' (fun y => k y T) y
    have hW : ContDiff ℝ ∞ (Function.uncurry W) := vectorLieDerivative_family_contDiff hk K'
    have hD : ContDiff ℝ ∞ (fun p : Amb n × End n =>
        vectorLieDerivative K' (fun y => W y p.2) p.1) :=
      vectorLieDerivative_family_contDiff hW K'
    let L := fun p : Amb n × TensorRotationGroup n => vectorLieDerivative K' (fun y => W y (p.2 : End n)) p.1
    have hco : Continuous (fun g : TensorRotationGroup n => (g : End n)) := continuous_subtypeVal
    have hparam : Continuous (fun p : Amb n × TensorRotationGroup n => (p.1,(p.2 : End n))) :=
      continuous_fst.prodMk (hco.comp continuous_snd)
    have hL : Continuous L := by
      change Continuous ((fun p : Amb n × End n => vectorLieDerivative K' (fun y => W y p.2) p.1) ∘
        (fun p : Amb n × TensorRotationGroup n => (p.1,(p.2 : End n))))
      exact hD.continuous.comp hparam
    have he (p : ℝ × Amb n) : F i j p =
        ∫ g, L (p.2,g) ∂tensorHeatLaw n hn (Real.toNNReal p.1) :=
      vectorLieDerivative_second_integral hn _ hk K' p.2
    rw [funext he]
    exact rotation_integral_joint_continuous hn hL
  let M := (1/(2*(n : ℝ)) : ℝ)
  let S := fun p : ℝ × Amb n => ∑ i, ∑ j, F i j p
  have hS : Continuous S := continuous_finsetSum Finset.univ fun i _ =>
    continuous_finsetSum Finset.univ fun j _ => hStep i j
  change Continuous (M • S)
  exact hS.const_smul M

theorem vectorCasimirField_heat_time_continuous (hn : 0 < n)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) (x : Amb n) :
    Continuous (fun t : ℝ => vectorCasimirField (vectorRotationHeat hn (Real.toNNReal t) Y) x) := by
  let J : ℝ → ℝ × Amb n := fun t => (t,x)
  have hJ : Continuous J := continuous_id.prodMk continuous_const
  change Continuous ((fun p : ℝ × Amb n =>
    vectorCasimirField (vectorRotationHeat hn (Real.toNNReal p.1) Y) p.2) ∘ J)
  exact (vectorCasimirField_heat_joint_continuous hn hY).comp hJ

/-- The true positive-time one-form heat equation on the sphere, in every
scalar coefficient and with the Ricci-one shift. -/
theorem actual_vector_rotation_heat_derivative (hn : 0 < n)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (hTan : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ⟪Y y,y⟫_ℝ = 0)
    (v : Amb n) {t : ℝ} (ht : 0 < t) :
    let W := vectorRotationHeat hn (Real.toNNReal t) Y
    HasDerivAt (fun r : ℝ => ⟪v,vectorRotationHeat hn (Real.toNNReal r) Y x⟫_ℝ)
      ⟪v,roughLapVector W x-W x⟫_ℝ t := by
  let F := fun t : ℝ => ⟪v,vectorRotationHeat hn (Real.toNNReal t) Y x⟫_ℝ
  let L := innerSL ℝ v
  let D := fun t : ℝ => L (vectorCasimirField (vectorRotationHeat hn (Real.toNNReal t) Y) x)
  have hF : Continuous F := L.continuous.comp (tensorHeatLaw_integral_continuous hn
    (continuous_rotateVector hY.continuous x))
  have hD : Continuous D := L.continuous.comp (vectorCasimirField_heat_time_continuous hn hY x)
  have hInt (r : ℝ) (hr : 0 ≤ r) : (∫ s in 0..r, D s) = F r-F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hr hF.continuousOn
      (fun s hs => (round_vector_heat_derivative_right hn hY x v hs.1.le).mono fun _ h => h.le)
      (hD.intervalIntegrable 0 r)
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hD.intervalIntegrable 0 t) hD.aestronglyMeasurable.stronglyMeasurableAtFilter hD.continuousAt
  have he : (fun r => (∫ s in 0..r, D s)+F 0) =ᶠ[𝓝 t] F := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    rw [hInt r (mem_Ioi.mp hr).le,sub_add_cancel]
  have hP := (hd.add_const (F 0)).congr_of_eventuallyEq he.symm
  let W := vectorRotationHeat hn (Real.toNNReal t) Y
  have hW : ContDiff ℝ ∞ W := vectorRotationHeat_contDiff hn _ hY
  have hWT (y : Amb n) (hy : ‖y‖ = Real.sqrt (n : ℝ)) : ⟪W y,y⟫_ℝ = 0 :=
    vectorRotationHeat_tangent hn _ hY.continuous hTan hy
  have hVal : D t = ⟪v,roughLapVector W x-W x⟫_ℝ := by
    change L (vectorCasimirField W x) = _
    rw [vectorCasimirField_eq_rough hn hW hWT hx]
    rfl
  rwa [hVal] at hP

end YauGap.Recovery
