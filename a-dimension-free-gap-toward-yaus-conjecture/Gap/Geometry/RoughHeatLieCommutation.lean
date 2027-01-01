module

public import Gap.Geometry.TensorRoughRotationCovariance
public import Gap.Geometry.TensorLieDivergence

/-! # The rough heat commutes with the genuine Killing Lie differentiations -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

private theorem rotation_average_fderiv (hn : 0 < n) (t : NNReal)
    {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : X → End n → F} (hk : ContDiff ℝ ∞ (Function.uncurry k)) (x : X) :
    HasFDerivAt (fun y => ∫ g : TensorRotationGroup n, k y (g : End n) ∂tensorHeatLaw n hn t)
      (∫ g : TensorRotationGroup n,
        fderiv ℝ (fun y => k y (g : End n)) x ∂tensorHeatLaw n hn t) x := by
  let U := fun y (g : TensorRotationGroup n) => k y (g : End n)
  let μ := tensorHeatLaw n hn t
  have hC : Continuous (Function.uncurry U) :=
    hk.continuous.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hD : Continuous (fun p : X × End n => fderiv ℝ (fun y => k y p.2) p.1) := by
    apply continuousOn_univ.mp
    have hs : ContDiffOn ℝ (0+1) (Function.uncurry k) (univ ×ˢ univ) :=
      (hk.of_le (by simp)).contDiffOn
    simpa only [univ_prod_univ] using (hs.fderiv_left (n := 0) isOpen_univ).continuousOn
  have hD' : Continuous (fun p : X × TensorRotationGroup n =>
      fderiv ℝ (fun y => U y p.2) p.1) :=
    hD.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hSlice (g : TensorRotationGroup n) : Differentiable ℝ (fun y => U y g) :=
    (hk.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  have hM : μ (univ : Set (TensorRotationGroup n)) ≠ ⊤ := by
    dsimp only [μ]
    rw [measure_univ]
    exact ENNReal.one_ne_top
  have hh := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := μ)
    (F := U) (x₀ := x) (u := univ) (k := univ) (s := univ) univ_mem
    isCompact_univ MeasurableSet.univ hM Subset.rfl hC.continuousOn
    (fun g _ => (hSlice g).differentiableOn) hD'.continuousOn
  simpa only [Measure.restrict_univ] using hh


private theorem rotation_average_fderiv_integrable (hn : 0 < n) (t : NNReal)
    {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : X → End n → F} (hk : ContDiff ℝ ∞ (Function.uncurry k)) (x : X) :
    Integrable (fun g : TensorRotationGroup n => fderiv ℝ (fun y => k y (g : End n)) x)
      (tensorHeatLaw n hn t) := by
  have hD : Continuous (fun p : X × End n => fderiv ℝ (fun y => k y p.2) p.1) := by
    apply continuousOn_univ.mp
    have hs : ContDiffOn ℝ (0+1) (Function.uncurry k) (univ ×ˢ univ) :=
      (hk.of_le (by simp)).contDiffOn
    simpa only [univ_prod_univ] using (hs.fderiv_left (n := 0) isOpen_univ).continuousOn
  exact (rotationHeat_compact_param hn t).integrable
    (hD.comp (continuous_const.prodMk continuous_id))


private def roughHeatPost (t : NNReal) (x : Amb n) (T : End n) : End n →L[ℝ] End n :=
  let m := (n : ℝ)+1
  let q := Real.exp (2*m*(t : ℝ)/(n : ℝ))
  let C := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
  let L : End n →L[ℝ] ℝ :=
    ((LinearMap.trace ℝ (Amb n)).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
  q • ((C T.adjoint).comp (C.flip T)) + ((1-q)*m⁻¹) • L.smulRight (proj x)

private theorem roundRoughHeat_integral_post (hn : 0 < n) (t : NNReal)
    {V : Amb n → End n} (hV : Continuous V) (x : Amb n) :
    (∫ g : TensorRotationGroup n, roughHeatPost t x (g : End n) (V ((g : End n) x))
      ∂tensorHeatLaw n hn t) = roundRoughHeat hn t V x := by
  let μ := tensorHeatLaw n hn t
  let m := (n : ℝ)+1
  let q := Real.exp (2*m*(t : ℝ)/(n : ℝ))
  let p := fun g : TensorRotationGroup n => roundTensorTrace V ((g : End n) x)
  let L : End n →L[ℝ] ℝ :=
    ((LinearMap.trace ℝ (Amb n)).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
  have hp : Continuous p := L.continuous.comp (hV.comp (continuous_subtypeVal.clm_apply continuous_const))
  have h1 : Integrable (fun g : TensorRotationGroup n => q • rotateTensor g V x) μ :=
    (rotateTensor_integrable hn t hV x).smul q
  let B : TensorRotationGroup n → End n := fun g => ((1-q)*m⁻¹) • (p g • proj x)
  have hBc : Continuous B := (hp.smul (continuous_const (y := proj x))).const_smul ((1-q)*m⁻¹)
  have h2 : Integrable (fun g : TensorRotationGroup n => ((1-q)*m⁻¹) • (p g • proj x)) μ :=
    hBc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ g, q • rotateTensor g V x + ((1-q)*m⁻¹) • (p g • proj x) ∂μ) = _
  rw [integral_add h1 h2,integral_smul,integral_smul,integral_smul_const]
  change q • tensorRotationHeat hn t V x + ((1-q)*m⁻¹) • (scalarRotationHeat hn t (roundTensorTrace V) x • proj x) = _
  rw [smul_smul]
  rfl

set_option maxHeartbeats 550000 in
private theorem roundRoughHeat_rotate_probe_derivative_zero (hn : 0 < n) (t : NNReal)
    (a b x : Amb n) {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) :
    HasDerivAt (fun s => roundRoughHeat hn t (rotateTensor (coordinateRotation a b s) V) x)
      (roundRoughHeat hn t (tensorLieDerivative (planeKilling a b) V) x) 0 := by
  let m := (n : ℝ)+1
  let q := Real.exp (2*m*(t : ℝ)/(n : ℝ))
  let K := planeKilling a b
  let g := fun s => coordinateRotation a b s
  let e := fun s => (g s : End n)
  let W : End n → End n → End n := fun A B =>
    roughHeatPost t x B (A.adjoint * V (A (B x)) * A)
  have hW : ContDiff ℝ ∞ (Function.uncurry W) := by
    let J : End n →L[ℝ] ℝ :=
      ((LinearMap.trace ℝ (Amb n)).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
    let adj := (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).toContinuousLinearEquiv
    let c : End n × End n → Amb n := fun z => z.1 (z.2 x)
    have hc : ContDiff ℝ ∞ c := contDiff_fst.clm_apply (contDiff_snd.clm_apply contDiff_const)
    let X : End n × End n → End n := fun z => z.1.adjoint * V (c z) * z.1
    have hX : ContDiff ℝ ∞ X := ((adj.contDiff.comp contDiff_fst).mul (hV.comp hc)).mul contDiff_fst
    exact ((((adj.contDiff.comp contDiff_snd).mul hX).mul contDiff_snd).const_smul q).add
      (((J.contDiff.comp hX).smul contDiff_const).const_smul ((1-q)*m⁻¹))
  have hE : HasDerivAt e K 0 := coordinateRotation_end_derivative_zero a b
  have hD := ((rotation_average_fderiv hn t (k := W) hW (e 0)).comp_hasDerivAt 0 hE)
  have hSlice (B : End n) : fderiv ℝ (fun A => W A B) (e 0) K =
      roughHeatPost t x B (tensorLieDerivative K V (B x)) := by
    let i : End n → End n × End n := fun A => (A,B)
    have hi : ContDiff ℝ ∞ i := contDiff_id.prodMk contDiff_const
    have hC : ContDiff ℝ ∞ (fun A => W A B) :=
      ContDiff.comp (g := Function.uncurry W) (f := i) hW hi
    have h0 := ((hC.differentiable (by simp) (e 0)).hasFDerivAt).comp_hasDerivAt 0 hE
    have h1 := (roughHeatPost t x B).hasFDerivAt.comp_hasDerivAt 0
      (coordinateRotation_tensor_derivative_zero a b (B x) hV)
    change HasDerivAt (fun s => W (e s) B) _ 0 at h0
    change HasDerivAt (fun s => W (e s) B) _ 0 at h1
    exact h0.unique h1
  change HasDerivAt (fun s => ∫ h : TensorRotationGroup n, W (e s) (h : End n) ∂tensorHeatLaw n hn t)
    ((∫ h : TensorRotationGroup n, fderiv ℝ (fun A => W A (h : End n)) (e 0) ∂tensorHeatLaw n hn t) K) 0 at hD
  let F := ContinuousLinearMap.apply ℝ (End n) K
  have hI := rotation_average_fderiv_integrable hn t (k := W) hW (e 0)
  change HasDerivAt _ (F (∫ h : TensorRotationGroup n,
    fderiv ℝ (fun A => W A (h : End n)) (e 0) ∂tensorHeatLaw n hn t)) 0 at hD
  rw [← F.integral_comp_comm hI] at hD
  have hDer : (∫ h : TensorRotationGroup n,
      F (fderiv ℝ (fun A => W A (h : End n)) (e 0)) ∂tensorHeatLaw n hn t) =
      ∫ h : TensorRotationGroup n, roughHeatPost t x (h : End n)
        (tensorLieDerivative K V ((h : End n) x)) ∂tensorHeatLaw n hn t :=
    integral_congr_ae (ae_of_all _ fun h => hSlice (h : End n))
  have hFun : (fun s => ∫ h : TensorRotationGroup n, W (e s) (h : End n) ∂tensorHeatLaw n hn t) =
      fun s => roundRoughHeat hn t (rotateTensor (g s) V) x := by
    funext s
    exact roundRoughHeat_integral_post hn t (contDiff_rotateTensor_fixed (g s) hV).continuous x
  rwa [hFun,hDer,roundRoughHeat_integral_post hn t (tensorLieDerivative_contDiff K hV).continuous x] at hD

/-- Heat smoothing commutes with infinitesimal spherical rotations, tested
on the actual physical sphere. -/
theorem tensorLieDerivative_roundRoughHeat (hn : 0 < n) (t : NNReal) (a b : Amb n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ u v, ⟪u,V y v⟫_ℝ = ⟪v,V y u⟫_ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    tensorLieDerivative (planeKilling a b) (roundRoughHeat hn t V) x =
      roundRoughHeat hn t (tensorLieDerivative (planeKilling a b) V) x := by
  have h₁ := coordinateRotation_tensor_derivative_zero a b x (roundRoughHeat_contDiff hn t hV)
  have h₂ := roundRoughHeat_rotate_probe_derivative_zero hn t a b x hV
  have he : (fun s => roundRoughHeat hn t (rotateTensor (coordinateRotation a b s) V) x) =
      fun s => rotateTensor (coordinateRotation a b s) (roundRoughHeat hn t V) x :=
    funext fun s => roundRoughHeat_rotateTensor hn (coordinateRotation a b s) t hV hTan hSym hx
  rw [he] at h₂
  exact h₁.unique h₂

end YauGap.Geometry
