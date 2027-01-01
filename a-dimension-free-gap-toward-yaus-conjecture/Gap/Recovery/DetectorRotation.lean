module

public import Gap.Recovery.ActualTraceDetection
public import Gap.Geometry.HeatDensityComparison
public import Gap.Geometry.TensorHeatStationarity

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Metric
open scoped ContDiff InnerProductSpace

variable {n : ℕ}

/-- A transported detector signal at the output of an actual rotation.
The input position is recovered by the inverse isometry. -/
def transportedDetector (a : ℝ) (Y : Amb n → Amb n) (ψ : Amb n → ℝ)
    (A : Amb n → End n) (g : TensorRotationGroup n) (y : Amb n) : ℝ :=
  let x := (Unitary.linearIsometryEquiv g).symm y
  ψ x * LinearMap.trace ℝ (Amb n)
    ((fderiv ℝ (radialDetector a) (Y x)).comp
      (rotateTensor g (complement A) x)).toLinearMap

theorem radialDetector_trace_pos_unit {a : ℝ} (ha : 0 < a) (w : Amb n) (T : End n)
    (hT : ∀ u v, ⟪T u,v⟫_ℝ = ⟪u,T v⟫_ℝ) (hPos : ∀ u, 0 ≤ ⟪T u,u⟫_ℝ)
    (hTr : LinearMap.trace ℝ (Amb n) T.toLinearMap = 1) :
    let u := LinearMap.trace ℝ (Amb n) ((fderiv ℝ (radialDetector a) w).comp T).toLinearMap
    0 ≤ u ∧ u ≤ 1 ∧ (‖w‖ ≤ a → u = 1) := by
  let D := fderiv ℝ (radialDetector a) w
  let tr := LinearMap.trace ℝ (Amb n)
  have he : tr (D.comp T).toLinearMap = tr (T.comp D).toLinearMap := by
    rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.trace_comp_comm']
  have hPosD (u : Amb n) : 0 ≤ ⟪D u,u⟫_ℝ :=
    (radialDetector_derivative_bounds ha w u).1
  have hPosC (u : Amb n) : 0 ≤ ⟪(ContinuousLinearMap.id ℝ (Amb n)-D) u,u⟫_ℝ := by
    change 0 ≤ ⟪u-D u,u⟫_ℝ
    rw [inner_sub_left,real_inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (radialDetector_derivative_bounds ha w u).2
  have hh := trace_comp_nonneg T _ hT hPos hPosC
  rw [ContinuousLinearMap.comp_sub,ContinuousLinearMap.comp_id,ContinuousLinearMap.toLinearMap_sub,
    map_sub,hTr] at hh
  refine ⟨he ▸ trace_comp_nonneg T D hT hPos hPosD, ?_, ?_⟩
  · change tr (D.comp T).toLinearMap ≤ 1
    rw [he]
    exact sub_nonneg.mp hh
  · intro hw
    change tr (D.comp T).toLinearMap = 1
    rw [show D = ContinuousLinearMap.id ℝ (Amb n) from radialDetector_fderiv_eq_id ha w hw,
      ContinuousLinearMap.id_comp,hTr]

theorem transportedDetector_bounds (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    {Y : Amb n → Amb n} {ψ : Amb n → ℝ} {A : Amb n → End n}
    (hA : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → Admissible y (A y))
    (hψ : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → 0 ≤ ψ x ∧ ψ x ≤ 1)
    (g : TensorRotationGroup n) {y : Amb n} (hy : ‖y‖ = Real.sqrt (n : ℝ)) :
    let x := (Unitary.linearIsometryEquiv g).symm y
    let W := transportedDetector a Y ψ A g y
    0 ≤ W ∧ W ≤ 1 ∧ (‖Y x‖ ≤ a → W = ψ x) := by
  let G := Unitary.linearIsometryEquiv g
  let x := G.symm y
  let T := rotateTensor g (complement A) x
  have hx : ‖x‖ = Real.sqrt (n : ℝ) := (G.symm.norm_map y).trans hy
  have hGx : (g : End n) x = y := G.apply_symm_apply y
  have hAd := hA y hy
  have hTr : LinearMap.trace ℝ (Amb n) T.toLinearMap = 1 := by
    unfold T
    rw [rotateTensor_trace,hGx,trace_complement hn hy hAd]
  have hPos (u : Amb n) : 0 ≤ ⟪T u,u⟫_ℝ := by
    rw [real_inner_comm]
    unfold T
    rw [rotateTensor_pair,hGx,real_inner_comm]
    exact complement_pos hn hy hAd _
  have hSym (u v : Amb n) : ⟪T u,v⟫_ℝ = ⟪u,T v⟫_ℝ := by
    calc
      ⟪T u,v⟫_ℝ = ⟪v,T u⟫_ℝ := real_inner_comm _ _
      _ = ⟪(g : End n) v, complement A y ((g : End n) u)⟫_ℝ := by
        unfold T
        rw [rotateTensor_pair,hGx]
      _ = ⟪(g : End n) u, complement A y ((g : End n) v)⟫_ℝ :=
        (complement_symmetric hAd _ _).symm.trans (real_inner_comm _ _)
      _ = ⟪u,T v⟫_ℝ := by unfold T; rw [rotateTensor_pair,hGx]
  have hT' := radialDetector_trace_pos_unit ha (Y x) T hSym hPos hTr
  obtain ⟨hψ₀,hψ₁⟩ := hψ x hx
  dsimp only [transportedDetector]
  change 0 ≤ ψ x * _ ∧ ψ x * _ ≤ 1 ∧ _
  refine ⟨mul_nonneg hψ₀ hT'.1,(mul_le_of_le_one_right hψ₀ hT'.2.1).trans hψ₁,?_⟩
  intro hw
  change ψ x * _ = ψ x
  rw [hT'.2.2 hw,mul_one]

private theorem supported_rotation_integrable {μ : Measure (TensorRotationGroup n)}
    [IsFiniteMeasure μ] {f : Amb n × TensorRotationGroup n → ℝ} (hf : Continuous f) :
    Integrable f ((round n).prod μ) := by
  let _ : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let S := sphere (0 : Amb n) (Real.sqrt (n : ℝ))
  have hS : MeasurableSet S := isClosed_sphere.measurableSet
  have ha : ∀ᵐ x ∂round n, x ∈ S :=
    (round_support n).mono fun x hx => mem_sphere_zero_iff_norm.mpr hx
  have hp : ∀ᵐ p ∂(round n).prod μ, p ∈ S ×ˢ Set.univ :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hS.prod MeasurableSet.univ)).2
      (ha.mono fun x hx => Eventually.of_forall fun g => show (x,g) ∈ S ×ˢ Set.univ from ⟨hx,trivial⟩)
  have hc : IsCompact (S ×ˢ (Set.univ : Set (TensorRotationGroup n))) :=
    (isCompact_sphere _ _).prod isCompact_univ
  have hInt := hf.continuousOn.integrableOn_compact (μ := (round n).prod μ) hc
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hp] at hInt

/-- Exact disintegration of the transported tensor trace, with the signed
charge on the starting-law endpoint. The spherical integral is unchanged
by the orthogonal change of variables. -/
theorem round_transported_detector_pairing (hn : 0 < n) (t : NNReal) {a : ℝ} (ha : 0 < a)
    {Y : Amb n → Amb n} (hY : Continuous Y) {ψ : Amb n → ℝ} (hψ : Continuous ψ)
    {ρ g : Amb n → ℝ} (hρ : Continuous ρ) (hg : Continuous g)
    {A : Amb n → End n} (hA : Continuous A) :
    let S := tensorRotationHeat hn t (normalChargeTensor ρ A g)
    (∫ x, ψ x*LinearMap.trace ℝ (Amb n)
      ((fderiv ℝ (radialDetector a) (Y x)).comp (S x)).toLinearMap ∂round n) =
      ∫ y, (ρ y*g y) * (∫ j, transportedDetector a Y ψ A j y ∂tensorHeatLaw n hn t) ∂round n := by
  let ν := tensorHeatLaw n hn t
  let _ : IsProbabilityMeasure ν := tensorHeatLaw_probability hn t
  let _ : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  let D := fderiv ℝ (radialDetector a) ∘ Y
  let B := complement A
  let PiG := normalChargeTensor ρ A g
  let S := tensorRotationHeat hn t PiG
  let Ξ := fun x (j : TensorRotationGroup n) => ψ x * Hodge.traceCLM n ((D x).comp (rotateTensor j PiG x))
  let Ω := fun y (j : TensorRotationGroup n) => (ρ y*g y) * transportedDetector a Y ψ A j y
  have hD : Continuous D := ((radialDetector_contDiff ha).continuous_fderiv (by simp)).comp hY
  have hB := continuous_complement hA
  have hPiG : Continuous PiG := (hρ.mul hg).smul hB
  have hΞ : Continuous (Function.uncurry Ξ) :=
    (hψ.comp continuous_fst).mul (((Hodge.traceCLM n).continuous).comp
      ((hD.comp continuous_fst).clm_comp ((continuous_rotateTensor_joint hPiG).comp continuous_swap)))
  have hIntΞ : Integrable (Function.uncurry Ξ) ((round n).prod ν) := supported_rotation_integrable hΞ
  have hΩEq (j : TensorRotationGroup n) (x : Amb n) : Ω ((j : End n) x) j = Ξ x j := by
    let J := Unitary.linearIsometryEquiv j
    have hx : J.symm ((j : End n) x) = x := J.symm_apply_apply x
    unfold Ω transportedDetector Ξ
    change (ρ ((j : End n) x)*g ((j : End n) x)) *
      (ψ (J.symm ((j : End n) x)) *
        LinearMap.trace ℝ (Amb n) ((D (J.symm ((j : End n) x))).comp
          (rotateTensor j B (J.symm ((j : End n) x)))).toLinearMap) = _
    rw [hx, Hodge.traceCLM_apply]
    have hR : rotateTensor j PiG x = (ρ ((j : End n) x)*g ((j : End n) x)) • rotateTensor j B x := by
      let C := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
      let L := (C (star j : End n)).comp (C.flip (j : End n))
      change L ((ρ ((j : End n) x)*g ((j : End n) x)) • B ((j : End n) x)) =
        (ρ ((j : End n) x)*g ((j : End n) x)) • L (B ((j : End n) x))
      exact map_smul _ _ _
    rw [hR,ContinuousLinearMap.comp_smul,ContinuousLinearMap.toLinearMap_smul,map_smul,smul_eq_mul]
    ring
  have hInv : Continuous (fun p : Amb n × TensorRotationGroup n =>
      (Unitary.linearIsometryEquiv p.2).symm p.1) := by
    have hC : Continuous (fun j : TensorRotationGroup n => (star j : End n)) :=
      (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp continuous_subtypeVal
    exact (hC.comp continuous_snd).clm_apply continuous_fst
  have hΩe : Function.uncurry Ω =
      (Function.uncurry Ξ) ∘ fun p => ((Unitary.linearIsometryEquiv p.2).symm p.1,p.2) := by
    funext p
    let J := Unitary.linearIsometryEquiv p.2
    have hy : (p.2 : End n) (J.symm p.1) = p.1 := J.apply_symm_apply p.1
    exact (congrArg (fun y => Ω y p.2) hy).symm.trans (hΩEq p.2 _)
  have hΩ : Continuous (Function.uncurry Ω) := hΩe.symm ▸ hΞ.comp (hInv.prodMk continuous_snd)
  have hIntΩ : Integrable (Function.uncurry Ω) ((round n).prod ν) := supported_rotation_integrable hΩ
  have hPoint (x : Amb n) :
      ψ x * LinearMap.trace ℝ (Amb n) ((D x).comp (S x)).toLinearMap =
        ∫ j, Ξ x j ∂ν := by
    let C := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
    let L := (Hodge.traceCLM n).comp (C (D x))
    rw [← Hodge.traceCLM_apply]
    change ψ x * L (∫ j, rotateTensor j PiG x ∂ν) = _
    rw [← L.integral_comp_comm (rotateTensor_integrable hn t hPiG x),← integral_const_mul]
    rfl
  change (∫ x, ψ x * LinearMap.trace ℝ (Amb n) ((D x).comp (S x)).toLinearMap ∂round n) = _
  simp_rw [hPoint]
  rw [integral_integral_swap hIntΞ]
  have hSwap (j : TensorRotationGroup n) : (∫ x, Ξ x j ∂round n) = ∫ y, Ω y j ∂round n := by
    let G := measurePreserving_unitary_round j
    have hj : Continuous (fun y => Ω y j) :=
      hΩ.comp (continuous_id.prodMk (continuous_const (y := j)))
    have he := integral_map (μ := round n) G.measurable.aemeasurable hj.aestronglyMeasurable
    rw [G.map_eq] at he
    simpa only [← hΩEq] using he.symm
  simp_rw [hSwap]
  rw [← integral_integral_swap hIntΩ]
  simp_rw [Ω, integral_const_mul]
  rfl

end YauGap.Recovery
