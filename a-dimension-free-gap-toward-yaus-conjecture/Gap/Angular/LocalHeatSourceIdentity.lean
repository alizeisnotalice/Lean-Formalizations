module

public import Gap.Angular.LocalHessianPrimitive
public import Gap.Angular.LocalChargeHeatSources

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public section

namespace YauGap.Geometry

open YauGap.Recovery YauGap.Transfer

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem roundTensorPair_smul_left (n : ℕ) (s : ℝ) (V W : Amb n → End n) :
    roundTensorPair n (s • V) W = s*roundTensorPair n V W := by
  unfold roundTensorPair
  simp only [Pi.smul_apply,map_smul,real_inner_smul_left,integral_const_mul]

theorem roundTensorPair_sub_left (hn : 0 < n) {U V W : Amb n → End n}
    (hU : Continuous U) (hV : Continuous V) (hW : Continuous W) :
    roundTensorPair n (U-V) W = roundTensorPair n U W-roundTensorPair n V W := by
  unfold roundTensorPair
  simp only [Pi.sub_apply,map_sub,inner_sub_left]
  exact integral_sub ((isotropic_round_stress hn).integrable (continuous_tensorPair hU hW))
    ((isotropic_round_stress hn).integrable (continuous_tensorPair hV hW))

theorem round_local_source_pair (hn : 0 < n) (h : SmoothPair ρ A)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) {V : Amb n → End n} (hV : ContDiff ℝ ∞ V)
    (hTan : TangentRoundTensor V)
    (hSym : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,V x v⟫_ℝ = ⟪v,V x u⟫_ℝ) :
    let P := normalChargeTensor ρ A g
    let r := chargeGradientSource ρ A g
    roundTensorPair n (hessS (ρ*g)) V - roundTensorPair n P (tensorCasimirField V) =
      (∫ x, halfCurlPair P V x ∂round n) - roundVectorPair n r (divTensor V) +
        ∫ x, curvatureTensorPair P V x ∂round n := by
  let P := normalChargeTensor ρ A g
  let R := chargeGradientSource ρ A g
  let f := ρ*g
  have hP : ContDiff ℝ ∞ P := normalChargeTensor_smooth h hg
  have hP' : TangentRoundTensor P := fun _ hx ↦ normalChargeTensor_tangent hn h g hx
  have hSymP (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (u v : Amb n) : ⟪u,P x v⟫_ℝ = ⟪v,P x u⟫_ℝ :=
    normalChargeTensor_symmetric h g hx u v
  have hCas := round_tensor_casimir_bilinear hn hP hV hP' hTan hSymP hSym
  have hH := round_hess_tensor_green hn (h.1.mul hg) hV hTan hSym
  let μ := round n
  have hI : Integrable (fun x ↦ ⟪gradS f x,divTensor V x⟫_ℝ) μ :=
    round_integrable_of_continuous ((contDiff_gradS (h.1.mul hg)).continuous.inner
      (contDiff_divTensor hV).continuous)
  have hJ : Integrable (fun x ↦ ⟪R x,divTensor V x⟫_ℝ) μ :=
    round_integrable_of_continuous ((chargeCurrent_smooth h hg).continuous.inner
      (contDiff_divTensor hV).continuous)
  have hDiv : (∫ x, ⟪divTensor P x,divTensor V x⟫_ℝ ∂μ) =
      (∫ x, ⟪gradS f x,divTensor V x⟫_ℝ ∂μ) - roundVectorPair n R (divTensor V) := by
    unfold roundVectorPair
    rw [← integral_sub hI hJ]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    rw [normalChargeTensor_div hn h hg hx,inner_sub_left]
  change roundTensorPair n (hessS (ρ*g)) V - roundTensorPair n P (tensorCasimirField V) =
    (∫ x,halfCurlPair P V x ∂μ) - roundVectorPair n R (divTensor V) +
      ∫ x,curvatureTensorPair P V x ∂μ
  have hH' : roundTensorPair n (hessS (ρ*g)) V = -(∫ x, ⟪gradS f x,divTensor V x⟫_ℝ ∂μ) := hH
  rw [hH']
  rw [hDiv] at hCas
  linarith only [hCas]

/-- The source formula (M:17) tested against a smooth symmetric tangent
tensor, with the actual rotation semigroup on the test. -/
theorem round_localHeatCorrectedTensor_sources (hn : 0 < n) (h : SmoothPair ρ A)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) {V : Amb n → End n} (hV : ContDiff ℝ ∞ V)
    (hTan : TangentRoundTensor V)
    (hSym : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,V x v⟫_ℝ = ⟪v,V x u⟫_ℝ)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    let P := normalChargeTensor ρ A g
    let R := chargeGradientSource ρ A g
    let Q r := tensorRotationHeat hn (Real.toNNReal r) V
    roundTensorPair n (localHeatCorrectedTensor hn h hg hs ht) V =
      ∫ r in 0..t, ((∫ x, halfCurlPair P (Q r) x ∂round n) -
        roundVectorPair n R (divTensor (Q r)) + ∫ x, curvatureTensorPair P (Q r) x ∂round n) := by
  let P := normalChargeTensor ρ A g
  let R := chargeGradientSource ρ A g
  let Q : ℝ → Amb n → End n := fun r ↦ tensorRotationHeat hn (Real.toNNReal r) V
  let U := primitiveAt hn (h.1.mul hg) hs ht
  let C : ℝ × Amb n → End n := fun p ↦ tensorCasimirField (Q p.1) p.2
  let Cs : Amb n × ℝ → End n := C ∘ Prod.swap
  let Qs : Amb n × ℝ → End n := (fun p : ℝ × Amb n ↦ Q p.1 p.2) ∘ Prod.swap
  let d₀ (p : Amb n × ℝ) := ⟪tensorCoordinates (hessS (ρ*g) p.1),tensorCoordinates (Qs p)⟫_ℝ
  let d₁ (p : Amb n × ℝ) := ⟪tensorCoordinates (P p.1),tensorCoordinates (Cs p)⟫_ℝ
  have hP : ContDiff ℝ ∞ P := normalChargeTensor_smooth h hg
  have hU : ContDiff ℝ ∞ U := smooth_primitiveAt hn (h.1.mul hg) hs ht
  have hH : ContDiff ℝ ∞ (hessS U) := contDiff_covD (contDiff_gradS hU)
  have hD : ∀ r, ContDiff ℝ ∞ (Q r) := fun _ ↦ tensorRotationHeat_contDiff hn _ hV
  have hC : Continuous C := tensorCasimirField_joint_continuous hn hV
  have hCs : Continuous Cs := hC.comp
    (continuous_swap : Continuous (Prod.swap : Amb n × ℝ → ℝ × Amb n))
  have hQ : Continuous (fun p : ℝ × Amb n ↦ Q p.1 p.2) :=
    tensorRotationHeat_joint_continuous hn hV.continuous
  have hQs : Continuous Qs := hQ.comp
    (continuous_swap : Continuous (Prod.swap : Amb n × ℝ → ℝ × Amb n))
  have hJ : Continuous (tensorCoordinates : End n →ₗ[ℝ] TensorCoordinates n) :=
    LinearMap.continuous_of_finiteDimensional _
  have h₀ : Continuous d₀ := (hJ.comp ((contDiff_covD (contDiff_gradS (h.1.mul hg))).continuous.comp
    continuous_fst)).inner (hJ.comp hQs)
  have h₁ : Continuous d₁ := (hJ.comp (hP.continuous.comp continuous_fst)).inner (hJ.comp hCs)
  have hInt₀ : IntervalIntegrable (fun r ↦ roundTensorPair n (hessS (ρ*g)) (Q r)) volume 0 t :=
    jointIntervalIntegrable_round_time ht.le h₀
  have hInt₁ : IntervalIntegrable (fun r ↦ roundTensorPair n P (tensorCasimirField (Q r))) volume 0 t :=
    jointIntervalIntegrable_round_time ht.le h₁
  have hTime := round_tensor_heat_linearFTC hn hV hP.continuous hTan hSym ht.le
  have hHess := round_heat_primitive_hessian_pairing hn (h.1.mul hg) hV hTan hSym hs ht
  have hQAdj := roundTensorPair_heat_selfAdjoint hn t.toNNReal hP.continuous hV.continuous
    (fun x hx u v ↦ (real_inner_comm _ _).trans (hSym x hx v u))
  change roundTensorPair n (s • hessS U + P - tensorRotationHeat hn t.toNNReal P) V =
    ∫ r in 0..t, ((∫ x, halfCurlPair P (Q r) x ∂round n) -
      roundVectorPair n R (divTensor (Q r)) + ∫ x, curvatureTensorPair P (Q r) x ∂round n)
  rw [roundTensorPair_sub_left hn (U := s • hessS U + P) ((hH.const_smul s).continuous.add hP.continuous)
    (tensorRotationHeat_continuous hn t.toNNReal hP.continuous) hV.continuous,
    roundTensorPair_add_left hn (U := s • hessS U) (hH.const_smul s).continuous hP.continuous hV.continuous,
    roundTensorPair_smul_left,← hQAdj]
  change s*roundTensorPair n (hessS U) V =
    ∫ r in 0..t, roundTensorPair n (hessS (ρ*g)) (Q r) at hHess
  change roundTensorPair n P (Q t)-roundTensorPair n P V =
    ∫ r in 0..t,roundTensorPair n P (tensorCasimirField (Q r)) at hTime
  have hCombine : roundTensorPair n P V-roundTensorPair n P (Q t) =
      -(∫ r in 0..t,roundTensorPair n P (tensorCasimirField (Q r))) := by linarith only [hTime]
  rw [show s*roundTensorPair n (hessS U) V + roundTensorPair n P V-roundTensorPair n P (Q t) =
      s*roundTensorPair n (hessS U) V+(roundTensorPair n P V-roundTensorPair n P (Q t)) by ring,
    hCombine,hHess,← sub_eq_add_neg,← intervalIntegral.integral_sub hInt₀ hInt₁]
  apply intervalIntegral.integral_congr
  intro r _
  have hT : TangentRoundTensor (Q r) :=
    tensorRotationHeat_tangent hn _ hV.continuous hTan hSym
  have hSymT (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (a b : Amb n) :
      ⟪a,Q r x b⟫_ℝ = ⟪b,Q r x a⟫_ℝ :=
    tensorRotationHeat_symmetric hn _ hV.continuous hx hSym a b
  exact round_local_source_pair hn h hg (hD r) hT hSymT

end YauGap.Geometry
