module

public import Gap.Recovery.AnnulusAngleIntegrated
public import Gap.Recovery.AnnulusScoreTime

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint Transfer Metric InnerProductSpace TensorProduct
open scoped ENNReal ContDiff Interval InnerProductSpace TensorProduct

variable {n : ℕ}

theorem projected_annulusAngleDensity_eq_rotation (hn : 0 < n) {ρ V : Amb n → ℝ}
    {A : Amb n → End n} (h : SmoothPair ρ A) (hV : Continuous V)
    {η : Amb n ⊗[ℝ] Amb n} {t : ℝ} (ht : 0 < t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    annulusAngleDensity (weighted ρ) A V η t x =
      ∫ g : TensorRotationGroup n,
        (ρ*V) ((g : End n) x)*projectedLineGap n A η ((g : End n) x)
        ∂tensorHeatLaw n hn t.toNNReal := by
  let f : Amb n → ℝ := fun y => ρ y*V y*projectedLineGap n A η y
  have hf : Continuous f := (h.1.continuous.mul hV).mul (continuous_projectedLineGap h.2.1.continuous η)
  change _ = scalarRotationHeat hn t.toNNReal f x
  rw [scalarRotationHeat_eq_heatApply hn ht hf hx]
  unfold annulusAngleDensity
  rw [weighted_integral_eq_mul h,heatApply,ite_eq_right ht.ne']
  apply integral_congr_ae
  exact ae_of_all _ fun y => by dsimp [f]; ring

theorem projected_annulusAngleDensity_le_heat (hn : 0 < n) {ρ V : Amb n → ℝ}
    {A : Amb n → End n} (h : SmoothPair ρ A) (hV : Continuous V)
    (hV₀ : ∀ᵐ y ∂weighted ρ, 0 ≤ V y)
    {η : Amb n ⊗[ℝ] Amb n} (hη : ‖η‖ = 1) {t : ℝ} (ht : 0 < t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    0 ≤ annulusAngleDensity (weighted ρ) A V η t x ∧
      annulusAngleDensity (weighted ρ) A V η t x ≤ heatApply (Heat.kernel n) t (ρ*V) x := by
  let τ := weighted ρ
  let _ : IsProbabilityMeasure τ := h.2.2.1.1
  let K := Heat.kernel n t x
  have hK := (kernel_slice hn ht x).continuous
  let g := projectedLineGap n A η
  have hg := continuous_projectedLineGap h.2.1.continuous η
  have hDiag : ∀ᵐ y ∂τ, 0 ≤ (K y * V y) ∧ 0 ≤ g y ∧ g y ≤ 1 := by
    filter_upwards [h.2.2.1.2.1,hV₀] with y hy hVy
    have hG := projectedLineGap_and_normal_CS hn h hy hη 0
    exact ⟨mul_nonneg (kernel_positive hn ht hx hy).le hVy,hG.1,hG.2.1⟩
  have hEq : (∫ y,K y*V y ∂τ) = heatApply (Heat.kernel n) t (ρ*V) x :=
    stressHeatApply_eq_round_heatApply_weight hn h V ht x
  exact ⟨integral_nonneg_of_ae (hDiag.mono fun y hy => mul_nonneg hy.1 hy.2.1),
    (integral_mono_ae (h.2.2.1.integrable ((hK.mul hV).mul hg)) (h.2.2.1.integrable (hK.mul hV))
      (hDiag.mono fun y hy => mul_le_of_le_one_right hy.1 hy.2.2)).trans_eq hEq⟩

private theorem annulus_external_normal_average (hn : 0 < n) {A : Amb n → End n}
    {ι : Type*} [Fintype ι] (p : UnitRound n → ι → ℝ) (ν : UnitRound n → ι → Amb n)
    (hMass : ∀ x, ∑ i,p x i = 1)
    (hMom : ∀ x, (∑ i,p x i • rankOne ℝ (ν x i) (ν x i)) = complement A (radial n x))
    (x : UnitRound n) (g : TensorRotationGroup n) :
    (∑ i,p x i * projectedLineGap n A (bivector x.1 (ν x i)) ((g : End n) (radial n x))) =
      RoundNormal.rotationBivectorAngle n hn A (x,g) := by
  let L := roundRotationHeatLaw n hn
  let y := L.roundRotation g x
  have hx : (g : End n) (radial n x) = radial n y := by
    let M := Unitary.linearIsometryEquiv g
    change M (Real.sqrt n • x.1) = Real.sqrt n • M x.1
    exact map_smul M _ _
  have hy : (Real.sqrt (n:ℝ))⁻¹ • radial n y = y.1 := by
    rw [radial,smul_smul,inv_mul_cancel₀ (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne',one_smul]
  simp only [projectedLineGap,hx,hy,mul_sub,mul_one,Finset.sum_sub_distrib,hMass]
  have hLine : (∑ i,p x i • lineTensor (bivector x.1 (ν x i))) =
      bivectorTensor (Heat.basis n) x.1 (complement A (radial n x)) :=
    (bivectorTensor_of_normalLaw _ _ _ (p x) (ν x) (hMom x)).symm
  have hEq : (∑ i,p x i * ⟪lineTensor (bivector x.1 (ν x i)),
        bivectorTensor (Heat.basis n) y.1 (complement A (radial n y))⟫_ℝ) =
      ⟪bivectorTensor (Heat.basis n) x.1 (complement A (radial n x)),
        bivectorTensor (Heat.basis n) y.1 (complement A (radial n y))⟫_ℝ := by
    rw [← hLine]
    let Q := bivectorTensor (Heat.basis n) y.1 (complement A (radial n y))
    have hS := sum_inner (𝕜 := ℝ) Finset.univ
      (fun i => p x i • lineTensor (bivector x.1 (ν x i))) Q
    rw [hS]
    apply Finset.sum_congr rfl
    intro i _
    exact (real_inner_smul_left (lineTensor (bivector x.1 (ν x i))) Q (p x i)).symm
  rw [hEq]
  rfl

/-- The sampled conditional angular density in the normal-score estimate
averages to the same exterior angular row used in the annulus estimate. -/
theorem projected_annulusAngleDensity_average (hn : 0 < n) {ρ V : Amb n → ℝ}
    {A : Amb n → End n} (h : SmoothPair ρ A) (hV : Continuous V)
    {ι : Type*} [Fintype ι] (p : UnitRound n → ι → ℝ) (ν : UnitRound n → ι → Amb n)
    (hMass : ∀ x, ∑ i,p x i = 1)
    (hMom : ∀ x, (∑ i,p x i • rankOne ℝ (ν x i) (ν x i)) = complement A (radial n x))
    {t : ℝ} (ht : 0 < t) (x : UnitRound n) :
    (∑ i,p x i * annulusAngleDensity (weighted ρ) A V (bivector x.1 (ν x i)) t (radial n x)) =
      annulusRotationRow hn (ρ*V) (RoundNormal.rotationBivectorAngle n hn A) t x := by
  let μ := tensorHeatLaw n hn t.toNNReal
  let _ : IsProbabilityMeasure μ := tensorHeatLaw_probability hn t.toNNReal
  let _ : IsFiniteMeasureOnCompacts μ :=
    ⟨fun s _ => (measure_mono (μ := μ) (subset_univ s)).trans_lt (by rw [measure_univ]; exact ENNReal.one_lt_top)⟩
  let f := fun g : TensorRotationGroup n => (ρ*V) ((g : End n) (radial n x))
  let T := fun i (g : TensorRotationGroup n) =>
    projectedLineGap n A (bivector x.1 (ν x i)) ((g : End n) (radial n x))
  have hg : Continuous (fun g : TensorRotationGroup n => (g : End n) (radial n x)) :=
    continuous_subtypeVal.clm_apply continuous_const
  have hf : Continuous f := (h.1.continuous.mul hV).comp hg
  have hT (i : ι) : Continuous (T i) := (continuous_projectedLineGap h.2.1.continuous _).comp hg
  have hI (i : ι) : Integrable (fun g => p x i * (f g * T i g)) μ :=
    ((hf.mul (hT i)).const_mul _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [projected_annulusAngleDensity_eq_rotation hn h hV ht (norm_radial x),← integral_const_mul]
  change (∑ i, ∫ g, p x i * (f g * T i g) ∂μ) = _
  rw [← integral_finsetSum _ (fun i _ => hI i)]
  apply integral_congr_ae
  apply ae_of_all
  intro g
  change (∑ i,p x i*(f g*T i g)) = f g*RoundNormal.rotationBivectorAngle n hn A (x,g)
  calc
    _ = f g*(∑ i,p x i*T i g) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    _ = _ := congrArg (f g * ·) (annulus_external_normal_average hn p ν hMass hMom x g)

end YauGap.Recovery
