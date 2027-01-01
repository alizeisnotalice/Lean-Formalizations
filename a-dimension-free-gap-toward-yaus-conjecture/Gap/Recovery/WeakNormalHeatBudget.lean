module

public import Gap.Recovery.BorelNormalHeat
public import Gap.Recovery.WeakSourceHeat

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Selection Moving InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace

variable {n : ℕ}

/-- Operator and Hilbert--Schmidt bounds for each physical rotation of
the normal charge, valid pointwise for a Borel charge. -/
theorem weak_normal_charge_orbit_norm_le (hn : 0 < n) {ρ g : Amb n → ℝ}
    {A : Amb n → End n} (h : SmoothPair ρ A) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (j : TensorRotationGroup n) :
    let y := (j : End n) x
    let P := rotateTensor j (normalChargeTensor ρ A g) x
    ‖P‖ ≤ ‖Geometry.tensorCoordinates P‖ ∧ ‖Geometry.tensorCoordinates P‖ ≤ ρ y*|g y| := by
  intro y P
  have hy : ‖y‖ = Real.sqrt n := (Unitary.norm_map j x).trans hx
  have hρ := (h.2.2.2 y hy).1.le
  refine ⟨le_of_sq_le_sq (round_opNorm_sq_le_hsSq P) (norm_nonneg _),?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg hρ (abs_nonneg _))
  change hsSq (rotateTensor j (normalChargeTensor ρ A g) x) ≤ _
  rw [hsSq_rotateTensor]
  change hsSq ((ρ y*g y) • complement A y) ≤ _
  rw [hsSq,map_smul,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hρ,mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (complement_hsSq_le_one hn hy (h.2.2.2 y hy).2.1)

theorem weak_normal_charge_heat_norm_le (hn : 0 < n) {ρ g : Amb n → ℝ}
    {A : Amb n → End n} (h : SmoothPair ρ A) (hg : Measurable g)
    {B : ℝ} (hB : ∀ x,‖x‖ = Real.sqrt n → ρ x*|g x| ≤ B)
    {t : ℝ} (ht : 0 < t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ‖Geometry.tensorCoordinates (tensorRotationHeat hn t.toNNReal (normalChargeTensor ρ A g) x)‖ ≤
      heatApply (kernel n) t (fun y => ρ y*|g y|) x := by
  let F := fun y => ρ y*|g y|
  have hF : Measurable F := h.1.continuous.measurable.mul (continuous_abs.measurable.comp hg)
  rw [← scalarRotationHeat_eq_heatApply_borel hn ht hF hx]
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  let P := normalChargeTensor ρ A g
  let ν := tensorHeatLaw n hn t.toNNReal
  let _ : IsProbabilityMeasure ν := tensorHeatLaw_probability hn _
  have hP : Measurable P :=
    (h.1.continuous.measurable.mul hg).smul (continuous_complement h.2.1.continuous).measurable
  have hR : Measurable (fun j => rotateTensor j P x) :=
    (measurable_rotateTensor_joint hP).comp (measurable_id.prodMk measurable_const)
  have hI : Integrable (fun j => rotateTensor j P x) ν := Integrable.of_bound hR.aestronglyMeasurable B
    (ae_of_all _ fun j =>
      let htj := weak_normal_charge_orbit_norm_le hn h hx (g := g) j
      htj.1.trans (htj.2.trans (hB _ ((Unitary.norm_map j x).trans hx))))
  change ‖J (∫ j,rotateTensor j P x ∂ν)‖ ≤ ∫ j,F ((j : End n) x) ∂ν
  rw [← J.integral_comp_comm hI]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hX : Measurable (fun j : TensorRotationGroup n => (j : End n) x) :=
    (continuous_subtypeVal.clm_apply continuous_const).measurable
  have hFI : Integrable (fun j : TensorRotationGroup n => F ((j : End n) x)) ν :=
    Integrable.of_bound (hF.comp hX).aestronglyMeasurable B (ae_of_all _ fun j => by
      have hy := (Unitary.norm_map j x).trans hx
      rw [Real.norm_of_nonneg (mul_nonneg (h.2.2.2 _ hy).1.le (abs_nonneg _))]
      exact hB _ hy)
  exact integral_mono ((J.integrable_comp hI).norm) hFI fun j =>
    (weak_normal_charge_orbit_norm_le hn h hx (g := g) j).2

theorem weak_normal_charge_heat_budget (hn : 0 < n) {ρ g V : Amb n → ℝ}
    {A : Amb n → End n} (h : SmoothPair ρ A) (hg : Measurable g)
    (hg₂ : MemLp (fun y => ρ y*g y) 2 (round n))
    {B : ℝ} (hB : ∀ x,‖x‖ = Real.sqrt n → ρ x*|g x| ≤ B)
    (hV : Measurable V) (hVInt : Integrable V (weighted ρ))
    (hPos : ∀ᵐ x ∂weighted ρ,0 ≤ V x)
    (hgZero : ∀ᵐ x ∂weighted ρ,V x = 0 → g x = 0)
    (hRatio : Integrable (fun x => g x^2/V x) (weighted ρ))
    {t D : ℝ} (ht : 0 < t) (hD : 0 ≤ D)
    (hHeat : ∀ y,‖y‖ = Real.sqrt n →
      (∫ x,kernel n t x y ∂((weighted ρ).withDensity (fun x => ENNReal.ofReal (V x)))) ≤ D) :
    (∫ x,hsSq (tensorRotationHeat hn t.toNNReal (normalChargeTensor ρ A g) x) ∂round n) ≤
      D*(∫ x,g x^2/V x ∂weighted ρ) := by
  let F := fun x => ρ x*|g x|
  have hF₂ : MemLp F 2 (round n) :=
    hg₂.norm.ae_eq ((round_support n).mono fun x hx => by
      change ‖ρ x*g x‖ = ρ x*|g x|
      rw [norm_mul,Real.norm_of_nonneg (h.2.2.2 x hx).1.le,Real.norm_eq_abs])
  have hRatio' : Integrable (fun x => |g x|^2/V x) (weighted ρ) := by
    simpa only [sq_abs] using hRatio
  have hgZero' : ∀ᵐ y ∂weighted ρ, V y = 0 → |g y| = 0 :=
    hgZero.mono fun _ h₀ hx => by rw [h₀ hx,abs_zero]
  have hMeas' : Measurable (fun y => |g y|) := continuous_abs.measurable.comp hg
  have hF := round_weighted_source_heatL2_weak hn h hMeas' hF₂ hV hVInt hPos
    hgZero' hRatio' ht hD hHeat
  simp only [sq_abs] at hF
  have hB' (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |ρ x*g x| ≤ B := by
    rw [abs_mul,abs_of_nonneg (h.2.2.2 x hx).1.le]
    exact hB x hx
  have hT := tensorRotationHeat_normalCharge_borel hn ht h hg hB'
  let T := tensorRotationHeat hn t.toNNReal (normalChargeTensor ρ A g)
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  have hT₂ : MemLp T 2 (round n) :=
    MemLp.of_bound hT.1.aestronglyMeasurable B ((round_support n).mono hT.2.1)
  have hI : Integrable (fun x => hsSq (T x)) (round n) :=
    (J.comp_memLp' hT₂).integrable_norm_pow (p := 2) (by norm_num)
  have hP₂ := memLp_roundSupport (round_support n)
    (round_heatApply_smooth_integrable hn ht (hF₂.integrable (by norm_num))).continuous
  refine (integral_mono_ae hI hP₂.integrable_sq ?_).trans hF
  exact (round_support n).mono fun x hx => pow_le_pow_left₀ (norm_nonneg _)
    (weak_normal_charge_heat_norm_le hn h hg hB ht hx) 2

end YauGap.Recovery
