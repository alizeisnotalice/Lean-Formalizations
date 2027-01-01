module

public import Gap.Endpoint.LocalAmplitudeHeat
public import Gap.Endpoint.ActivationCutoffs

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Transport
open scoped ContDiff ENNReal Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- The last amplitude cutoff has the full localized derivative
budget wherever the preceding bounded weak cutoff is one. -/
theorem common_local_amplitude_profile_heat
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
    ∃ D ≥ 0, ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
      {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (Q : CommonPhysicalSources hn p h s ι)
      {c C T t K cutoffBudget level : ℝ}
      (B : Transport.Range Q c C T) (ht : t ∈ Ioc 0 T)
      (hK : 0 ≤ K) (hCutoff : 0 ≤ cutoffBudget) (hLevel : 0 < level)
      {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
      (hEquation : ∀ᵐ y ∂round n, s*lapS f y = -(ρ y*g y))
      {ζ : Amb n → ℝ} {dζ : Amb n → Amb n} {Lζ : Amb n → ℝ}
      (hζ : BoundedWeakRound ζ dζ Lζ 1) (hζ₀ : ∀ᵐ y ∂round n, 0 ≤ ζ y)
      (hSupport : ∀ᵐ y ∂round n, ζ y ≠ 0 → y ∈ centralBand c C s Q.scale t ∧ level ≤ Q.weight y)
      (hBound : ∀ᵐ y ∂round n, ζ y ≠ 0 → |f y|+|g y| ≤ K)
      (hCut : ∀ x, ‖x‖ = Real.sqrt n →
        positiveHeatPrimitive n t (fun y => 2*|Lζ y|+14*‖dζ y‖^2) x ≤ ENNReal.ofReal cutoffBudget),
      let G := 2*(K+3)
      ∀ {S : Set (Amb n)} (hS : MeasurableSet S)
        (hInner : ∀ᵐ y ∂round n, y ∈ S → ζ y = 1)
        {x : Amb n} (hx : ‖x‖ = Real.sqrt n),
        positiveHeatPrimitive n t (S.indicator (fun y => |lapS (φ ∘ f) y|+‖gradS (φ ∘ f) y‖^2)) x ≤
          ENNReal.ofReal (D*((K/level)*massConstant C+G^2+
            (4*G*K/level)*massConstant C+G^2*cutoffBudget)) := by
  have hφ₁ : ContDiff ℝ 1 (deriv φ) := (show ContDiff ℝ 2 φ from hφ.of_le (by simp)).deriv'
  obtain ⟨D₁,hD₁,hD₁'⟩ := exists_abs_bound_of_compact_support hφ₁.continuous hφC.deriv
  obtain ⟨D₂,hD₂,hD₂'⟩ := exists_abs_bound_of_compact_support hφ₁.continuous_deriv_one hφC.deriv.deriv
  let D := D₁+D₁^2+D₂
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  intro n ρ A hn p h s ι Q c C T t K cutoffBudget level B ht hK hCutoff hLevel f g hf hEquation ζ dζ Lζ hζ hζ₀ hSupport hBound hCut
  have hHeatGrad := common_local_amplitude_heat_budget Q B ht hK hCutoff hLevel
    hf hEquation hζ hζ₀ hSupport hBound hCut
  let G := 2*(K+3)
  have hG : 0 ≤ G := by unfold G; positivity
  dsimp only
  intro S hS hInner x hx
  let μ := round n
  let U := fun y => (ζ y)^2*‖gradS f y‖^2
  let V := S.indicator (fun y => |lapS f y|)
  let P := S.indicator (fun y => |lapS (φ ∘ f) y|+‖gradS (φ ∘ f) y‖^2)
  have hζSq : ∀ᵐ y ∂μ, ‖(ζ y)^2‖ ≤ 1 := hζ.abs_bound.mono fun y hy => by
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hy
  have hdf := memLp_roundSupport (round_support n) (contDiff_gradS hf).continuous
  have hLf := memLp_roundSupport (round_support n) (Geometry.contDiff_lapS hf).continuous
  have hUi : Integrable U μ := (hdf.integrable_norm_pow (p := 2) (by norm_num)).bdd_mul
    (hζ.jet.1.aestronglyMeasurable.pow 2) hζSq
  have hVi : Integrable V μ := (hLf.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)).abs.indicator hS
  have hF := hφ.comp hf
  have hdF := memLp_roundSupport (round_support n) (contDiff_gradS hF).continuous
  have hLF := memLp_roundSupport (round_support n) (Geometry.contDiff_lapS hF).continuous
  have hPi : Integrable P μ := ((hLF.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)).abs.add
    (hdF.integrable_norm_pow (p := 2) (by norm_num))).indicator hS
  have hU₀ : ∀ᵐ y ∂μ, 0 ≤ U y := Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hV₀ : ∀ᵐ y ∂μ, 0 ≤ V y := Eventually.of_forall fun y => indicator_nonneg (fun _ _ => abs_nonneg _) y
  have hVDom : V ≤ᵐ[μ] ((K/level)/s) •
      commonBandVolumeDensity Q (centralBand c C s Q.scale t) := by
    filter_upwards [hSupport,hBound,hInner,hEquation,round_support n] with y hy hBy hζy hEq hyS
    have hρ := (h.2.2.2 y hyS).1.le
    by_cases hyV : y ∈ S
    · have hne : ζ y ≠ 0 := by rw [hζy hyV]; exact one_ne_zero
      obtain ⟨hyB,hyLevel⟩ := hy hne
      have hGy : |g y| ≤ K := (le_add_of_nonneg_left (abs_nonneg (f y))).trans (hBy hne)
      have hLap : |lapS f y| = ρ y*|g y|/s := by
        have hE := congrArg abs hEq
        rw [abs_mul,abs_of_pos B.hs,abs_neg,abs_mul,abs_of_nonneg hρ] at hE
        exact (eq_div_iff B.hs.ne').mpr (by linarith only [hE])
      have hW : K ≤ K/level*Q.weight y := by
        calc
          K = (K/level)*level := by field_simp [hLevel.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left hyLevel (div_nonneg hK hLevel.le)
      change S.indicator (fun y => |lapS f y|) y ≤ _
      rw [indicator_of_mem hyV,hLap,Pi.smul_apply,smul_eq_mul,commonBandVolumeDensity,indicator_of_mem hyB]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hGy.trans hW) hρ) B.hs.le).trans_eq (by ring)
    · change S.indicator (fun y => |lapS f y|) y ≤ _
      rw [indicator_of_notMem hyV,Pi.smul_apply,smul_eq_mul]
      exact mul_nonneg (div_nonneg (div_nonneg hK hLevel.le) B.hs.le)
        (by
          by_cases hyB : y ∈ centralBand c C s Q.scale t
          · rw [commonBandVolumeDensity,indicator_of_mem hyB]
            exact mul_nonneg hρ ((Q.weight_bounded B.hs.le).1 y)
          · rw [commonBandVolumeDensity,indicator_of_notMem hyB])
  have hVHeat := Q.band_volume_primitive_bound B ht (div_nonneg hK hLevel.le) hVi hVDom hx
  have hDom : P ≤ᵐ[μ] D • (V+U) := by
    filter_upwards [hInner,round_support n] with y hy hyS
    change S.indicator (fun y => |lapS (φ ∘ f) y|+‖gradS (φ ∘ f) y‖^2) y ≤ D*(V y+U y)
    by_cases hyA : y ∈ S
    · have hDg : ‖gradS (φ ∘ f) y‖^2 ≤ D₁^2*‖gradS f y‖^2 := by
        rw [round_gradient_chain (hf.differentiable (by simp)) (hφ.differentiable (by simp)),norm_smul,
          Real.norm_eq_abs,mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hD₁' _) 2) (sq_nonneg _)
      have hDl : |lapS (φ ∘ f) y| ≤ D₁*|lapS f y|+D₂*‖gradS f y‖^2 := by
        rw [round_lap_chain hn hf hφ hyS]
        apply (abs_add_le _ _).trans
        simp only [abs_mul,abs_of_nonneg (sq_nonneg ‖gradS f y‖)]
        exact add_le_add (mul_le_mul_of_nonneg_right (hD₁' _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hD₂' _) (sq_nonneg _))
      rw [indicator_of_mem hyA,show U y = ‖gradS f y‖^2 by simp [U,hy hyA],
        show V y = |lapS f y| from indicator_of_mem hyA _]
      unfold D
      nlinarith only [hDg,hDl,mul_nonneg hD₁ (sq_nonneg ‖gradS f y‖),
        mul_nonneg (sq_nonneg D₁) (abs_nonneg (lapS f y)),mul_nonneg hD₂ (abs_nonneg (lapS f y))]
    · rw [indicator_of_notMem hyA,show V y = 0 from indicator_of_notMem hyA _,zero_add]
      exact mul_nonneg hD (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  apply (positiveHeatPrimitive_mono_source hn hx hPi ((hVi.add hUi).const_mul D) hDom).trans
  change positiveHeatPrimitive n t (D • (V+U)) x ≤ _
  rw [positiveHeatPrimitive_smul n hD,positiveHeatPrimitive_add hn hx hVi hUi hV₀ hU₀,ENNReal.ofReal_mul hD]
  have hCpos := B.hc.trans_le B.hcc
  have h₁ : 0 ≤ (K/level)*massConstant C := by unfold massConstant; positivity
  have h₂ : 0 ≤ G^2+(4*G*K/level)*massConstant C+G^2*cutoffBudget := by unfold massConstant; positivity
  rw [show (K/level)*massConstant C+G^2+(4*G*K/level)*massConstant C+G^2*cutoffBudget =
    (K/level)*massConstant C+(G^2+(4*G*K/level)*massConstant C+G^2*cutoffBudget) by ring,
    ENNReal.ofReal_add h₁ h₂]
  exact mul_le_mul' le_rfl (add_le_add hVHeat (hHeatGrad x hx))

end YauGap.Endpoint
