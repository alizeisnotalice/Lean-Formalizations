module

public import Gap.Selection.SmoothEndpointSelection
public import Gap.Geometry.HeatTraceActual
public import Gap.Geometry.HalfBound

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Limit

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem weighted_one_eq_round (n : ℕ) : weighted (fun _ : Amb n => (1 : ℝ)) = round n := by
  simp [weighted]

/-- An absolute volume Poincaré bound obtained by applying the already
verified half-bound to the isotropic round probability. -/
theorem round_poincare_absolute (hn : 2 ≤ n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    variance (round n) f ≤ 2 * ∫ x, ‖gradS f x‖^2 ∂round n := by
  have hn₀ : 0 < n := by omega
  let θ : ℝ := (n : ℝ) / ((n : ℝ) + 1)
  have hθ : 0 < θ := div_pos (by positivity) (by positivity)
  have hθ₁ : θ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hs : SmoothPair (fun _ : Amb n => (1 : ℝ)) (isotropicStress (n := n)) := by
    refine ⟨contDiff_const,Geometry.contDiff_proj.const_smul θ,?_,?_⟩
    · rw [weighted_one_eq_round]
      exact isotropic_round_stress hn₀
    · intro x hx
      refine ⟨zero_lt_one,isotropicStress_admissible hn₀ hx,?_⟩
      intro u hu hne
      change 0 < ⟪θ • proj x u,u⟫_ℝ
      have hu' : ⟪x,u⟫_ℝ = 0 := (real_inner_comm u x).trans hu
      simp only [proj_apply, hu', zero_smul, smul_zero, sub_zero, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      exact mul_pos hθ (sq_pos_of_pos (norm_pos_iff.mpr hne))
  have he : energy (round n) isotropicStress f =
      θ * (∫ x, ‖gradS f x‖^2 ∂round n) := by
    rw [energy,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    change ⟪θ • proj x (gradient f x),gradient f x⟫_ℝ = θ * ‖proj x (gradient f x)‖^2
    rw [real_inner_smul_left, inner_proj_both hn₀ hx,real_inner_self_eq_norm_sq]
  have hb := regularHalfBound n hn _ _ hs f hf
  rw [weighted_one_eq_round,he,add_zero] at hb
  have hE : 0 ≤ ∫ x, ‖gradS f x‖^2 ∂round n := integral_nonneg fun _ => sq_nonneg _
  nlinarith only [hb,mul_le_mul_of_nonneg_right hθ₁ hE]

theorem scaled_response_gradient_identity (hn : 0 < n) (hPair : SmoothPair ρ A)
    {a b : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {s : ℝ} (hs : 0 < s)
    (hChain : ∀ x, ‖x‖ = Real.sqrt n → Xop s ρ a x = b x) :
    (∫ x, ‖gradS (fun y => Real.sqrt s * a y) x‖^2 ∂round n) =
      ∫ x, a x*b x ∂weighted ρ := by
  have hG := round_green hn ha ha
  have hGrad : gradS (fun y => Real.sqrt s * a y) = Real.sqrt s • gradS a :=
    gradS_smul (Real.sqrt s) ha
  have hEq : (∫ x, ‖gradS (fun y => Real.sqrt s * a y) x‖^2 ∂round n) =
      s * ∫ x, ‖gradS a x‖^2 ∂round n := by
    rw [hGrad,← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change ‖Real.sqrt s • gradS a x‖^2 = s * ‖gradS a x‖^2
      rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg s),mul_pow,Real.sq_sqrt hs.le]
  have hG' : (∫ x, ‖gradS a x‖^2 ∂round n) = -(∫ x, a x * lapS a x ∂round n) := by
    simpa only [real_inner_self_eq_norm_sq] using hG
  rw [hEq,hG',weighted_integral_eq_mul hPair,mul_neg,← integral_const_mul, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  have hB := (div_eq_iff (hPair.2.2.2 x hx).1.ne').mp (hChain x hx)
  change -(s * lapS a x) = b x * ρ x at hB
  change -(s * (a x * lapS a x)) = ρ x * (a x*b x)
  calc
    _ = a x * (-(s * lapS a x)) := by ring
    _ = _ := by rw [hB]; ring

theorem massSq_sub_const_of_zero_mean {S : Type} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] {f : S → ℝ}
    (hF : Integrable f μ) (hSq : Integrable (fun x => (f x)^2) μ)
    (hm : (∫ x, f x ∂μ) = 0) (c : ℝ) :
    massSq μ (fun x => f x-c) = massSq μ f + c^2 := by
  unfold massSq
  have he : (fun x => (f x-c)^2) = fun x => (f x)^2 - 2*c*f x + c^2 := by funext x; ring
  have hAdd : (∫ x, (f x)^2 - 2*c*f x + c^2 ∂μ) =
      (∫ x, (f x)^2 - 2*c*f x ∂μ) + ∫ _ : S, c^2 ∂μ :=
    integral_add (hSq.sub (hF.const_mul (2*c))) (integrable_const (c^2))
  have hSub : (∫ x, (f x)^2 - 2*c*f x ∂μ) =
      (∫ x, (f x)^2 ∂μ) - ∫ x, 2*c*f x ∂μ :=
    integral_sub hSq (hF.const_mul (2*c))
  rw [he,hAdd,hSub,integral_const_mul,hm,mul_zero,sub_zero]
  simp

/-- The physical scale and the round mass and gradient energy of
`v = sqrt(s) a` have one bound across arbitrary near-endpoint dimensions. -/
theorem commonPotential_uniform_bounds (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : ℕ → Input) (r : CommonTestResponses I C₀) (i : ℕ),
      let v := fun x => Real.sqrt (r.s i) * r.a i x
      r.s i ≤ C ∧ massSq (round (I i).dim) v +
        (∫ x, ‖gradS v x‖^2 ∂round (I i).dim) ≤ C := by
  obtain ⟨D,hD,hTrace⟩ := round_scalar_trace_corollary
  refine ⟨C₀/2*(3+3*D^2),by positivity,?_⟩
  intro I r i
  let n := (I i).dim
  let τ := weighted (I i).ρ
  let v (x : Amb n) := Real.sqrt (r.s i) * r.a i x
  let G := ∫ x, ‖gradS v x‖^2 ∂round n
  let m := ∫ x, v x ∂round n
  let w (x : Amb n) := v x-m
  have hn : 2 ≤ n := (I i).dim_ge
  have hn₀ : 0 < n := by omega
  have hS := (I i).pair.2.2.1
  letI : IsProbabilityMeasure τ := hS.1
  have ha := (r.smooth i).2.1
  have hb := (r.smooth i).2.2.1
  have hv : ContDiff ℝ ∞ v := contDiff_const.mul ha
  have hw : ContDiff ℝ ∞ w := hv.sub contDiff_const
  have hG : 0 ≤ G := integral_nonneg fun x => sq_nonneg _
  have hG₁ : G ≤ C₀/2 := by
    rw [show G = ∫ x, r.a i x * r.b i x ∂τ from scaled_response_gradient_identity hn₀ (I i).pair
      ha hb (r.scale_pos i) (fun x hx => (r.chain i x hx).2.1)]
    have ha₂ := hS.integrable (ha.continuous.pow 2)
    have hb₂ := hS.integrable (hb.continuous.pow 2)
    have hAB : (∫ x, r.a i x * r.b i x ∂τ) ≤
        (massSq τ (r.a i) + massSq τ (r.b i))/2 := by
      have hAdd : (∫ x, (r.a i x)^2 + (r.b i x)^2 ∂τ) =
          massSq τ (r.a i) + massSq τ (r.b i) := integral_add ha₂ hb₂
      have hI := integral_mono (hS.integrable (ha.continuous.mul hb.continuous))
        ((ha₂.add hb₂).div_const 2)
        (fun x => show r.a i x * r.b i x ≤ ((r.a i x)^2 + (r.b i x)^2)/2 from
          by nlinarith only [sq_nonneg (r.a i x-r.b i x)])
      change (∫ x, r.a i x * r.b i x ∂τ) ≤
        ∫ x, ((r.a i x)^2 + (r.b i x)^2)/2 ∂τ at hI
      rw [integral_div,hAdd] at hI
      exact hI
    apply hAB.trans
    have hM := r.mass_bound i
    have hY := massSq_nonneg τ (r.y i)
    have hC := massSq_nonneg τ (r.c₂ i)
    change massSq τ (r.y i) + massSq τ (r.a i) + massSq τ (r.b i) + massSq τ (r.c₂ i) ≤ C₀ at hM
    linarith only [hM,hY,hC]
  have hVar : massSq (round n) w ≤ 2*G := round_poincare_absolute hn hv
  have hGrad : gradS w = gradS v := by
    funext x
    unfold gradS gradient
    rw [show w = fun y => v y-m from rfl,fderiv_sub_const]
  have hTrace0 := (hTrace n hn τ (I i).A hS w hw 1 zero_lt_one le_rfl).2.1
  have hWτ : massSq τ w ≤ 3*D^2*G := by
    have hV : stressHeatLp hS (Heat.actual_heat_kernel hn₀) hw 0 =ᵐ[τ] w := by
      have h := stressHeatLp_ae hS (Heat.actual_heat_kernel hn₀) hw (t := 0) le_rfl
      have hz : heatApply (Heat.kernel n) 0 w = w := funext fun x => by simp [heatApply]
      change stressHeatLp hS (Heat.actual_heat_kernel hn₀) hw 0 =ᵐ[τ] heatApply (Heat.kernel n) 0 w at h
      rwa [hz] at h
    have hMass : ‖stressHeatLp hS (Heat.actual_heat_kernel hn₀) hw 0‖^2 = massSq τ w := by
      simpa only [massSq, Real.norm_eq_abs,sq_abs] using lp_norm_sq_eq_of_ae _ w hV
    have hRight : 0 ≤ massSq (round n) w + G := add_nonneg (massSq_nonneg _ _) hG
    change ‖stressHeatLp hS (Heat.actual_heat_kernel hn₀) hw 0‖ ≤
      D * Real.sqrt (massSq (round n) w + ∫ x, ‖gradS w x‖^2 ∂round n) at hTrace0
    rw [hGrad] at hTrace0
    have hSq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hTrace0
    rw [hMass, mul_pow, Real.sq_sqrt hRight] at hSq
    have hVg : massSq (round n) w + G ≤ 3*G := by linarith only [hVar]
    exact hSq.trans ((mul_le_mul_of_nonneg_left hVg (sq_nonneg D)).trans_eq (by ring))
  have hSm : massSq τ v = r.s i := by
    unfold massSq
    change (∫ x, (Real.sqrt (r.s i)*r.a i x)^2 ∂τ) = _
    simp_rw [mul_pow]
    rw [integral_const_mul,Real.sq_sqrt (r.scale_pos i).le]
    change r.s i * massSq τ (r.a i) = _
    rw [r.unit_mass,mul_one]
  have hMean : (∫ x, v x ∂τ) = 0 := by
    change (∫ x, Real.sqrt (r.s i)*r.a i x ∂τ) = 0
    rw [integral_const_mul, (r.centered i).2.1, mul_zero]
  have hShift : massSq τ w = r.s i + m^2 := by
    rw [show w = fun x => v x-m from rfl,
      massSq_sub_const_of_zero_mean τ (hS.integrable hv.continuous)
        (hS.integrable (hv.continuous.pow 2)) hMean,hSm]
  have hV₀ := (isotropic_round_stress hn₀).variance_eq hv.continuous
  change massSq (round n) w = massSq (round n) v - m^2 at hV₀
  have hBound := mul_le_mul_of_nonneg_left hG₁ (show 0 ≤ 3+3*D^2 by positivity)
  rw [hShift] at hWτ
  change r.s i ≤ _ ∧ massSq (round n) v + G ≤ _
  constructor <;> nlinarith only [hWτ,hBound,hVar,hV₀,hG,sq_nonneg m,
    mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hG,(r.scale_pos i).le]

end YauGap.Selection
