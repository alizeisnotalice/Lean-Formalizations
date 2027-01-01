module

public import Gap.Recovery.PotentialGradientHeat

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Moving
open scoped ENNReal Topology ContDiff InnerProductSpace

variable {n : ℕ}

private theorem heatApply_congr_round {K : RoundKernel n} {l : ℝ} (hl : 0 < l)
    {f g : Amb n → ℝ} (he : f =ᵐ[round n] g) : heatApply K l f = heatApply K l g := by
  funext x
  simp only [heatApply, ite_eq_right hl.ne']
  exact integral_congr_ae (he.mono fun y hy => congrArg (fun a => K l x y*a) hy)

/-- Heat regularizes an arbitrary continuous datum at positive time. -/
theorem round_heat_contDiff_of_continuous (hn : 0 < n) {l : ℝ} (hl : 0 < l)
    {f : Amb n → ℝ} (hf : Continuous f) : ContDiff ℝ ∞ (heatApply (kernel n) l f) := by
  let F := (memLp_roundSupport (round_support n) hf).toLp f
  have he : heatApply (kernel n) l F = heatApply (kernel n) l f :=
    heatApply_congr_round hl (MemLp.coeFn_toLp _)
  rw [← he]
  exact roundHeatL2_smooth (actual_heat_kernel hn) hl F

private theorem round_heat_pair_symm_of_continuous (hn : 0 < n) {l : ℝ} (hl : 0 < l)
    {f g : Amb n → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x, heatApply (kernel n) l f x * g x ∂round n) =
      ∫ x, f x * heatApply (kernel n) l g x ∂round n := by
  let F := (memLp_roundSupport (round_support n) hf).toLp f
  let G := (memLp_roundSupport (round_support n) hg).toLp g
  have hF : F =ᵐ[round n] f := MemLp.coeFn_toLp _
  have hG : G =ᵐ[round n] g := MemLp.coeFn_toLp _
  let hK := actual_heat_kernel hn
  have hPF : roundHeatL2 hK hl F =ᵐ[round n] heatApply (kernel n) l f := by
    rw [← heatApply_congr_round hl hF]
    exact roundHeatL2_ae hK hl F
  have hPG : roundHeatL2 hK hl G =ᵐ[round n] heatApply (kernel n) l g := by
    rw [← heatApply_congr_round hl hG]
    exact roundHeatL2_ae hK hl G
  rw [← roundL2_inner_of_ae hPF hG, ← roundL2_inner_of_ae hF hPG]
  exact roundHeatL2_symmetric hK hl F G

/-- The first density-to-volume step of (M.33), using the scalar heat of
the supported positive reference measure. The reference density can
vanish and can include the actual measurable band restriction. -/
theorem round_weighted_source_heatL2_of_continuous (hn : 0 < n) {ρ g V : Amb n → ℝ}
    {A : Amb n → End n} (h : SmoothPair ρ A) (hg : Continuous g)
    (hV : Measurable V) (hVInt : Integrable V (weighted ρ))
    (hPos : ∀ᵐ x ∂weighted ρ, 0 ≤ V x)
    (hgZero : ∀ᵐ x ∂weighted ρ, V x = 0 → g x = 0)
    (hRatio : Integrable (fun x => g x^2/V x) (weighted ρ))
    {l D : ℝ} (hl : 0 < l) (hD₀ : 0 ≤ D)
    (hD : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
      (∫ x, kernel n l x y ∂((weighted ρ).withDensity (fun x => ENNReal.ofReal (V x)))) ≤ D) :
    (∫ x, (heatApply (kernel n) l (fun y => ρ y*g y) x)^2 ∂round n) ≤
      D*(∫ x, g x^2/V x ∂weighted ρ) := by
  let τ := weighted ρ
  let σ := τ.withDensity (fun x => ENNReal.ofReal (V x))
  let _ : IsProbabilityMeasure τ := h.2.2.1.1
  let _ : IsFiniteMeasure σ := isFiniteMeasure_withDensity_ofReal hVInt.2
  let P := heatApply (kernel n) l
  let F := fun x => ρ x*g x
  let u := P F
  let v := P u
  let E := ∫ x, u x^2 ∂round n
  let M := ∫ x, g x^2/V x ∂τ
  let a := fun x => g x/Real.sqrt (V x)
  let b := fun x => Real.sqrt (V x)*v x
  have hF : Continuous F := h.1.continuous.mul hg
  have hu : ContDiff ℝ ∞ u := round_heat_contDiff_of_continuous hn hl hF
  have hv : ContDiff ℝ ∞ v := (heat_solves hn hu).2.1 l hl
  have hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt (n : ℝ) :=
    (withDensity_absolutelyContinuous _ _).ae_le h.2.2.1.2.1
  have hAeq : (fun x => a x^2) =ᵐ[τ] (fun x => g x^2/V x) := hPos.mono fun x hx => by
    simp only [a,div_pow,Real.sq_sqrt hx]
  have ha : MemLp a 2 τ :=
    (memLp_two_iff_integrable_sq (hg.measurable.div hV.sqrt).aestronglyMeasurable).2
      (hRatio.congr hAeq.symm)
  have hBeq : (fun x => b x^2) =ᵐ[τ] (fun x => V x*v x^2) := hPos.mono fun x hx => by
    simp only [b,mul_pow,Real.sq_sqrt hx]
  have hbInt : Integrable (fun x => V x*v x^2) τ := by
    have hS : ∀ᵐ x ∂τ, x ∈ Metric.sphere (0 : Amb n) (Real.sqrt (n : ℝ)) :=
      h.2.2.1.2.1.mono fun _ hx => mem_sphere_zero_iff_norm.mpr hx
    have hi := integrable_smul_of_continuousOn_compact_support
      (isCompact_sphere _ _) hS (hv.continuous.pow 2).continuousOn hVInt
    exact hi.congr (Eventually.of_forall fun x => by simp [smul_eq_mul])
  have hb : MemLp b 2 τ :=
    (memLp_two_iff_integrable_sq (hV.sqrt.mul hv.continuous.measurable).aestronglyMeasurable).2
      (hbInt.congr hBeq.symm)
  have hCSe := integral_abs_mul_le_sqrt_mul_sqrt ha hb
  have hEeq : E = ∫ x, g x*v x ∂τ := by
    change (∫ x, u x^2 ∂round n) = _
    simp_rw [pow_two]
    change (∫ x, P F x*u x ∂round n) = _
    rw [round_heat_pair_symm_of_continuous hn hl hF hu.continuous, weighted_integral_eq_mul h]
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => mul_assoc _ _ _
  have hPair : (fun x => g x*v x) =ᵐ[τ] (fun x => a x*b x) := by
    filter_upwards [hPos,hgZero] with x hVx hGx
    by_cases hx : V x = 0
    · simp [a,b,hGx hx,hx]
    · change g x*v x = (g x/Real.sqrt (V x))*(Real.sqrt (V x)*v x)
      field_simp [(Real.sqrt_pos.mpr (lt_of_le_of_ne hVx (Ne.symm hx))).ne']
  have hLHS : E ≤ Real.sqrt M*Real.sqrt (∫ x, V x*v x^2 ∂τ) := by
    rw [hEeq,integral_congr_ae hPair]
    have hAbs := abs_integral_le_integral_abs (μ := τ) (f := fun x => a x*b x)
    simp only [abs_mul] at hAbs
    rw [integral_congr_ae hAeq,integral_congr_ae hBeq] at hCSe
    exact (le_abs_self _).trans (hAbs.trans hCSe)
  have hB' : (∫ x, V x*v x^2 ∂τ) ≤ D*E := by
    have hEq : (∫ x, v x^2 ∂σ) = ∫ x, V x*v x^2 ∂τ := by
      unfold σ
      rw [integral_withDensity_eq_integral_toReal_smul hV.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      exact hPos.mono fun x hx => by
        change (ENNReal.ofReal (V x)).toReal • v x^2 = V x*v x^2
        rw [ENNReal.toReal_ofReal hx,smul_eq_mul]
    rw [← hEq]
    have hJ := integral_mono_ae
      ((memLp_roundSupport hσ (hv.continuous.pow 2)).integrable (by norm_num))
      ((memLp_roundSupport hσ ((heat_solves hn (hu.pow 2)).2.1 l hl).continuous).integrable (by norm_num))
      (hσ.mono fun x hx => round_heat_jensen_square hn hl hu.continuous hx)
    exact hJ.trans (integral_heat_on_supported_le hn hσ (hu.continuous.pow 2)
      (fun x _ => sq_nonneg (u x)) hl hD)
  have hE : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have hM : 0 ≤ M := integral_nonneg_of_ae (hPos.mono fun x hx => div_nonneg (sq_nonneg _) hx)
  have hB : 0 ≤ ∫ x, V x*v x^2 ∂τ :=
    integral_nonneg_of_ae (hPos.mono fun x hx => mul_nonneg hx (sq_nonneg _))
  have hSq := pow_le_pow_left₀ hE hLHS 2
  rw [mul_pow,Real.sq_sqrt hM,Real.sq_sqrt hB] at hSq
  have hSq' := hSq.trans (mul_le_mul_of_nonneg_left hB' hM)
  change E ≤ D*M
  by_cases hE₀ : E = 0
  · rw [hE₀]
    positivity
  · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hE (Ne.symm hE₀))
    linarith only [hSq']

theorem round_weighted_source_heatL2 (hn : 0 < n) {ρ g V : Amb n → ℝ}
    {A : Amb n → End n} (h : SmoothPair ρ A) (hg : ContDiff ℝ ∞ g)
    (hV : Measurable V) (hVInt : Integrable V (weighted ρ))
    (hPos : ∀ᵐ x ∂weighted ρ, 0 ≤ V x)
    (hgZero : ∀ᵐ x ∂weighted ρ, V x = 0 → g x = 0)
    (hRatio : Integrable (fun x => g x^2/V x) (weighted ρ))
    {l D : ℝ} (hl : 0 < l) (hD₀ : 0 ≤ D)
    (hD : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
      (∫ x, kernel n l x y ∂((weighted ρ).withDensity (fun x => ENNReal.ofReal (V x)))) ≤ D) :
    (∫ x, (heatApply (kernel n) l (fun y => ρ y*g y) x)^2 ∂round n) ≤
      D*(∫ x, g x^2/V x ∂weighted ρ) :=
  round_weighted_source_heatL2_of_continuous hn h hg.continuous hV hVInt hPos hgZero hRatio hl hD₀ hD

/-- The complete pointwise-in-time bound for a local charge's contribution
to the heated gradient observation. The source law and observation law
can be different finite measures, and no inverse density comparison is
required at either endpoint. -/
theorem round_local_charge_heat_gradient (hn : 0 < n) {ρ g V : Amb n → ℝ}
    {A : Amb n → End n} (h : SmoothPair ρ A) (hg : ContDiff ℝ ∞ g)
    (hV : Measurable V) (hVInt : Integrable V (weighted ρ))
    (hPos : ∀ᵐ x ∂weighted ρ, 0 ≤ V x)
    (hgZero : ∀ᵐ x ∂weighted ρ, V x = 0 → g x = 0)
    (hRatio : Integrable (fun x => g x^2/V x) (weighted ρ))
    (μ : Measure (Amb n)) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ))
    {l r D₁ D₂ : ℝ} (hl : 0 < l) (hr : 0 < r) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hSource : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
      (∫ x, kernel n l x y ∂((weighted ρ).withDensity (fun x => ENNReal.ofReal (V x)))) ≤ D₁)
    (hTarget : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → (∫ y, kernel n (r+l) y x ∂μ) ≤ D₂) :
    (∫ y, heatApply (kernel n) r
      (fun x => ‖gradS (heatApply (kernel n) (3*l) (fun x => ρ x*g x)) x‖^2) y ∂μ) ≤
      (D₁*D₂/(2*l))*(∫ x, g x^2/V x ∂weighted ρ) := by
  have hF := h.1.mul hg
  have h₁ := round_weighted_source_heatL2 hn h hg hV hVInt hPos hgZero hRatio hl hD₁ hSource
  have h₂ := round_weighted_potential_heat_three_parts hn μ hμ hl hr hD₂ hF hTarget
  exact h₂.trans ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq (by ring))

end YauGap.Recovery
