module

public import Gap.Recovery.RoundHeatHOneSmoothing
public import Gap.Recovery.WeightedSourceHeat
public import Gap.Endpoint.RoundHeatSmoothingBudget
public import Gap.Geometry.HeatTraceComposition

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Moving Endpoint InnerProductSpace
open scoped ENNReal Topology ContDiff InnerProductSpace

variable {n : ℕ}

theorem roundHeatAt_ae_heatApply (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f : Amb n → ℝ} (hf : MemLp f 2 (round n)) :
    roundHeatL2At hn t (hf.toLp f) =ᵐ[round n] heatApply (kernel n) t f := by
  unfold roundHeatL2At roundHeatOperator
  rw [dite_eq_left ht]
  exact (roundHeatL2_ae (actual_heat_kernel hn) ht (hf.toLp f)).trans
    (ae_of_all _ (congrFun (heatApply_congr_ae_of_ne_zero (kernel n) ht.ne' hf.coeFn_toLp)))

theorem round_heatApply_semigroup_L2 (hn : 0 < n) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {f : Amb n → ℝ} (hf : MemLp f 2 (round n))
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    heatApply (kernel n) (t+s) f x = heatApply (kernel n) t (heatApply (kernel n) s f) x := by
  let F := hf.toLp f
  let g := heatApply (kernel n) s f
  have hg : ContDiff ℝ ∞ g := round_heatApply_smooth_integrable hn hs (hf.integrable (by norm_num))
  let hg₂ : MemLp g 2 (round n) := memLp_roundSupport (round_support n) hg.continuous
  have hG : roundHeatL2At hn s F = hg₂.toLp g :=
    Lp.ext ((roundHeatAt_ae_heatApply hn hs hf).trans hg₂.coeFn_toLp.symm)
  have he := (roundHeatAt_ae_heatApply hn (add_pos ht hs) hf).symm
  change _ =ᵐ[round n] roundHeatL2At hn (t+s) F at he
  rw [roundHeatL2At_comp_apply hn ht.le hs.le,hG] at he
  exact round_eq_on_sphere_of_ae hn
    (round_heatApply_smooth_integrable hn (add_pos ht hs) (hf.integrable (by norm_num))).continuous
    (round_heatApply_smooth_integrable hn ht (hg₂.integrable (by norm_num))).continuous
    (he.trans (roundHeatAt_ae_heatApply hn ht hg₂)) hx

theorem round_heatApply_pair_symm_L2 (hn : 0 < n) {l : ℝ} (hl : 0 < l)
    {f g : Amb n → ℝ} (hf : MemLp f 2 (round n)) (hg : MemLp g 2 (round n)) :
    (∫ x,heatApply (kernel n) l f x*g x ∂round n) = ∫ x,f x*heatApply (kernel n) l g x ∂round n := by
  let F := hf.toLp f
  let G := hg.toLp g
  let K := actual_heat_kernel hn
  have ha : roundHeatL2 K hl F =ᵐ[round n] heatApply (kernel n) l f := by
    rw [← heatApply_congr_ae_of_ne_zero (kernel n) hl.ne' hf.coeFn_toLp]
    exact roundHeatL2_ae K hl F
  have hb : roundHeatL2 K hl G =ᵐ[round n] heatApply (kernel n) l g := by
    rw [← heatApply_congr_ae_of_ne_zero (kernel n) hl.ne' hg.coeFn_toLp]
    exact roundHeatL2_ae K hl G
  rw [← roundL2_inner_of_ae ha hg.coeFn_toLp,← roundL2_inner_of_ae hf.coeFn_toLp hb]
  exact roundHeatL2_symmetric K hl F G

/-- The first density-to-volume step of (M.33), using the scalar heat of
the supported positive reference measure. The reference density can
vanish and can include the actual measurable band restriction. -/
theorem round_weighted_source_heatL2_weak (hn : 0 < n) {ρ g V : Amb n → ℝ}
    {A : Amb n → End n} (h : SmoothPair ρ A) (hg : Measurable g)
    (hg₂ : MemLp (fun y => ρ y*g y) 2 (round n))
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
  have hu : ContDiff ℝ ∞ u := round_heatApply_smooth_integrable hn hl (hg₂.integrable (by norm_num))
  have hv : ContDiff ℝ ∞ v := (heat_solves hn hu).2.1 l hl
  have hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt (n : ℝ) :=
    (withDensity_absolutelyContinuous _ _).ae_le h.2.2.1.2.1
  have hAeq : (fun x => a x^2) =ᵐ[τ] (fun x => g x^2/V x) := hPos.mono fun x hx => by
    simp only [a,div_pow,Real.sq_sqrt hx]
  have ha : MemLp a 2 τ :=
    (memLp_two_iff_integrable_sq (hg.div hV.sqrt).aestronglyMeasurable).2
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
    rw [round_heatApply_pair_symm_L2 hn hl hg₂ (memLp_roundSupport (round_support n) hu.continuous), weighted_integral_eq_mul h]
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

theorem round_weighted_potential_heat_three_parts_weak (hn : 0 < n)
    (μ : Measure (Amb n)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ))
    {l r D : ℝ} (hl : 0 < l) (hr : 0 < r) (hD₀ : 0 ≤ D)
    {f : Amb n → ℝ} (hf : MemLp f 2 (round n))
    (hD : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → (∫ y, kernel n (r+l) y x ∂μ) ≤ D) :
    (∫ y, heatApply (kernel n) r
      (fun x => ‖gradS (heatApply (kernel n) (3*l) f) x‖^2) y ∂μ) ≤
      (D/(2*l))*(∫ x, (heatApply (kernel n) l f x)^2 ∂round n) := by
  let P := heatApply (kernel n)
  let F := P l f
  let U := P l F
  let W := P l U
  let G := fun x => ‖gradS U x‖^2
  let B := fun x => ‖gradS (P (3*l) f) x‖^2
  have hK := actual_heat_kernel hn
  have hLap := joint_laplacian hn
  have hF : ContDiff ℝ ∞ F := round_heatApply_smooth_integrable hn hl (hf.integrable (by norm_num))
  have hU : ContDiff ℝ ∞ U := (heat_solves hn hF).2.1 l hl
  have hW : ContDiff ℝ ∞ W := (heat_solves hn hU).2.1 l hl
  have hG : ContDiff ℝ ∞ G := by
    have he := ContDiff.inner ℝ (contDiff_gradS hU) (contDiff_gradS hU)
    simpa only [real_inner_self_eq_norm_sq] using he
  have hLong := round_heatApply_smooth_integrable hn (t := 3*l) (by positivity) (hf.integrable (by norm_num))
  have hB : ContDiff ℝ ∞ B := by
    have he := ContDiff.inner ℝ (contDiff_gradS hLong) (contDiff_gradS hLong)
    simpa only [real_inner_self_eq_norm_sq] using he
  have hW₂ (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) : P (3*l) f x = W x := by
    have h₁ := round_heatApply_semigroup_L2 hn hl (add_pos hl hl) hf hx
    have h₂ := round_heatKernel_semigroup_smooth hn hK hLap hF hl hl hx
    change P ((l+l)+l) f x = P (l+l) F x at h₁
    change P (l+l) F x = W x at h₂
    rw [show 3*l = (l+l)+l by ring]
    exact h₁.trans h₂
  have hGrad (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) : B x ≤ P l G x := by
    have hE := gradS_eqOn_round hn hLong hW hW₂ hx
    change ‖gradS (P (3*l) f) x‖^2 ≤ _
    rw [hE]
    exact round_heat_grad_square hn hl hU hx
  have hPt (y : Amb n) (hy : ‖y‖ = Real.sqrt (n : ℝ)) : P r B y ≤ P (r+l) G y := by
    change P r B y ≤ heatApply (kernel n) (r+l) G y
    rw [round_heatKernel_semigroup_smooth hn hK hLap hG hl hr hy]
    exact round_heat_apply_mono hn hr.le hB.continuous
      ((heat_solves hn hG).2.1 l hl).continuous hGrad hy
  have hInt B' (hB' : ContDiff ℝ ∞ B') (s : ℝ) (hs : 0 < s) : Integrable (P s B') μ :=
    (memLp_roundSupport hμ ((heat_solves hn hB').2.1 s hs).continuous).integrable (by norm_num)
  have hUpper := integral_mono_ae (hInt B hB r hr) (hInt G hG (r+l) (add_pos hr hl)) (hμ.mono hPt)
  have hDensity := integral_heat_on_supported_le hn hμ hG.continuous
    (fun x _ => sq_nonneg ‖gradS U x‖) (add_pos hr hl) hD
  have hSmooth := round_heat_gradL2_smoothing hn hl hF
  exact hUpper.trans (hDensity.trans ((mul_le_mul_of_nonneg_left hSmooth hD₀).trans_eq (by
    rw [div_eq_mul_inv,mul_assoc])))

/-- The complete pointwise-in-time bound for a local charge's contribution
to the heated gradient observation. The source law and observation law
can be different finite measures, and no inverse density comparison is
required at either endpoint. -/
theorem round_local_charge_heat_gradient_weak (hn : 0 < n) {ρ g V : Amb n → ℝ}
    {A : Amb n → End n} (h : SmoothPair ρ A) (hg : Measurable g)
    (hg₂ : MemLp (fun y => ρ y*g y) 2 (round n))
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
  have h₁ := round_weighted_source_heatL2_weak hn h hg hg₂ hV hVInt hPos hgZero hRatio hl hD₁ hSource
  have h₂ := round_weighted_potential_heat_three_parts_weak hn μ hμ hl hr hD₂ hg₂ hTarget
  exact h₂.trans ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq (by ring))

end YauGap.Recovery
