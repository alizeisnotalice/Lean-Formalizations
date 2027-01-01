module

public import Gap.Recovery.CommonDensityTrace
public import Gap.Geometry.CorrectedSquare

/-! # The actual localized scalar charge estimate (M.16) -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Recovery YauGap.Moving YauGap.Heat
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

def centralDensityLaw (τ : Measure (Amb n)) (W : Amb n → ℝ) (B : Set (Amb n)) : Measure (Amb n) :=
  (τ.restrict B).withDensity (fun x => ENNReal.ofReal (W x))

def scalarFirstEnergy (r : ℝ) (Y : Amb n → ℝ) : ℝ :=
  ∫ x, r⁻¹ * Y x^2 + ‖gradS Y x‖^2 ∂round n

/-- Squared negative norm of the scalar volume charge, using the genuine
smooth round tests in the first-energy unit ball. -/
def scalarChargeDualSq (r : ℝ) (F : Amb n → ℝ) : ℝ :=
  sSup {z : ℝ | ∃ Y : Amb n → ℝ, ContDiff ℝ ∞ Y ∧ scalarFirstEnergy r Y ≤ 1 ∧
    z = (∫ x, F x*Y x ∂round n)^2}

theorem centralDensityLaw_integral {τ : Measure (Amb n)} {B : Set (Amb n)} {W : Amb n → ℝ}
    (hW : Measurable W) (hW₀ : ∀ᵐ x ∂τ.restrict B, 0 ≤ W x) (f : Amb n → ℝ) :
    (∫ x,f x ∂centralDensityLaw τ W B) = ∫ x in B, W x*f x ∂τ := by
  unfold centralDensityLaw
  rw [integral_withDensity_eq_integral_toReal_smul hW.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hW₀] with x hx
  rw [ENNReal.toReal_ofReal hx,smul_eq_mul]

theorem local_ratio_budget {τ : Measure (Amb n)} {B : Set (Amb n)} {W g : Amb n → ℝ}
    (hW : Measurable W) (hg : Measurable g) (hW₀ : ∀ᵐ x ∂τ.restrict B, 0 ≤ W x)
    (hBudget : Integrable (fun x => g x^2/W x) τ) :
    MemLp (fun x => g x/W x) 2 (centralDensityLaw τ W B) := by
  let ν := τ.restrict B
  let σ := centralDensityLaw τ W B
  have hmeas : AEStronglyMeasurable (fun x => g x/W x) σ := (hg.div hW).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hmeas).mpr
  change Integrable (fun x => (g x/W x)^2) (ν.withDensity fun x => ENNReal.ofReal (W x))
  rw [integrable_withDensity_iff_integrable_smul₀' hW.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine hBudget.restrict.congr ?_
  filter_upwards [hW₀] with x hx
  rw [ENNReal.toReal_ofReal hx,smul_eq_mul]
  by_cases hz : W x = 0
  · simp [hz]
  · field_simp

set_option maxHeartbeats 500000 in
theorem localized_scalar_charge_cauchy
    {ρ W g Y : Amb n → ℝ} {A : Amb n → End n} (hρ : SmoothPair ρ A)
    {B : Set (Amb n)} (hB : MeasurableSet B) (hW : Measurable W) (hg : Measurable g)
    (hW₀ : ∀ᵐ x ∂(weighted ρ).restrict B, 0 ≤ W x)
    (hgB : ∀ᵐ x ∂weighted ρ, x ∉ B → g x = 0)
    (hg0 : ∀ᵐ x ∂(weighted ρ).restrict B, W x = 0 → g x = 0)
    (hBudget : Integrable (fun x => g x^2/W x) (weighted ρ))
    (hY : ContDiff ℝ ∞ Y)
    (hMass : Integrable (fun x => W x) ((weighted ρ).restrict B)) :
    (∫ x, ρ x*g x*Y x ∂round n)^2 ≤
      (∫ x, g x^2/W x ∂weighted ρ)*(∫ x,Y x^2 ∂centralDensityLaw (weighted ρ) W B) := by
  let τ := weighted ρ
  let σ := centralDensityLaw τ W B
  have hσ : IsFiniteMeasure σ := isFiniteMeasure_withDensity_ofReal hMass.2
  let : IsFiniteMeasure σ := hσ
  have hSupp : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n := (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_of_ae (hρ.2.2.1.2.1))
  have hYLp : MemLp Y 2 σ := memLp_roundSupport hSupp hY.continuous
  have hRLp : MemLp (fun x => g x/W x) 2 σ := local_ratio_budget hW hg hW₀ hBudget
  have hPair : (∫ x, (g x/W x)*Y x ∂σ) = ∫ x, ρ x*g x*Y x ∂round n := by
    rw [centralDensityLaw_integral hW hW₀]
    have hOn : (∫ x in B, W x*(g x/W x*Y x) ∂τ) = ∫ x in B, g x*Y x ∂τ := by
      apply integral_congr_ae
      filter_upwards [hg0] with x hx
      by_cases hz : W x = 0
      · rw [hz,hx hz]; simp
      · field_simp
    rw [hOn,← integral_indicator hB]
    have he : B.indicator (fun x => g x*Y x) =ᵐ[τ] fun x => g x*Y x := by
      filter_upwards [hgB] with x hx
      by_cases hxB : x ∈ B
      · rw [indicator_of_mem hxB]
      · rw [indicator_of_notMem hxB,hx hxB,zero_mul]
    rw [integral_congr_ae he,weighted_integral_eq_mul hρ]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have hCost : (∫ x, (g x/W x)^2 ∂σ) = ∫ x, g x^2/W x ∂τ := by
    rw [centralDensityLaw_integral hW hW₀]
    have hOn : (∫ x in B, W x*(g x/W x)^2 ∂τ) = ∫ x in B, g x^2/W x ∂τ := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      by_cases hz : W x = 0
      · simp [hz]
      · field_simp
    rw [hOn,← integral_indicator hB]
    apply integral_congr_ae
    filter_upwards [hgB] with x hx
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem hxB]
    · rw [indicator_of_notMem hxB,hx hxB,zero_pow (by norm_num : (2 : ℕ) ≠ 0),zero_div]
  have hCS := (abs_integral_le_integral_abs (μ := σ) (f := fun x => (g x/W x)*Y x)).trans
    (by simpa only [abs_mul] using integral_abs_mul_le_sqrt_mul_sqrt hRLp hYLp)
  have hNon : 0 ≤ ∫ x, (g x/W x)^2 ∂σ := integral_nonneg fun _ => sq_nonneg _
  have hYNon : 0 ≤ ∫ x, Y x^2 ∂σ := integral_nonneg fun _ => sq_nonneg _
  have hSq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hCS
  rw [sq_abs,mul_pow,Real.sq_sqrt hNon,Real.sq_sqrt hYNon,hPair] at hSq
  rw [hCost] at hSq
  exact hSq

set_option maxHeartbeats 500000 in
theorem localized_scalar_charge_dual
    {ρ W g Y : Amb n → ℝ} {A : Amb n → End n} (hρ : SmoothPair ρ A)
    {B : Set (Amb n)} (hB : MeasurableSet B) (hW : Measurable W) (hg : Measurable g)
    (hW₀ : ∀ᵐ x ∂(weighted ρ).restrict B, 0 ≤ W x)
    (hgB : ∀ᵐ x ∂weighted ρ, x ∉ B → g x = 0)
    (hg0 : ∀ᵐ x ∂(weighted ρ).restrict B, W x = 0 → g x = 0)
    (hBudget : Integrable (fun x => g x^2/W x) (weighted ρ))
    (hY : ContDiff ℝ ∞ Y) {r C : ℝ}
    (hTrace : (∫ x, Y x^2 ∂centralDensityLaw (weighted ρ) W B) ≤ C*scalarFirstEnergy r Y)
    (hMass : Integrable (fun x => W x) ((weighted ρ).restrict B)) :
    (∫ x, ρ x*g x*Y x ∂round n)^2 ≤
      C*(∫ x, g x^2/W x ∂weighted ρ)*scalarFirstEnergy r Y := by
  have h := localized_scalar_charge_cauchy hρ hB hW hg hW₀ hgB hg0 hBudget hY hMass
  have hI : 0 ≤ ∫ x, g x^2/W x ∂weighted ρ := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_iff' hB |>.mp hW₀,hgB] with x hx hg
    by_cases hb : x ∈ B
    · exact div_nonneg (sq_nonneg _) (hx hb)
    · rw [hg hb,zero_pow (by norm_num : (2 : ℕ) ≠ 0),zero_div]
      exact le_rfl
  exact (h.trans (mul_le_mul_of_nonneg_left hTrace hI)).trans_eq (by ring)

theorem common_restricted_scalar_trace (hn : 0 < n) {μ : Measure (Amb n)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n)
    {Y : Amb n → ℝ} (hY : ContDiff ℝ ∞ Y)
    {D s t h : ℝ} (hD : 0 ≤ D) (hs : 0 < s) (ht : 0 < t) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hDensity : ∀ l > 0, l ≤ t → ∀ y, ‖y‖ = Real.sqrt n →
      (∫ x, kernel n l x y ∂μ) ≤ D*(s/t)*(t/l)^(51/100 : ℝ)) :
    let C := 2 + 4/(1-(2 : ℝ)^(-(49/200 : ℝ)))^2
    (∫ x, Y x^2 ∂μ) ≤ C*D*s*h^(49/100 : ℝ)*scalarFirstEnergy (h*t) Y := by
  let L : Amb n → Amb n →L[ℝ] ℝ := fun x => innerSL ℝ (gradS Y x)
  have hL : Continuous L := (innerSL ℝ).continuous.comp (contDiff_gradS hY).continuous
  have hMetric (x : Amb n) (_ : ‖x‖ = Real.sqrt n) (v : Amb n) :
      ⟪Y x,fderiv ℝ Y x (proj x v)⟫_ℝ = ⟪Y x,L x v⟫_ℝ := by
    have he : fderiv ℝ Y x (proj x v) = ⟪gradS Y x,v⟫_ℝ := by
      rw [gradS,proj_inner_swap,inner_gradient_left]
    exact congrArg (fun q : ℝ => ⟪Y x,q⟫_ℝ) he
  have hT := common_restricted_trace hn hμ hY L hL hMetric hD hs ht hh hh₁ hDensity
  simp only [Real.norm_eq_abs,sq_abs] at hT
  have he (x : Amb n) : ‖L x‖ = ‖gradS Y x‖ := innerSL_apply_norm ℝ _
  simp_rw [he] at hT
  exact hT

/-- (M.16) on the round density pair, with the literal localized trace
measure and no regularity requirement on the measurable charge. -/
theorem scalar_charge_dual_m16 (hn : 0 < n)
    {ρ W g : Amb n → ℝ} {A : Amb n → End n} (hρ : SmoothPair ρ A)
    {B : Set (Amb n)} (hB : MeasurableSet B) (hW : Measurable W) (hg : Measurable g)
    (hW₀ : ∀ᵐ x ∂(weighted ρ).restrict B, 0 ≤ W x)
    (hgB : ∀ᵐ x ∂weighted ρ, x ∉ B → g x = 0)
    (hg0 : ∀ᵐ x ∂(weighted ρ).restrict B, W x = 0 → g x = 0)
    (hBudget : Integrable (fun x => g x^2/W x) (weighted ρ))
    (hMass : Integrable W ((weighted ρ).restrict B))
    {D s t h : ℝ} (hD : 0 ≤ D) (hs : 0 < s) (ht : 0 < t) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hDensity : ∀ l > 0, l ≤ t → ∀ y, ‖y‖ = Real.sqrt n →
      (∫ x, kernel n l x y ∂centralDensityLaw (weighted ρ) W B) ≤ D*(s/t)*(t/l)^(51/100 : ℝ)) :
    let C := 2 + 4/(1-(2 : ℝ)^(-(49/200 : ℝ)))^2
    scalarChargeDualSq (h*t) (fun x => ρ x*g x) ≤
      C*D*s*h^(49/100 : ℝ)*(∫ x, g x^2/W x ∂weighted ρ) := by
  let σ := centralDensityLaw (weighted ρ) W B
  let C := 2 + 4/(1-(2 : ℝ)^(-(49/200 : ℝ)))^2
  let M := C*D*s*h^(49/100 : ℝ)
  let I := ∫ x, g x^2/W x ∂weighted ρ
  have hM : 0 ≤ M := by unfold M C; positivity
  have hI : 0 ≤ I := integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_iff' hB |>.mp hW₀,hgB] with x hx hg
    by_cases hxB : x ∈ B
    · exact div_nonneg (sq_nonneg _) (hx hxB)
    · rw [hg hxB,zero_pow (by norm_num : (2 : ℕ) ≠ 0),zero_div]
      exact le_rfl)
  let : IsFiniteMeasure σ := isFiniteMeasure_withDensity_ofReal hMass.2
  have hSupp : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n := (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_of_ae hρ.2.2.1.2.1)
  change scalarChargeDualSq (h*t) (fun x => ρ x*g x) ≤ M*I
  unfold scalarChargeDualSq
  apply csSup_le
  · refine ⟨0,fun _ => 0,contDiff_const,?_,?_⟩
    · have hG : gradS (fun _ : Amb n => (0 : ℝ)) = 0 := by
        funext x
        simp [gradS,gradient]
      simp [scalarFirstEnergy,hG]
    · simp
  · rintro z ⟨Y,hY,hEn,rfl⟩
    have hT : (∫ x, Y x^2 ∂σ) ≤ M*scalarFirstEnergy (h*t) Y :=
      common_restricted_scalar_trace hn hSupp hY hD hs ht hh hh₁ hDensity
    exact (localized_scalar_charge_dual hρ hB hW hg hW₀ hgB hg0 hBudget hY hT hMass).trans
      ((mul_le_mul_of_nonneg_left hEn (mul_nonneg hM hI)).trans_eq (mul_one _))

end YauGap.Geometry
