module

public import Gap.Recovery.RecoveryClippedFieldJets

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint Moving
open scoped ENNReal ContDiff TensorProduct

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

local instance recoveryAnnulusBracketMeasurableSpace : MeasurableSpace (Amb n ⊗[ℝ] Amb n) := borel _
local instance recoveryAnnulusBracketBorelSpace : BorelSpace (Amb n ⊗[ℝ] Amb n) := ⟨rfl⟩
local instance recoveryAnnulusBracketWeightedSFinite (ρ : Amb n → ℝ) : SFinite (weighted ρ) := by unfold weighted; infer_instance

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

/-- The full bracket form of the annulus error (M:34) with the
measurable actual primitive. -/
theorem observationLaw_localAnnulus_normSq_le (hn : 0 < n)
    {A : Amb n → End n} (hPair : SmoothPair L.ρ A) {h D₁ D₂ B : ℝ}
    (hh : 0 < h) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hB : 0 ≤ B)
    (g V : ι → ℝ → Amb n → ℝ)
    (hG : ∀ i, Measurable (Function.uncurry (g i)))
    (hV : ∀ i, Measurable (Function.uncurry (V i)))
    (hg : ∀ i t, ContDiff ℝ ∞ (g i t))
    (hVData : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T,
      Integrable (V i t) (weighted L.ρ) ∧ (0 ≤ᵐ[weighted L.ρ] V i t) ∧
      (∀ᵐ y ∂weighted L.ρ, V i t y = 0 → g i t y = 0) ∧
      Integrable (fun y => g i t y^2/V i t y) (weighted L.ρ))
    (hBudget : recoveryBracket L.indices L.weight L.T (fun i t =>
      ENNReal.ofReal (∫ y,g i t y^2/V i t y ∂weighted L.ρ)) ≤ ENNReal.ofReal B)
    (hSource : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ∀ r ∈ Ioc h (2*h), ∀ w ∈ Icc t ((1+r)*t),
      ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
        (∫ x, kernel n (w/3) x y ∂((weighted L.ρ).withDensity fun x => ENNReal.ofReal (V i t x))) ≤ D₁*L.s/t)
    (hTarget : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ∀ r ∈ Ioc h (2*h), ∀ w ∈ Icc t ((1+r)*t),
      ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
        (∫ y, kernel n (r*t+w/3) y x ∂L.patch i t) ≤ D₂*L.s/t) :
    let Z := fun p => ‖L.localAnnulusField hn g p‖^2
    let ν := L.observationLaw h 1
    Integrable Z ν ∧ (∫ p,Z p ∂ν) ≤ (6*D₁*D₂*h^2)*B := by
  let C := 6*D₁*D₂*h^2
  let Q := fun i t => ∫ y,g i t y^2/V i t y ∂weighted L.ρ
  have hC₀ : 0 ≤ C := by unfold C; positivity
  have hQ (i : ι) : Measurable (fun t => ENNReal.ofReal (Q i t)) :=
    (((hG i).pow_const (2:ℕ)).div (hV i)).stronglyMeasurable.integral_prod_right'.measurable.ennreal_ofReal
  have hXm : Measurable (L.localAnnulusField hn g) :=
    (L.potentialBivector_measurable hn hG hg hPair.1 (q := fun t r => t+r*t)
      (measurable_fst.add (measurable_snd.mul measurable_fst))).sub
      (L.potentialBivector_measurable hn hG hg hPair.1 (q := fun t _ => t) measurable_fst)
  have hXc (i : ι) (t r : ℝ) : Continuous (fun x => L.localAnnulusField hn g (i,t,r,x)) :=
    (L.potentialBivector_spatial_smooth hn hPair.1 g hg (fun t r => t+r*t) i t r).continuous.sub
      (L.potentialBivector_spatial_smooth hn hPair.1 g hg (fun t _ => t) i t r).continuous
  refine observationLaw_integrable_of_row_budgets hn L hh (by norm_num : (0:ℝ) < 1)
    (mul_nonneg hC₀ hB) (hXm.norm.pow_const (2:ℕ)) (fun _ => sq_nonneg _)
    (fun i t r _ _ => (hXc i t r).norm.pow 2)
    (fun i t => ENNReal.ofReal C*ENNReal.ofReal (Q i t)) ?_ ?_
  · rw [recoveryBracket_const_mul _ _ _ (F := fun i t => ENNReal.ofReal (Q i t)) (fun i _ => hQ i),
      ENNReal.ofReal_mul hC₀]
    exact mul_le_mul_of_nonneg_left hBudget bot_le
  · intro i hi
    filter_upwards [logTime_ae_pos L.T,hVData i hi,hSource i hi,hTarget i hi] with t ht hVt hS hT
    obtain ⟨hVI,hVP,hZero,hI⟩ := hVt
    intro r hr
    have hr₀ := hh.trans hr.1
    let F := fun x => L.ρ x*g i t x
    let J := recoveryHeatPrimitive hn F
    have hF : ContDiff ℝ ∞ F := hPair.1.mul (hg i t)
    have hJDiff (a b : ℝ) (ha : 0 < a) (hb : a ≤ b) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
        gradS (J b) x-gradS (J a) x = gradS (fun y => ∫ w in a..b, heatApply (kernel n) w F y) x :=
      recoveryHeatPrimitive_gradient_difference hn hF ha hb hx
    let _ : IsFiniteMeasure (L.patch i t) := L.patch_finite i t
    have hA := actual_short_time_bivector_annulus_budget hn hPair (hg i t)
      ((hV i).comp (measurable_const.prodMk measurable_id)) hVI hVP hZero hI J hJDiff
      (L.patch i t) (L.patch_support i t) L.scale_pos ht hr₀ hD₁ hD₂ (hS r hr) (hT r hr)
    have hEq (x : Amb n) : L.localAnnulusField hn g (i,t,r,x) =
        (Real.sqrt t/L.s) • sphereBivector n x (gradS (J (t+r*t)) x-gradS (J t) x) := by
      change (Real.sqrt t/L.s) • sphereBivector n x (gradS (J (t+r*t)) x) -
        (Real.sqrt t/L.s) • sphereBivector n x (gradS (J t) x) = _
      change _ = (Real.sqrt t/L.s) • sphereBivectorCLM n x (gradS (J (t+r*t)) x-gradS (J t) x)
      rw [map_sub,smul_sub]
      rfl
    rw [one_mul,← ENNReal.ofReal_mul hC₀]
    apply ENNReal.ofReal_le_ofReal
    simp_rw [hEq]
    refine hA.trans ?_
    have hQt : 0 ≤ Q i t := integral_nonneg_of_ae (hVP.mono fun y hy => div_nonneg (sq_nonneg _) hy)
    have hR := pow_le_pow_left₀ hr₀.le hr.2 2
    calc
      _ ≤ (3/2)*(2*h)^2*D₁*D₂*Q i t := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by norm_num)) hD₁) hD₂) hQt
      _ = _ := by unfold C; ring

end RecoveryGradientList

end YauGap.Recovery
