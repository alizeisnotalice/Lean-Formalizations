module

public import Gap.Recovery.RecoveryPrimitiveFamily

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Selection Heat Endpoint Moving InnerProductSpace TensorProduct
open scoped ENNReal ContDiff InnerProductSpace TensorProduct

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

local instance recoveryPotentialBracketMeasurableSpace : MeasurableSpace (Amb n ⊗[ℝ] Amb n) := borel _
local instance recoveryPotentialBracketBorelSpace : BorelSpace (Amb n ⊗[ℝ] Amb n) := ⟨rfl⟩
local instance recoveryPotentialBracketWeightedSFinite (ρ : Amb n → ℝ) : SFinite (weighted ρ) := by unfold weighted; infer_instance

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

/-- The actual local potential in the fixed bivector representation,
with the time factor used in (M:33) and (M:35). -/
def potentialBivector (hn : 0 < n) (g : ι → ℝ → Amb n → ℝ) (q : ℝ → ℝ → ℝ)
    (p : Sample n ι) : Amb n ⊗[ℝ] Amb n :=
  (Real.sqrt p.2.1/L.s) • sphereBivector n p.2.2.2
    (gradS (recoveryHeatPrimitive hn (fun y => L.ρ y*g p.1 p.2.1 y) (q p.2.1 p.2.2.1)) p.2.2.2)

theorem potentialBivector_measurable (hn : 0 < n) {g : ι → ℝ → Amb n → ℝ}
    (hG : ∀ i, Measurable (Function.uncurry (g i)))
    (hg : ∀ i t, ContDiff ℝ ∞ (g i t)) (hρ : ContDiff ℝ ∞ L.ρ)
    {q : ℝ → ℝ → ℝ} (hq : Measurable (Function.uncurry q)) :
    Measurable (L.potentialBivector hn g q) := by
  apply measurable_from_prod_countable_right
  intro i
  have hm : Measurable (fun p : (ℝ × ℝ) × Amb n => L.ρ p.2*g i p.1.1 p.2) :=
    (L.density_continuous.measurable.comp measurable_snd).mul
      ((hG i).comp (measurable_fst.fst.prodMk measurable_snd))
  have hp := recoveryHeatPrimitive_parameter_gradient_measurable hn
    (F := fun p : ℝ × ℝ => fun y => L.ρ y*g i p.1 y)
    (fun p => hρ.mul (hg i p.1)) hm hq
  have hF := hp.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  have hL : Continuous (fun p : Amb n × Amb n => sphereBivector n p.1 p.2) :=
    sphereBivector_continuous continuous_fst continuous_snd
  exact ((Real.continuous_sqrt.measurable.comp measurable_fst).div_const L.s).smul
    (hL.measurable.comp (measurable_snd.snd.prodMk hF))

/-- Integrating the actual first (M:33) estimate yields the weak
square-integrability statement needed for bracket cancellation. -/
theorem observationLaw_potentialBivector_normSq_le (hn : 0 < n)
    {A : Amb n → End n} (hPair : SmoothPair L.ρ A) {h u D₁ D₂ B : ℝ}
    (hh : 0 < h) (hu : 0 < u) (hu₂ : u*(2*h) ≤ 1)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hB : 0 ≤ B)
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
    (hSource : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ∀ w ∈ Ioc 0 t,
      ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
        (∫ x, kernel n (w/3) x y ∂((weighted L.ρ).withDensity fun x => ENNReal.ofReal (V i t x))) ≤
          (D₁*L.s/t)*(w/t)^(-(51/100) : ℝ))
    (hTarget : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T,
      ∀ r ∈ Ioc h (2*h), ∀ w ∈ Ioc 0 t, ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
        (∫ y, kernel n ((u*r)*t+w/3) y x ∂L.patch i t) ≤
          (D₂*L.s/t)*(u*r+w/t)^(-(51/100) : ℝ)) :
    let z := L.potentialBivector hn g (fun t _ => t)
    let ν := L.observationLaw h u
    MemLp z 2 ν ∧
      (∫ p,‖z p‖^2 ∂ν) ≤ chargePotentialObservationConstant*D₁*D₂*(u*h)^(-1/50 : ℝ)*B := by
  let ν := L.observationLaw h u
  let α := recoveryAverageLaw h
  let _ : IsProbabilityMeasure α := recoveryAverageLaw_probability hh
  let z := L.potentialBivector hn g (fun t _ => t)
  let C := chargePotentialObservationConstant*D₁*D₂*(u*h)^(-1/50 : ℝ)
  let Q := fun i t => ∫ y,g i t y^2/V i t y ∂weighted L.ρ
  have hK : 0 ≤ chargePotentialObservationConstant := by unfold chargePotentialObservationConstant; positivity
  have hC₀ : 0 ≤ C := by unfold C; positivity
  have hz : Measurable z := L.potentialBivector_measurable hn hG hg hPair.1 measurable_fst
  have hQ (i : ι) : Measurable (fun t => ENNReal.ofReal (Q i t)) :=
    (((hG i).pow_const (2:ℕ)).div (hV i)).stronglyMeasurable.integral_prod_right'.measurable.ennreal_ofReal
  have hα : ∀ᵐ r ∂α, r ∈ Ioc h (2*h) :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) (ENNReal.ofReal h⁻¹)
  have hL : (∫⁻ p,ENNReal.ofReal (‖z p‖^2) ∂ν) ≤ ENNReal.ofReal (C*B) := by
    change (∫⁻ p,ENNReal.ofReal (‖z p‖^2) ∂L.observationLaw h u) ≤ _
    rw [L.observationLaw_lintegral h u (hz.norm.pow_const (2:ℕ)).ennreal_ofReal,ENNReal.ofReal_mul hC₀]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hBudget bot_le)
    rw [← recoveryBracket_const_mul _ _ _ (F := fun i t => ENNReal.ofReal (Q i t)) (fun i _ => hQ i)]
    apply recoveryBracket_mono_ae
    intro i hi
    filter_upwards [logTime_ae_pos L.T,hVData i hi,hSource i hi,hTarget i hi] with t ht hVt hS hT
    obtain ⟨hVI,hVP,hZero,hI⟩ := hVt
    let _ : IsFiniteMeasure (L.patch i t) := L.patch_finite i t
    have hQt : 0 ≤ Q i t :=
      integral_nonneg_of_ae (hVP.mono fun y hy => div_nonneg (sq_nonneg _) hy)
    change (∫⁻ r,∫⁻ x,ENNReal.ofReal (‖z (i,t,r,x)‖^2)
      ∂heatObservationLaw (L.patch i t) ((u*r)*t) ∂α) ≤ ENNReal.ofReal C*ENNReal.ofReal (Q i t)
    refine (lintegral_mono_ae ?_).trans_eq (by rw [lintegral_const,IsProbabilityMeasure.measure_univ (μ := α),mul_one])
    filter_upwards [hα] with r hr
    let F := fun x => L.ρ x*g i t x
    let j := recoveryHeatPrimitive hn F t
    have hF : ContDiff ℝ ∞ F := hPair.1.mul (hg i t)
    have hj := recoveryHeatPrimitive_smooth hn hF t
    have hμ := L.patch_support i t
    have hUr := mul_pos hu (hh.trans hr.1)
    have hUr₁ : u*r ≤ 1 := (mul_le_mul_of_nonneg_left hr.2 hu.le).trans hu₂
    let M := heatObservationLaw (L.patch i t) ((u*r)*t)
    have hSupp := heatObservationLaw_support (L.patch i t) ((u*r)*t)
    let _ : IsFiniteMeasure M := heatObservationLaw_finite hn (L.patch i t) hμ (mul_pos hUr ht)
    have hCont : Continuous (fun x => z (i,t,r,x)) :=
      (sphereBivector_continuous continuous_id (contDiff_gradS hj).continuous).const_smul (Real.sqrt t/L.s)
    have hInt : Integrable (fun x => ‖z (i,t,r,x)‖^2) M :=
      (memLp_roundSupport hSupp (hCont.norm.pow 2)).integrable (by norm_num)
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => sq_nonneg _),
      ← ENNReal.ofReal_mul hC₀]
    apply ENNReal.ofReal_le_ofReal
    have hjEq (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
        j x = Endpoint.roundHeatPrimitive n t (fun y => L.ρ y*g i t y) x :=
      recoveryHeatPrimitive_value hn hF.continuous ht hx
    have hR := actual_observed_potential_bivector_budget hn hPair (hg i t) hj
      ((hV i).comp (measurable_const.prodMk measurable_id)) hVI hVP hZero hI
      (L.patch i t) hμ L.scale_pos ht hUr hUr₁ hjEq hD₁ hD₂ hS (hT r hr)
    change (∫ x,‖z (i,t,r,x)‖^2 ∂M) ≤ _ at hR
    refine hR.trans ?_
    have hPower : (u*r)^(-1/50 : ℝ) ≤ (u*h)^(-1/50 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hu hh) (mul_le_mul_of_nonneg_left hr.1.le hu.le) (by norm_num)
    change chargePotentialObservationConstant*D₁*D₂*Q i t*(u*r)^(-1/50 : ℝ) ≤ C*Q i t
    calc
      _ ≤ chargePotentialObservationConstant*D₁*D₂*Q i t*(u*h)^(-1/50 : ℝ) :=
        mul_le_mul_of_nonneg_left hPower (by positivity)
      _ = _ := by unfold C; ring
  have hI : Integrable (fun p => ‖z p‖^2) ν :=
    ⟨hz.aestronglyMeasurable.norm.pow 2,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).2
      (hL.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).2 hI,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₀ hB)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => sq_nonneg _)]
  exact hL

end RecoveryGradientList

end YauGap.Recovery
