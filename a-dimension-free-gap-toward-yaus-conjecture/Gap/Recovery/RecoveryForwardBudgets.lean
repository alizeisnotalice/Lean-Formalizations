module

public import Gap.Recovery.RecoveryHeatFractionDensity

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint
open scoped ENNReal ContDiff

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

/-- Common forward heat and charge budgets for the single-row local
potentials. The source law can be the restriction of the original
positive common weight to the chosen central band. -/
structure ForwardChargeData (L : RecoveryGradientList n ι) (g V : ι → ℝ → Amb n → ℝ)
    (D B : ℝ) : Prop where
  charge : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T,
    Integrable (V i t) (weighted L.ρ) ∧ (0 ≤ᵐ[weighted L.ρ] V i t) ∧
    (∀ᵐ y ∂weighted L.ρ, V i t y = 0 → g i t y = 0) ∧
    Integrable (fun y => g i t y^2/V i t y) (weighted L.ρ)
  budget : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal (∫ y,g i t y^2/V i t y ∂weighted L.ρ)) ≤ ENNReal.ofReal B
  source : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ∀ l ∈ Ioc 0 t,
    ∀ x, ‖x‖ = Real.sqrt n →
      (∫ y,kernel n l x y ∂((weighted L.ρ).withDensity fun y => ENNReal.ofReal (V i t y))) ≤
        (D*L.s/t)*(t/l)^(51/100 : ℝ)
  target : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ∀ l ∈ Ioc 0 t,
    ∀ x, ‖x‖ = Real.sqrt n →
      (∫ y,kernel n l x y ∂L.patch i t) ≤ (D*L.s/t)*(t/l)^(51/100 : ℝ)

theorem forwardCharge_potential_and_annulus (hn : 0 < n) {A : Amb n → End n}
    (hPair : SmoothPair L.ρ A) {g V : ι → ℝ → Amb n → ℝ}
    (hG : ∀ i, Measurable (Function.uncurry (g i)))
    (hV : ∀ i, Measurable (Function.uncurry (V i)))
    (hg : ∀ i t, ContDiff ℝ ∞ (g i t)) {D B : ℝ}
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hData : L.ForwardChargeData g V D B)
    {h : ℝ} (hh : 0 < h) (hh₂ : 2*h ≤ 1/4) :
    let D₀ := D*(3:ℝ)^(51/100 : ℝ)
    let z := L.potentialBivector hn g (fun t _ => t)
    let Z := fun p => ‖L.localAnnulusField hn g p‖^2
    (MemLp z 2 (L.observationLaw h 2) ∧
      (∫ p,‖z p‖^2 ∂L.observationLaw h 2) ≤ chargePotentialObservationConstant*D₀*D₀*(2*h)^(-1/50 : ℝ)*B) ∧
    (Integrable Z (L.observationLaw h 1) ∧ (∫ p,Z p ∂L.observationLaw h 1) ≤ (6*D₀*D₀*h^2)*B) := by
  let D₀ := D*(3:ℝ)^(51/100 : ℝ)
  have hD₀ : 0 ≤ D₀ := by unfold D₀; positivity
  have hConst (t : ℝ) : D*(3:ℝ)^(51/100 : ℝ)*L.s/t = D₀*L.s/t := rfl
  let V₀ := fun i t => (weighted L.ρ).withDensity (fun y => ENNReal.ofReal (V i t y))
  have hSym (t : ℝ) (μ : Measure (Amb n)) (x : Amb n) :
      (∫ y,kernel n t y x ∂μ) = ∫ y,kernel n t x y ∂μ := by simp_rw [kernel_symm t (x := x)]
  constructor
  · apply L.observationLaw_potentialBivector_normSq_le hn hPair hh (by norm_num : (0:ℝ) < 2)
      (by linarith only [hh₂] : 2*(2*h) ≤ 1) hD₀ hD₀ hB g V hG hV hg hData.charge hData.budget
    · intro i hi
      filter_upwards [logTime_ae_pos L.T,hData.source i hi] with t ht hHeat
      intro w hw x hx
      have he := recovery_forward_density_short_fraction (V₀ i t)
        L.scale_pos ht hD (u := 0) le_rfl (by norm_num) hw hx hHeat
      rw [hSym]
      simpa only [zero_mul,zero_add,D₀] using he
    · intro i hi
      filter_upwards [logTime_ae_pos L.T,hData.target i hi] with t ht hHeat
      intro r hr w hw x hx
      rw [hSym]
      exact recovery_forward_density_short_fraction (L.patch i t)
        L.scale_pos ht hD (show 0 ≤ (2:ℝ)*r from mul_nonneg (by norm_num) (hh.trans hr.1).le)
        (by linarith only [hr.2,hh₂] : 2*r ≤ 1/2) hw hx hHeat
  · apply L.observationLaw_localAnnulus_normSq_le hn hPair hh hD₀ hD₀ hB g V hG hV hg hData.charge hData.budget
    · intro i hi
      filter_upwards [logTime_ae_pos L.T,hData.source i hi] with t ht hHeat
      intro r hr w hw x hx
      have hT : w/3 ∈ Ioc 0 t := ⟨div_pos (ht.trans_le hw.1) (by norm_num),by
        have hR : r ≤ 1/4 := hr.2.trans hh₂
        have he := mul_le_mul_of_nonneg_right hR ht.le
        nlinarith only [hw.2,he,ht.le]⟩
      have hD₁ : t/(w/3) ≤ 3 := by
        apply (div_le_iff₀ hT.1).2
        linarith only [hw.1]
      rw [hSym]
      exact (hHeat (w/3) hT x hx).trans
        ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (div_nonneg ht.le hT.1.le) hD₁ (by norm_num : (0:ℝ) ≤ 51/100))
          (by positivity [L.scale_pos] : 0 ≤ D*L.s/t)).trans_eq (by unfold D₀; ring))
    · intro i hi
      filter_upwards [logTime_ae_pos L.T,hData.target i hi] with t ht hHeat
      intro r hr w hw x hx
      rw [hSym]
      exact recovery_forward_density_annulus_fraction (L.patch i t)
        L.scale_pos ht hD (hh.trans hr.1).le (hr.2.trans hh₂) hw hx hHeat

end RecoveryGradientList

end YauGap.Recovery
