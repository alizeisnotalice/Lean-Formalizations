module

public import Gap.Recovery.RecoveryClippedHeatBudget

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint Moving
open scoped ENNReal ContDiff TensorProduct

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

local instance recoveryClippedMassBudgetMeasurableSpace : MeasurableSpace (Amb n ⊗[ℝ] Amb n) := borel _
local instance recoveryClippedMassBudgetBorelSpace : BorelSpace (Amb n ⊗[ℝ] Amb n) := ⟨rfl⟩

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

def clippedMassCost (hn : 0 < n) (g β : ι → ℝ → Amb n → ℝ) (h : ℝ) (i : ι) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((L.s/t)*(∫ x,‖L.clippedField hn g β h (i,t,0,x)‖^2 ∂round n))

theorem clippedMassCost_measurable (hn : 0 < n) (hρ : ContDiff ℝ ∞ L.ρ) (g β : ι → ℝ → Amb n → ℝ)
    (hG : ∀ i, Measurable (Function.uncurry (g i))) (hB : ∀ i, Measurable (Function.uncurry (β i)))
    (hg : ∀ i t, ContDiff ℝ ∞ (g i t)) {h : ℝ} (hh : 0 < h) (i : ι) :
    Measurable (L.clippedMassCost hn g β h i) := by
  have hm : Measurable (fun p : ℝ × Amb n => L.clippedField hn g β h (i,p.1,0,p.2)) :=
    (L.clippedField_measurable hn hρ g β hG hB hg hh).comp
      (measurable_const.prodMk (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  exact ((measurable_const.div measurable_id).mul
    (hm.norm.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'.measurable).ennreal_ofReal

/-- The (M:32) trace of the actual clipped vector on the forward
observation law. Both physical volume costs retain the bracket weights. -/
theorem clippedField_observation_normSq_le (hn : 0 < n) (hρ : ContDiff ℝ ∞ L.ρ)
    (g β : ι → ℝ → Amb n → ℝ)
    (hG : ∀ i, Measurable (Function.uncurry (g i))) (hB : ∀ i, Measurable (Function.uncurry (β i)))
    (hg : ∀ i t, ContDiff ℝ ∞ (g i t)) (hβ : ∀ i t, ContDiff ℝ ∞ (β i t))
    {h a D E M : ℝ} (hh : 0 < h) (h₂ : 2*h ≤ 1) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hGradient : recoveryBracket L.indices L.weight L.T (L.clippedEnergy hn g β h) ≤ ENNReal.ofReal E)
    (hMassCost : recoveryBracket L.indices L.weight L.T (L.clippedMassCost hn g β h) ≤ ENNReal.ofReal M)
    (hDensity : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ∀ l ∈ Ioc 0 t,
      ∀ x, ‖x‖ = Real.sqrt n → (∫ y,kernel n l y x ∂L.patch i t) ≤
        D*(L.s/t)*(t/l)^(51/100 : ℝ)) :
    let Y := L.clippedField hn g β h
    let ν := L.observationLaw h 1
    let C := (2+12/(1-(2:ℝ)^(-((1-(51/100 : ℝ))/2)))^2)
    Integrable (fun p => ‖Y p‖^2) ν ∧
      (∫ p,‖Y p‖^2 ∂ν) ≤ C*D*a^(49/100 : ℝ)*E+4*D*a^(-(51/100) : ℝ)*M := by
  let Y := L.clippedField hn g β h
  let C := (2+12/(1-(2:ℝ)^(-((1-(51/100 : ℝ))/2)))^2)
  let U := C*D*a^(49/100 : ℝ)
  let V := 4*D*a^(-(51/100) : ℝ)
  let E₀ := L.clippedEnergy hn g β h
  let M₀ := L.clippedMassCost hn g β h
  have hC : 0 ≤ C := by unfold C; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hY := L.clippedField_measurable hn hρ g β hG hB hg hh
  have hEm := L.clippedEnergy_measurable hn hρ g β hG hB hg hβ hh
  have hMm := L.clippedMassCost_measurable hn hρ g β hG hB hg hh
  refine observationLaw_integrable_of_row_budgets hn L hh (by norm_num : (0:ℝ) < 1)
    (add_nonneg (mul_nonneg hU hE) (mul_nonneg hV hM)) (hY.norm.pow_const (2:ℕ)) (fun _ => sq_nonneg _)
    (fun i t r _ _ => (L.clippedField_spatial_smooth hn hρ g β hg hβ hh i t r).continuous.norm.pow 2)
    (fun i t => ENNReal.ofReal U*E₀ i t+ENNReal.ofReal V*M₀ i t) ?_ ?_
  · rw [recoveryBracket_add _ _ _ (F := fun i t => ENNReal.ofReal U*E₀ i t)
      (G := fun i t => ENNReal.ofReal V*M₀ i t) (fun i _ => (hEm i).const_mul _),
      recoveryBracket_const_mul _ _ _ (F := E₀) (fun i _ => hEm i),
      recoveryBracket_const_mul _ _ _ (F := M₀) (fun i _ => hMm i),
      ENNReal.ofReal_add (mul_nonneg hU hE) (mul_nonneg hV hM), ENNReal.ofReal_mul hU,ENNReal.ofReal_mul hV]
    exact add_le_add (mul_le_mul_of_nonneg_left hGradient bot_le) (mul_le_mul_of_nonneg_left hMassCost bot_le)
  · intro i hi
    filter_upwards [logTime_ae_pos L.T,hDensity i hi] with t ht hHeat
    intro r hr
    let q := r*t
    let b := a*t
    let F := fun x => Y (i,t,r,x)
    let D' := D*(L.s/t)*t^(51/100 : ℝ)
    have hD' : 0 ≤ D' := by have hs := L.scale_pos; unfold D'; positivity
    have hq := mul_pos (hh.trans hr.1) ht
    have hqT : q ≤ t := by
      unfold q
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hr.2.trans h₂) ht.le
    have hb := mul_pos ha ht
    have hbT : b ≤ t := by unfold b; simpa only [one_mul] using mul_le_mul_of_nonneg_right ha₁ ht.le
    let _ : IsFiniteMeasure (L.patch i t) := L.patch_finite i t
    have hHz (l : ℝ) (hl : 0 < l) (hlq : l ≤ t) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
        (∫ y,kernel n l y x ∂L.patch i t) ≤ D'*l^(-(51/100) : ℝ) := by
      rw [← normalized_forward_heat_coefficient ht hl]
      exact hHeat l ⟨hl,hlq⟩ x hx
    have hF := L.clippedField_spatial_smooth hn hρ g β hg hβ hh i t r
    have h := round_heat_hilbert_displacement_moment hn (L.patch i t) (L.patch_support i t) hF
      hD' (by norm_num : (0:ℝ) ≤ 51/100) (by norm_num : (51/100 : ℝ) < 1) hq hqT hb hbT hHz
    have hEq := heatObservationLaw_integral hn (L.patch i t) (L.patch_support i t) hq (hF.continuous.norm.pow 2)
    unfold Selection.heatApply at hEq
    simp only [ite_eq_right hq.ne'] at hEq
    change (∫ x,‖F x‖^2 ∂heatObservationLaw (L.patch i t) q) =
      ∫ y,∫ x,kernel n q y x*‖F x‖^2 ∂round n ∂L.patch i t at hEq
    have hE₁ : 0 ≤ L.s*(∫ x,fixedSpaceGradientEnergy F x ∂round n) :=
      mul_nonneg L.scale_pos.le (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hM₁ : 0 ≤ (L.s/t)*(∫ x,‖F x‖^2 ∂round n) :=
      mul_nonneg (div_nonneg L.scale_pos.le ht.le) (integral_nonneg fun _ => sq_nonneg _)
    change _ ≤ ENNReal.ofReal U*ENNReal.ofReal (L.s*(∫ x,fixedSpaceGradientEnergy F x ∂round n)) +
      ENNReal.ofReal V*ENNReal.ofReal ((L.s/t)*(∫ x,‖F x‖^2 ∂round n))
    rw [one_mul,hEq,← ENNReal.ofReal_mul hU,← ENNReal.ofReal_mul hV,
      ← ENNReal.ofReal_add (mul_nonneg hU hE₁) (mul_nonneg hV hM₁)]
    apply ENNReal.ofReal_le_ofReal
    refine h.trans_eq ?_
    have hE₂ : C*D'*b^(1-(51/100 : ℝ)) = U*L.s := by
      rw [mul_assoc, normalized_forward_heat_dirichlet ht ha]
      unfold U
      ring
    have hM₂ : 4*D'*b^(-(51/100) : ℝ) = V*(L.s/t) := by
      unfold D' b V
      rw [Real.mul_rpow ha.le ht.le,Real.rpow_neg ht.le]
      have he : t^(51/100 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
      field_simp
    rw [hE₂,hM₂]
    ring

end RecoveryGradientList

end YauGap.Recovery
