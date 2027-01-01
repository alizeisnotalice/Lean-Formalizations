module

public import Gap.Recovery.WeakRecoveryClippedHeatBudget

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint Moving
open scoped ENNReal ContDiff TensorProduct

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

local instance weakClippedMassBudgetMeasurableSpace : MeasurableSpace (Amb n ⊗[ℝ] Amb n) := borel _
local instance weakClippedMassBudgetBorelSpace : BorelSpace (Amb n ⊗[ℝ] Amb n) := ⟨rfl⟩

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

set_option maxHeartbeats 1100000 in
/-- The (M:32) trace of the actual clipped vector on the forward
observation law. Both physical volume costs retain the bracket weights. -/
theorem weakClippedField_observation_normSq_le (hn : 0 < n)
    {g : ι → ℝ → Amb n → ℝ} (J : L.WeakRecoveryJets hn g)
    {β : ι → ℝ → Amb n → ℝ} {dβ : ι → ℝ → Amb n → Amb n}
    (hB : ∀ i,Measurable (Function.uncurry (β i)))
    (hdβ : ∀ i,Measurable (Function.uncurry (dβ i)))
    (hβ : ∀ i t,VolumeHOne (β i t) (dβ i t))
    (hBox : ∀ i t,∀ᵐ x ∂round n,0 ≤ β i t x ∧ β i t x ≤ 1)
    {h a D E M : ℝ} (hh : 0 < h) (h₂ : 2*h ≤ 1) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hGradient : recoveryBracket L.indices L.weight L.T (weakClippedEnergy J β dβ h) ≤ ENNReal.ofReal E)
    (hMassCost : recoveryBracket L.indices L.weight L.T (weakClippedMassCost J β h) ≤ ENNReal.ofReal M)
    (hDensity : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ∀ l ∈ Ioc 0 t,
      ∀ x, ‖x‖ = Real.sqrt n → (∫ y,kernel n l y x ∂L.patch i t) ≤
        D*(L.s/t)*(t/l)^(51/100 : ℝ)) :
    let Y := weakClippedField J β h
    let ν := L.observationLaw h 1
    let C := (2+12/(1-(2:ℝ)^(-((1-(51/100 : ℝ))/2)))^2)
    Integrable (fun p => ‖Y p‖^2) ν ∧
      (∫ p,‖Y p‖^2 ∂ν) ≤ C*D*a^(49/100 : ℝ)*E+4*D*a^(-(51/100) : ℝ)*M := by
  let Y := weakClippedField J β h
  let C := (2+12/(1-(2:ℝ)^(-((1-(51/100 : ℝ))/2)))^2)
  let U := C*D*a^(49/100 : ℝ)
  let V := 4*D*a^(-(51/100) : ℝ)
  let E₀ := weakClippedEnergy J β dβ h
  let M₀ := weakClippedMassCost J β h
  have hC : 0 ≤ C := by unfold C; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hY := weakClippedField_measurable J hB hh
  have hEm := weakClippedEnergy_measurable J hB hdβ hh
  have hMm := weakClippedMassCost_measurable J hB hh
  refine observationLaw_integrable_of_weak_row_budgets hn L hh (by norm_num : (0:ℝ) < 1)
    (add_nonneg (mul_nonneg hU hE) (mul_nonneg hV hM)) (hY.norm.pow_const (2:ℕ)) (fun _ => sq_nonneg _)
    (fun i _ => (logTime_ae_pos L.T).mono fun t ht r hr => by
      let _ : IsFiniteMeasure (L.patch i t) := L.patch_finite i t
      have hq : 0 < (1*r)*t := by rw [one_mul]; exact mul_pos (hh.trans hr.1) ht
      have hv := (weakClippedField_slice_jet J hβ hBox hh i ht r).1
      exact (heatObservationLaw_integral_weak hn (L.patch_support i t) hq
        (hv.integrable_norm_pow (p := 2) (by norm_num))).1)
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
    have hF := weakClippedField_slice_jet J hβ hBox hh i ht r
    have hMoment := (round_heat_hilbert_displacement_moment_weak hn (L.patch_support i t) hF
      hD' (by norm_num : (0:ℝ) ≤ 51/100) (by norm_num : (51/100 : ℝ) < 1) hq hqT hb hbT hHz).2
    have hEq := (heatObservationLaw_integral_weak hn (L.patch_support i t) hq
      (hF.1.integrable_norm_pow (p := 2) (by norm_num))).2
    unfold Selection.heatApply at hEq
    simp only [ite_eq_right hq.ne'] at hEq
    change (∫ x,‖F x‖^2 ∂heatObservationLaw (L.patch i t) q) =
      ∫ y,∫ x,kernel n q y x*‖F x‖^2 ∂round n ∂L.patch i t at hEq
    have hE₁ : 0 ≤ L.s*(∫ x,∑ j,‖weakClippedDerivative J β dβ h i t x j‖^2 ∂round n) :=
      mul_nonneg L.scale_pos.le (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hM₁ : 0 ≤ (L.s/t)*(∫ x,‖F x‖^2 ∂round n) :=
      mul_nonneg (div_nonneg L.scale_pos.le ht.le) (integral_nonneg fun _ => sq_nonneg _)
    change _ ≤ ENNReal.ofReal U*ENNReal.ofReal (L.s*(∫ x,∑ j,‖weakClippedDerivative J β dβ h i t x j‖^2 ∂round n)) +
      ENNReal.ofReal V*ENNReal.ofReal ((L.s/t)*(∫ x,‖F x‖^2 ∂round n))
    rw [one_mul,hEq,← ENNReal.ofReal_mul hU,← ENNReal.ofReal_mul hV,
      ← ENNReal.ofReal_add (mul_nonneg hU hE₁) (mul_nonneg hV hM₁)]
    apply ENNReal.ofReal_le_ofReal
    refine hMoment.trans_eq ?_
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
