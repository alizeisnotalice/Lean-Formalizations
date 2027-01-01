module

public import Gap.Recovery.WeakClippedBudgetMeasurable
public import Gap.Recovery.WeakRecoveryBracketTransport
public import Gap.Recovery.WeakObservedDisplacementEnergy
public import Gap.Recovery.RecoveryClippedMassBudget

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint Moving
open scoped ENNReal ContDiff TensorProduct Topology

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

local instance weakClippedHeatBudgetMeasurableSpace : MeasurableSpace (FixedBivectors n) := borel _
local instance weakClippedHeatBudgetBorelSpace : BorelSpace (FixedBivectors n) := ⟨rfl⟩

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

set_option maxHeartbeats 1000000 in
/-- Replacing the clipped physical field by its heat has cost
proportional to the 49/100 power times the true bracket derivative
energy. This is the square budget of the (M:35) replacement. -/
theorem weakClippedField_heat_differenceSq_le (hn : 0 < n)
    {g : ι → ℝ → Amb n → ℝ} (J : L.WeakRecoveryJets hn g)
    {β : ι → ℝ → Amb n → ℝ} {dβ : ι → ℝ → Amb n → Amb n}
    (hB : ∀ i, Measurable (Function.uncurry (β i)))
    (hdβ : ∀ i,Measurable (Function.uncurry (dβ i)))
    (hβ : ∀ i t,VolumeHOne (β i t) (dβ i t))
    (hBox : ∀ i t,∀ᵐ x ∂round n,0 ≤ β i t x ∧ β i t x ≤ 1)
    {h D B : ℝ} (hh : 0 < h) (hD : 0 ≤ D) (hB₀ : 0 ≤ B)
    (hEnergy : recoveryBracket L.indices L.weight L.T (weakClippedEnergy J β dβ h) ≤ ENNReal.ofReal B)
    (hDensity : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ∀ l ∈ Ioc 0 (4*h*t),
      ∀ x, ‖x‖ = Real.sqrt n → (∫ y,kernel n l y x ∂L.patch i t) ≤
        D*(L.s/t)*(t/l)^(51/100 : ℝ)) :
    let Y := weakClippedField J β h
    let F := fun p => ‖Y p-observeHeat Y p‖^2
    let ν := L.observationLaw h 1
    let C := (2+2/(1-(2:ℝ)^(-((1-(51/100 : ℝ))/2)))^2)
    Integrable F ν ∧ (∫ p,F p ∂ν) ≤ C*D*(2*h)^(49/100 : ℝ)*B := by
  let Y := weakClippedField J β h
  let F := fun p => ‖Y p-observeHeat Y p‖^2
  let C := (2+2/(1-(2:ℝ)^(-((1-(51/100 : ℝ))/2)))^2)
  let C' := C*D*(2*h)^(49/100 : ℝ)
  let E := weakClippedEnergy J β dβ h
  have hC : 0 ≤ C := by unfold C; positivity
  have hC' : 0 ≤ C' := by unfold C'; positivity
  have hY := weakClippedField_measurable J hB hh
  have hFm : Measurable F := (hY.sub (observeHeat_measurable hY)).norm.pow_const (2:ℕ)
  have hRows (i : ι) (hi : i ∈ L.indices) : ∀ᵐ t ∂logTime L.T,∀ r ∈ Ioc h (2*h),
      Integrable (fun x => F (i,t,r,x)) (heatObservationLaw (L.patch i t) ((1*r)*t)) ∧
        ENNReal.ofReal (∫ x,F (i,t,r,x) ∂heatObservationLaw (L.patch i t) ((1*r)*t)) ≤
          ENNReal.ofReal C'*E i t := by
    filter_upwards [logTime_ae_pos L.T,hDensity i hi] with t ht hHeat
    intro r hr
    have hr₀ := hh.trans hr.1
    let q := r*t
    have hq := mul_pos hr₀ ht
    let D' := D*(L.s/t)*t^(51/100 : ℝ)
    have hD' : 0 ≤ D' := by have hs := L.scale_pos; unfold D'; positivity
    let _ : IsFiniteMeasure (L.patch i t) := L.patch_finite i t
    have hHz (l : ℝ) (hl : 0 < l) (hlq : l ≤ 2*q) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
        (∫ y,kernel n l y x ∂L.patch i t) ≤ D'*l^(-(51/100) : ℝ) := by
      rw [← normalized_forward_heat_coefficient ht hl]
      exact hHeat l ⟨hl,hlq.trans (by
        change 2*(r*t) ≤ 4*h*t
        nlinarith only [mul_le_mul_of_nonneg_right hr.2 ht.le])⟩ x hx
    have hm : Measurable (fun x => Y (i,t,r,x)) := hY.comp
      (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    obtain ⟨hInt,hDiff⟩ := fixedSpaceHeat_observed_differenceSq_weak hn (L.patch i t) (L.patch_support i t)
      hm (weakClippedField_slice_jet J hβ hBox hh i ht r)
      hD' (by norm_num : (0:ℝ) ≤ 51/100) (by norm_num : (51/100 : ℝ) < 1) hq hHz
    refine ⟨by simpa only [F,observeHeat,one_mul] using hInt,?_⟩
    change _ ≤ ENNReal.ofReal C'*ENNReal.ofReal
      (L.s*(∫ x,∑ j,‖weakClippedDerivative J β dβ h i t x j‖^2 ∂round n))
    rw [one_mul,← ENNReal.ofReal_mul hC']
    apply ENNReal.ofReal_le_ofReal
    change (∫ x,‖Y (i,t,r,x)-fixedSpaceHeat n q (fun w => Y (i,t,r,w)) x‖^2
      ∂heatObservationLaw (L.patch i t) q) ≤ _
    refine hDiff.trans ?_
    let B₀ := ∫ x,∑ j,‖weakClippedDerivative J β dβ h i t x j‖^2 ∂round n
    change C*D'*q^(1-(51/100 : ℝ))*B₀ ≤ C'*(L.s*B₀)
    have hEq : C*D'*q^(1-(51/100 : ℝ)) = C*(D*r^(49/100 : ℝ)*L.s) := by
      rw [mul_assoc,normalized_forward_heat_dirichlet ht hr₀]
    rw [hEq]
    have hNg : 0 ≤ B₀ := integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hPower := Real.rpow_le_rpow hr₀.le hr.2 (by norm_num : (0:ℝ) ≤ 49/100)
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPower (mul_nonneg hC hD))
      (mul_nonneg L.scale_pos.le hNg)
    unfold C'
    convert he using 1 <;> ring

  refine observationLaw_integrable_of_weak_row_budgets hn L hh (by norm_num : (0:ℝ) < 1)
    (mul_nonneg hC' hB₀) hFm (fun _ => sq_nonneg _)
    (fun i hi => (hRows i hi).mono fun _ ht r hr => (ht r hr).1)
    (fun i t => ENNReal.ofReal C'*E i t) ?_
    (fun i hi => (hRows i hi).mono fun _ ht r hr => (ht r hr).2)
  rw [recoveryBracket_const_mul _ _ _ (F := E)
      (fun i _ => weakClippedEnergy_measurable J hB hdβ hh i),ENNReal.ofReal_mul hC']
  exact mul_le_mul_of_nonneg_left hEnergy bot_le

end RecoveryGradientList

end YauGap.Recovery
