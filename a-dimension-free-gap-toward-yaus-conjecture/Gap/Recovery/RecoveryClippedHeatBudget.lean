module

public import Gap.Recovery.RecoveryClippedFieldJets

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint Moving
open scoped ENNReal ContDiff TensorProduct

variable {n : ℕ}

/-- Algebra for the physical time normalization of the forward heat
bound of exponent 51/100. -/
theorem normalized_forward_heat_coefficient {D s t l : ℝ} (ht : 0 < t) (hl : 0 < l) :
    D*(s/t)*(t/l)^(51/100 : ℝ) = (D*(s/t)*t^(51/100 : ℝ))*l^(-(51/100) : ℝ) := by
  rw [Real.div_rpow ht.le hl.le, Real.rpow_neg hl.le]
  simp only [div_eq_mul_inv]
  ring

theorem normalized_forward_heat_dirichlet {D s t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    (D*(s/t)*t^(51/100 : ℝ))*(r*t)^(1-(51/100 : ℝ)) = D*r^(49/100 : ℝ)*s := by
  rw [show (1-(51/100 : ℝ)) = 49/100 by norm_num, Real.mul_rpow hr.le ht.le,
    show (D*(s/t)*t^(51/100 : ℝ))*(r^(49/100 : ℝ)*t^(49/100 : ℝ)) =
        D*r^(49/100 : ℝ)*(s/t)*(t^(51/100 : ℝ)*t^(49/100 : ℝ)) by ring,
    ← Real.rpow_add ht,show (51/100 : ℝ)+49/100=1 by norm_num,Real.rpow_one]
  field_simp

theorem fixedSpaceGradientEnergy_parameter_measurable
    {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {F : X → Amb n → V} (hF : Measurable (Function.uncurry F))
    (hFd : ∀ a, ContDiff ℝ ∞ (F a)) :
    Measurable (fun p : X × Amb n => fixedSpaceGradientEnergy (F p.1) p.2) := by
  unfold fixedSpaceGradientEnergy
  apply Finset.measurable_sum
  intro i hi
  exact ((measurable_parameter_derivative hF measurable_fst measurable_snd
    ((continuous_proj.clm_apply (continuous_const (y := EuclideanSpace.basisFun (Fin (n+2)) ℝ i))).measurable.comp
      measurable_snd) (fun p => (hFd p.1).differentiable (by simp) p.2)).norm.pow_const (2:ℕ))

section

variable {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

local instance recoveryClippedHeatBudgetMeasurableSpace : MeasurableSpace (Amb n ⊗[ℝ] Amb n) := borel _
local instance recoveryClippedHeatBudgetBorelSpace : BorelSpace (Amb n ⊗[ℝ] Amb n) := ⟨rfl⟩

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

def clippedEnergy (hn : 0 < n) (g β : ι → ℝ → Amb n → ℝ) (h : ℝ) (i : ι) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (L.s*(∫ x,fixedSpaceGradientEnergy (fun y => L.clippedField hn g β h (i,t,0,y)) x ∂round n))

theorem clippedEnergy_measurable (hn : 0 < n) (hρ : ContDiff ℝ ∞ L.ρ) (g β : ι → ℝ → Amb n → ℝ)
    (hG : ∀ i, Measurable (Function.uncurry (g i))) (hB : ∀ i, Measurable (Function.uncurry (β i)))
    (hg : ∀ i t, ContDiff ℝ ∞ (g i t)) (hβ : ∀ i t, ContDiff ℝ ∞ (β i t)) {h : ℝ} (hh : 0 < h)
    (i : ι) : Measurable (L.clippedEnergy hn g β h i) := by
  have hm : Measurable (fun p : ℝ × Amb n => L.clippedField hn g β h (i,p.1,0,p.2)) :=
    (L.clippedField_measurable hn hρ g β hG hB hg hh).comp
      (measurable_const.prodMk (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  have hE := fixedSpaceGradientEnergy_parameter_measurable (F := fun t x => L.clippedField hn g β h (i,t,0,x))
    hm (fun t => L.clippedField_spatial_smooth hn hρ g β hg hβ hh i t 0)
  exact (hE.stronglyMeasurable.integral_prod_right'.measurable.const_mul L.s).ennreal_ofReal

/-- Replacing the clipped physical field by its heat has cost
proportional to the 49/100 power times the true bracket derivative
energy. This is the square budget of the (M:35) replacement. -/
theorem clippedField_heat_differenceSq_le (hn : 0 < n) (hρ : ContDiff ℝ ∞ L.ρ)
    (g β : ι → ℝ → Amb n → ℝ)
    (hG : ∀ i, Measurable (Function.uncurry (g i))) (hB : ∀ i, Measurable (Function.uncurry (β i)))
    (hg : ∀ i t, ContDiff ℝ ∞ (g i t)) (hβ : ∀ i t, ContDiff ℝ ∞ (β i t))
    {h D B : ℝ} (hh : 0 < h) (hD : 0 ≤ D) (hB₀ : 0 ≤ B)
    (hEnergy : recoveryBracket L.indices L.weight L.T (L.clippedEnergy hn g β h) ≤ ENNReal.ofReal B)
    (hDensity : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ∀ l ∈ Ioc 0 (4*h*t),
      ∀ x, ‖x‖ = Real.sqrt n → (∫ y,kernel n l y x ∂L.patch i t) ≤
        D*(L.s/t)*(t/l)^(51/100 : ℝ)) :
    let Y := L.clippedField hn g β h
    let F := fun p => ‖Y p-observeHeat Y p‖^2
    let ν := L.observationLaw h 1
    let C := (2+2/(1-(2:ℝ)^(-((1-(51/100 : ℝ))/2)))^2)
    Integrable F ν ∧ (∫ p,F p ∂ν) ≤ C*D*(2*h)^(49/100 : ℝ)*B := by
  let Y := L.clippedField hn g β h
  let F := fun p => ‖Y p-observeHeat Y p‖^2
  let C := (2+2/(1-(2:ℝ)^(-((1-(51/100 : ℝ))/2)))^2)
  let C' := C*D*(2*h)^(49/100 : ℝ)
  let E := L.clippedEnergy hn g β h
  have hC : 0 ≤ C := by unfold C; positivity
  have hC' : 0 ≤ C' := by unfold C'; positivity
  have hY := L.clippedField_measurable hn hρ g β hG hB hg hh
  have hFm : Measurable F := (hY.sub (observeHeat_measurable hY)).norm.pow_const (2:ℕ)
  have hFc (i : ι) (t r : ℝ) (ht : 0 < t) (hr : r ∈ Ioc h (2*h)) : Continuous (fun x => F (i,t,r,x)) := by
    have hY₀ := (L.clippedField_spatial_smooth hn hρ g β hg hβ hh i t r).continuous
    exact (hY₀.sub (fixedSpaceHeat_continuous hn (mul_pos (hh.trans hr.1) ht) hY₀)).norm.pow 2
  refine observationLaw_integrable_of_row_budgets hn L hh (by norm_num : (0:ℝ) < 1)
    (mul_nonneg hC' hB₀) hFm (fun _ => sq_nonneg _) hFc (fun i t => ENNReal.ofReal C'*E i t) ?_ ?_
  · rw [recoveryBracket_const_mul _ _ _ (F := E)
        (fun i _ => L.clippedEnergy_measurable hn hρ g β hG hB hg hβ hh i),ENNReal.ofReal_mul hC']
    exact mul_le_mul_of_nonneg_left hEnergy bot_le
  · intro i hi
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
    have h := fixedSpaceHeat_observed_differenceSq_le hn (L.patch i t) (L.patch_support i t)
      (L.clippedField_spatial_smooth hn hρ g β hg hβ hh i t r)
      hD' (by norm_num : (0:ℝ) ≤ 51/100) (by norm_num : (51/100 : ℝ) < 1) hq hHz
    change _ ≤ ENNReal.ofReal C'*ENNReal.ofReal
      (L.s*(∫ x,fixedSpaceGradientEnergy (fun w => Y (i,t,0,w)) x ∂round n))
    rw [one_mul,← ENNReal.ofReal_mul hC']
    apply ENNReal.ofReal_le_ofReal
    change (∫ x,‖Y (i,t,r,x)-fixedSpaceHeat n q (fun w => Y (i,t,r,w)) x‖^2
      ∂heatObservationLaw (L.patch i t) q) ≤ _
    refine h.trans ?_
    let B₀ := ∫ x,fixedSpaceGradientEnergy (fun w => Y (i,t,0,w)) x ∂round n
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

end RecoveryGradientList

end

end YauGap.Recovery
