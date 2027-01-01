module

public import Gap.Recovery.WeakRecoveryClippedMassBudget
public import Gap.Recovery.RecoveryClippedDisagreement

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint Moving
open scoped ENNReal ContDiff TensorProduct

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

/-- The actual probability that clipping changes the local field.
The auxiliary trace uses the paper's parameter K⁻² and gives the
explicit positive exponent 49/800. -/
theorem weakClippedField_disagreement_probability_le (hn : 0 < n)
    {g : ι → ℝ → Amb n → ℝ} (J : L.WeakRecoveryJets hn g)
    {β : ι → ℝ → Amb n → ℝ} {dβ : ι → ℝ → Amb n → Amb n}
    (hB : ∀ i,Measurable (Function.uncurry (β i)))
    (hdβ : ∀ i,Measurable (Function.uncurry (dβ i)))
    (hβ : ∀ i t,VolumeHOne (β i t) (dβ i t))
    (hBox : ∀ i t,∀ᵐ x ∂round n,0 ≤ β i t x ∧ β i t x ≤ 1)
    {h D B E : ℝ} (hh : 0 < h) (h₂ : 2*h ≤ 1) (hD : 0 ≤ D) (hB₀ : 0 ≤ B) (hE : 0 ≤ E)
    (hFinite : L.mass ≠ (⊤ : ℝ≥0∞))
    (hGradient : recoveryBracket L.indices L.weight L.T (weakClippedEnergy J β dβ h) ≤
      ENNReal.ofReal (B*(h^(-1/16 : ℝ))^2))
    (hMassCost : recoveryBracket L.indices L.weight L.T (weakClippedMassCost J β h) ≤ ENNReal.ofReal B)
    (hCut : (L.observationLaw h 1).real {p | β p.1 p.2.1 p.2.2.2 ≠ 1} ≤ E*h^(49/100 : ℝ))
    (hDensity : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ∀ l ∈ Ioc 0 t,
      ∀ x, ‖x‖ = Real.sqrt n → (∫ y,kernel n l y x ∂L.patch i t) ≤
        D*(L.s/t)*(t/l)^(51/100 : ℝ)) :
    let ν := L.observationLaw h 1
    let C := (2+12/(1-(2:ℝ)^(-((1-(51/100 : ℝ))/2)))^2)
    ν.real {p | weakInitialLocalField J p ≠ weakClippedField J β h p} ≤
      (E+(C+4)*D*B)*h^(49/800 : ℝ) := by
  let ν := L.observationLaw h 1
  let _ : IsFiniteMeasure ν := ⟨(L.observationLaw_univ hn hh (by norm_num : (0:ℝ) < 1)).trans_lt (lt_top_iff_ne_top.2 hFinite)⟩
  let K := h^(-1/16 : ℝ)
  let a := h^(1/8 : ℝ)
  let C := (2+12/(1-(2:ℝ)^(-((1-(51/100 : ℝ))/2)))^2)
  have h₁ : h ≤ 1 := by linarith only [h₂]
  have hK : 0 < K := Real.rpow_pos_of_pos hh _
  have ha : 0 < a := Real.rpow_pos_of_pos hh _
  have ha₁ : a ≤ 1 := Real.rpow_le_one hh.le h₁ (by norm_num)
  have hKa : K^2 = a⁻¹ := by
    unfold K a
    rw [← Real.rpow_mul_natCast hh.le,← Real.rpow_neg hh.le]
    norm_num
  obtain ⟨hYI,hY⟩ := L.weakClippedField_observation_normSq_le hn J hB hdβ hβ hBox
    hh h₂ ha ha₁ hD (mul_nonneg hB₀ (sq_nonneg K)) hB₀ hGradient hMassCost hDensity
  let y := weakInitialLocalField J
  let Y := weakClippedField J β h
  have hDis := clipped_disagreement_mass_le ν (β := fun p => β p.1 p.2.1 p.2.2.2)
    (v := y) hK hYI
  change ν.real {p | y p ≠ Y p} ≤
    ν.real {p | β p.1 p.2.1 p.2.2.2 ≠ 1} + (∫ p,‖Y p‖^2 ∂ν)/K^2 at hDis
  refine hDis.trans ((add_le_add hCut (div_le_div_of_nonneg_right hY (sq_nonneg K))).trans ?_)
  have hPair : (C*D*a^(49/100 : ℝ)*(B*K^2)+4*D*a^(-(51/100) : ℝ)*B)/K^2 =
      (C+4)*D*B*a^(49/100 : ℝ) := by
    rw [hKa,div_inv_eq_mul,add_mul]
    have hE : a^(-(51/100) : ℝ)*a = a^(49/100 : ℝ) := by
      calc
        _ = a^(-(51/100) : ℝ)*a^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add ha]; norm_num
    have hB₁ : B*a⁻¹*a = B := by field_simp
    calc
      _ = C*D*a^(49/100 : ℝ)*(B*a⁻¹*a) + 4*D*B*(a^(-(51/100) : ℝ)*a) := by ring
      _ = _ := by rw [hE,hB₁]; ring
  change E*h^(49/100 : ℝ)+
    (C*D*a^(49/100 : ℝ)*(B*K^2)+4*D*a^(-(51/100) : ℝ)*B)/K^2 ≤ (E+(C+4)*D*B)*h^(49/800 : ℝ)
  have hExp : (1/8:ℝ)*(49/100:ℝ) = 49/800 := by norm_num
  have hA₂ : a^(49/100 : ℝ) = h^(49/800 : ℝ) := by
    unfold a
    rw [← Real.rpow_mul hh.le,hExp]
  rw [hPair,hA₂]
  have hPow : h^(49/100 : ℝ) ≤ h^(49/800 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hh h₁ (by norm_num)
  calc
    _ ≤ E*h^(49/800 : ℝ)+(C+4)*D*B*h^(49/800 : ℝ) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hPow hE) _
    _ = _ := by ring

end RecoveryGradientList

end YauGap.Recovery
