module

public import Gap.Recovery.WeakRecoveryCutoff

public import Gap.Recovery.RecoveryCancellationLimit

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection
open scoped ENNReal ContDiff

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

/-- The physical cutoff contribution to the bad observation set in
(M:35) and (M:36), after both positive bracket integrations. -/
theorem RecoveryGradientList.observationLaw_cutoff_mass_weak_le (hn : 0 < n)
    (L : RecoveryGradientList n ι) {h u D : ℝ} (hh : 0 < h) (hu : 0 < u) (hD : 0 ≤ D)
    (β ψ : ι → ℝ → Amb n → ℝ) (dψ : ι → ℝ → Amb n → Amb n)
    (hβ : ∀ i, Measurable (Function.uncurry (β i)))
    (hψ : ∀ i t, VolumeHOne (ψ i t) (dψ i t))
    (hEnergy : ∀ i ∈ L.indices,
      Measurable (fun t => ENNReal.ofReal (L.s*(∫ x,‖dψ i t x‖^2 ∂round n))))
    (hStart : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ∀ᵐ y ∂L.patch i t, ψ i t y = 1)
    (hCut : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ∀ᵐ x ∂round n, β i t x ≠ 1 → ψ i t x = 0)
    (hDensity : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ∀ l ∈ Ioc 0 (u*(2*h)*t),
      ∀ x, ‖x‖ = Real.sqrt n →
        (∫ y,kernel n l y x ∂L.patch i t) ≤ D*(L.s/t)*(t/l)^(51/100 : ℝ)) :
    let C := (2+2/(1-(2:ℝ)^(-((1-(51/100 : ℝ))/2)))^2)
    L.observationLaw h u {p | β p.1 p.2.1 p.2.2.2 ≠ 1} ≤ ENNReal.ofReal (C*D*(u*(2*h))^(49/100 : ℝ)) *
      recoveryBracket L.indices L.weight L.T (fun i t => ENNReal.ofReal (L.s*(∫ x,‖dψ i t x‖^2 ∂round n))) := by
  let α := recoveryAverageLaw h
  let _ : IsProbabilityMeasure α := recoveryAverageLaw_probability hh
  let C := (2+2/(1-(2:ℝ)^(-((1-(51/100 : ℝ))/2)))^2)
  let R := C*D*(u*(2*h))^(49/100 : ℝ)
  let E := fun i t => ENNReal.ofReal (L.s*(∫ x,‖dψ i t x‖^2 ∂round n))
  let X := RecoveryGradientList.Sample n ι
  let S : Set X := {p | β p.1 p.2.1 p.2.2.2 ≠ 1}
  have hβp : Measurable (fun p : X => β p.1 p.2.1 p.2.2.2) :=
    measurable_from_prod_countable_right fun i => (hβ i).comp (measurable_fst.prodMk measurable_snd.snd)
  have hS : MeasurableSet S := (measurableSet_eq_fun hβp measurable_const).compl
  have hF : Measurable (S.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hS
  have hα : ∀ᵐ r ∂α, r ∈ Ioc h (2*h) :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) (ENNReal.ofReal h⁻¹)
  have hR : 0 ≤ R := by dsimp only [R,C]; positivity
  change L.observationLaw h u S ≤ ENNReal.ofReal R * recoveryBracket L.indices L.weight L.T E
  rw [← recoveryBracket_const_mul _ _ _ (F := E) hEnergy]
  refine (lintegral_indicator_one hS).symm.le.trans ((L.observationLaw_lintegral h u hF).le.trans ?_)
  apply recoveryBracket_mono_ae
  intro i hi
  filter_upwards [logTime_ae_pos L.T,hStart i hi,hCut i hi,hDensity i hi] with t ht h1 h0 hHeat
  let βt := β i t
  let ψt := ψ i t
  let _ : IsFiniteMeasure (L.patch i t) := L.patch_finite i t
  let B := {x : Amb n | βt x ≠ 1}
  have hB : MeasurableSet B := (measurableSet_eq_fun
    ((hβ i).comp (measurable_const.prodMk measurable_id)) measurable_const).compl
  change (∫⁻ r,∫⁻ x,B.indicator (fun _ => (1:ℝ≥0∞)) x
      ∂heatObservationLaw (L.patch i t) ((u*r)*t) ∂α) ≤ ENNReal.ofReal R*E i t
  refine (lintegral_mono_ae ?_).trans_eq (by rw [lintegral_const,IsProbabilityMeasure.measure_univ (μ := α),mul_one])
  filter_upwards [hα] with r hr
  let q := (u*r)*t
  let ν := heatObservationLaw (L.patch i t) q
  have hr₀ : 0 < r := hh.trans hr.1
  have hq : 0 < q := mul_pos (mul_pos hu hr₀) ht
  have hqt : q ≤ u*(2*h)*t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr.2 hu.le) ht.le
  let _ : IsFiniteMeasure ν := heatObservationLaw_finite hn (L.patch i t) (L.patch_support i t) hq
  let D' := D*(L.s/t)*t^(51/100 : ℝ)
  have hD' : 0 ≤ D' := by have hs := L.scale_pos; dsimp [D']; positivity
  have hPow (l : ℝ) (hl : 0 < l) :
      D*(L.s/t)*(t/l)^(51/100 : ℝ) = D'*l^(-(51/100) : ℝ) := by
    rw [Real.div_rpow ht.le hl.le, Real.rpow_neg hl.le]
    unfold D'
    simp only [div_eq_mul_inv]
    ring
  have hDens (l : ℝ) (hl : 0 < l) (hlq : l ≤ q) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      (∫ y,kernel n l y x ∂L.patch i t) ≤ D'*l^(-(51/100) : ℝ) := by
    rw [← hPow l hl]
    exact hHeat l ⟨hl,hlq.trans hqt⟩ x hx
  have hAc : L.patch i t ≪ round n := (withDensity_absolutelyContinuous _ _).trans
    (withDensity_absolutelyContinuous _ _)
  have hM := observed_cutoff_disagreement_mass_weak hn (L.patch i t) (L.patch_support i t) hAc
    (hψ i t) h1 h0 hD' (by norm_num : (51/100 : ℝ) < 1) hq hDens
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hQ : q^(1-(51/100 : ℝ)) = (u*r)^(49/100 : ℝ)*t^(49/100 : ℝ) := by
    rw [show (1-(51/100 : ℝ)) = 49/100 by norm_num, Real.mul_rpow (mul_nonneg hu.le hr₀.le) ht.le]
  have hEq : C*D'*q^(1-(51/100 : ℝ)) = C*D*(u*r)^(49/100 : ℝ)*L.s := by
    rw [hQ]
    dsimp only [D']
    rw [show C*(D*(L.s/t)*t^(51/100 : ℝ))*((u*r)^(49/100 : ℝ)*t^(49/100 : ℝ)) =
        C*D*(u*r)^(49/100 : ℝ)*(L.s/t)*(t^(51/100 : ℝ)*t^(49/100 : ℝ)) by ring,
      ← Real.rpow_add ht,show (51/100 : ℝ)+49/100=1 by norm_num,Real.rpow_one]
    field_simp
  have hM' : ν.real B ≤ R*(L.s*(∫ x,‖dψ i t x‖^2 ∂round n)) := by
    change ν.real B ≤ C*D'*q^(1-(51/100 : ℝ))*(∫ x,‖dψ i t x‖^2 ∂round n) at hM
    rw [hEq] at hM
    refine hM.trans ?_
    have hScale := Real.rpow_le_rpow (mul_nonneg hu.le hr₀.le)
      (mul_le_mul_of_nonneg_left hr.2 hu.le) (by norm_num : (0:ℝ) ≤ 49/100)
    have hGrad : 0 ≤ ∫ x,‖dψ i t x‖^2 ∂round n := integral_nonneg fun _ => sq_nonneg _
    unfold R
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg L.scale_pos.le hGrad)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hScale (mul_nonneg hC hD)
  calc
    _ = ν B := lintegral_indicator_one hB
    _ = ENNReal.ofReal (ν.real B) := (ENNReal.ofReal_toReal (measure_ne_top ν B)).symm
    _ ≤ ENNReal.ofReal R*E i t := by
      rw [← ENNReal.ofReal_mul hR]
      exact ENNReal.ofReal_le_ofReal hM'

end YauGap.Recovery
