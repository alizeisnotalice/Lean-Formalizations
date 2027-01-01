module

public import Gap.Recovery.ActualRecoveryM26Overlap

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Endpoint Moving Selection
open scoped ENNReal ContDiff Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- The total original activated support cost in the common log-time band.
The actual amplitude weights cancel by support and bounded multiplicity;
the estimate needs neither a uniform row mass nor a fixed list size. -/
theorem actual_recovery_M26_support
    (L : RecoveryGradientList n ℕ) (hρ : L.ρ = ρ) (hs : L.s = s)
    (Q : ℕ → CommonPhysicalSources hn p pair s ι)
    (a : Amb n → ℝ) (ha : ContDiff ℝ ∞ a)
    (hm : ∀ i, L.weight i = ENNReal.ofReal (amplitudeLevel i)^2)
    (η : ℕ → ℝ → Amb n → ℝ) (hηm : ∀ i, Measurable (Function.uncurry (η i)))
    (hTU : ∀ i∈L.indices, 2*L.T ≤ (Q i).U)
    (hSupp : ∀ i∈L.indices, ∀ t x, ‖x‖ = Real.sqrt n → 0 < η i t x →
      a x / amplitudeLevel i ∈ Icc (1/4:ℝ) 6 ∧
      x ∈ centralBand (1/8) 16 s (Q i).scale t) :
    let H := ENNReal.ofReal (8*Real.log 128 + Real.log ((2^52:ℝ)*128)/48)
    recoveryBracket L.indices L.weight L.T (fun i t => (weighted ρ) {x | 0 < η i t x}) ≤
      (5:ℝ≥0∞)*H*∫⁻ x, ENNReal.ofReal (16*a x^2) ∂weighted ρ := by
  intro H
  let hs₀ : 0 < s := hs ▸ L.scale_pos
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  let B i := {z : ℝ×Amb n | z.2 ∈ centralBand (1/8) 16 s (Q i).scale z.1}
  let U i := {z : ℝ×Amb n | 0 < η i z.1 z.2}
  let F i t x := (U i).indicator (fun _ => (1:ℝ≥0∞)) (t,x)
  let E x := ENNReal.ofReal (16*a x^2)
  have hBm (i : ℕ) : MeasurableSet (B i) := measurableSet_Icc.preimage ((Q i).scale_joint_measurable hs₀.le)
  have hUm (i : ℕ) : MeasurableSet (U i) := measurableSet_lt measurable_const (hηm i)
  have hFm (i : ℕ) : Measurable (Function.uncurry (F i)) := measurable_const.indicator (hUm i)
  have hE : Measurable E := ((ha.continuous.measurable.pow_const (2:ℕ)).const_mul 16).ennreal_ofReal
  have hOcc : ∀ᵐ x ∂weighted ρ, ∀ i∈L.indices, logTime L.T {t | (t,x) ∈ B i} ≤ H := by
    filter_upwards [pair.2.2.1.2.1] with x hx i hi
    have h := recovery_common_band_occupation (Q i) hs₀ (c := 1/8) (C := 16)
      (by norm_num) (by norm_num) (hTU i hi) hx
    exact h.trans_eq (by unfold H; congr 1 <;> ring_nf)
  have hDom (i : ℕ) (hi : i∈L.indices) : ∀ᵐ x ∂weighted ρ, ∀ t,
      L.weight i * F i t x ≤
        (B i).indicator (fun _ => if a x / amplitudeLevel i ∈ Icc (1/4:ℝ) 6 then E x else 0) (t,x) := by
    filter_upwards [pair.2.2.1.2.1] with x hx t
    by_cases hu : (t,x) ∈ U i
    · obtain ⟨hAmp,hBand⟩ := hSupp i hi t x hx hu
      have hA := (le_div_iff₀ (amplitudeLevel_pos i)).mp hAmp.1
      have hM : amplitudeLevel i ≤ 4*a x := by linarith only [hA]
      unfold F
      rw [indicator_of_mem hu,indicator_of_mem (show (t,x) ∈ B i from hBand),if_pos hAmp,hm,mul_one]
      unfold E
      rw [← ENNReal.ofReal_pow (amplitudeLevel_pos i).le]
      exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (amplitudeLevel_pos i).le hM 2).trans_eq (by ring))
    · rw [show F i t x = 0 from indicator_of_notMem hu _,mul_zero]
      exact bot_le
  have h := recovery_weighted_occupation (weighted ρ) L.indices L.weight L.T a F E B
    (fun i _ => hFm i) hE (fun i _ => hBm i) hOcc hDom
  have hEq (i : ℕ) (t : ℝ) : (∫⁻ x,F i t x ∂weighted ρ) =
      (weighted ρ) {x | 0 < η i t x} := by
    have hm : MeasurableSet {x | 0 < η i t x} := (hUm i).preimage (measurable_const.prodMk measurable_id)
    have hf : (fun x => F i t x) = {x | 0 < η i t x}.indicator (fun _ => (1:ℝ≥0∞)) := rfl
    rw [hf,lintegral_indicator_const hm,one_mul]
  simpa only [hEq,E] using h

/-- M:26 bounded absolute charge and quotient cost on the actual larger
cutoff. The denominator is the physical row weight, and only the true
support lower bound is used. All overlap weights remain in brackets. -/
theorem actual_recovery_M26_charge_total
    (L : RecoveryGradientList n ℕ) (hρ : L.ρ = ρ) (hs : L.s = s)
    (Q : ℕ → CommonPhysicalSources hn p pair s ι)
    (a : Amb n → ℝ) (ha : ContDiff ℝ ∞ a)
    (hm : ∀ i, L.weight i = ENNReal.ofReal (amplitudeLevel i)^2)
    (η V : ℕ → ℝ → Amb n → ℝ)
    (hηm : ∀ i, Measurable (Function.uncurry (η i)))
    (hTU : ∀ i∈L.indices, 2*L.T ≤ (Q i).U)
    (hSupp : ∀ i∈L.indices, ∀ t x, ‖x‖ = Real.sqrt n → 0 < η i t x →
      a x / amplitudeLevel i ∈ Icc (1/4:ℝ) 6 ∧
      x ∈ centralBand (1/8) 16 s (Q i).scale t)
    {w₀ B₀ : ℝ} (hw : 0 < w₀) (hB : 0 ≤ B₀)
    (hCut : ∀ i∈L.indices, ∀ t, ∀ᵐ x ∂weighted ρ,
      η i t x ∈ Icc (0:ℝ) 1 ∧
      (0 < η i t x → w₀ ≤ V i t x ∧ |L.b i x| ≤ B₀)) :
    let H := ENNReal.ofReal (8*Real.log 128 + Real.log ((2^52:ℝ)*128)/48)
    recoveryBracket L.indices L.weight L.T (fun i t =>
      ∫⁻ x, ENNReal.ofReal (|L.localRecoveryCharge η i t x| +
        (L.localRecoveryCharge η i t x)^2 / V i t x) ∂weighted ρ) ≤
      ENNReal.ofReal (B₀ + B₀^2/w₀) * ((5:ℝ≥0∞)*H*
        ∫⁻ x, ENNReal.ofReal (16*a x^2) ∂weighted ρ) := by
  intro H
  let C := B₀ + B₀^2/w₀
  let I := fun i t => (weighted ρ) {x | 0 < η i t x}
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  have hI (i : ℕ) (_hi : i∈L.indices) : Measurable (I i) := by
    let U := {z : ℝ×Amb n | 0 < η i z.1 z.2}
    have hU : MeasurableSet U := measurableSet_lt measurable_const (hηm i)
    have hF : Measurable (Function.uncurry (fun (t : ℝ) (x : Amb n) =>
        U.indicator (fun _ => (1:ℝ≥0∞)) (t,x))) := measurable_const.indicator hU
    have h := hF.lintegral_prod_right' (ν := weighted ρ)
    have he (t : ℝ) : (∫⁻ x,U.indicator (fun _ => (1:ℝ≥0∞)) (t,x) ∂weighted ρ) = I i t := by
      have hs : MeasurableSet {x | 0 < η i t x} := hU.preimage (measurable_const.prodMk measurable_id)
      change (∫⁻ x,{x | 0 < η i t x}.indicator (fun _ => (1:ℝ≥0∞)) x ∂weighted ρ) = _
      rw [lintegral_indicator_const hs,one_mul]
    change Measurable (fun t => ∫⁻ x,U.indicator (fun _ => (1:ℝ≥0∞)) (t,x) ∂weighted ρ) at h
    simpa only [he] using h
  have hRow (i : ℕ) (hi : i∈L.indices) (t : ℝ) :
      (∫⁻ x, ENNReal.ofReal (|L.localRecoveryCharge η i t x| +
        (L.localRecoveryCharge η i t x)^2 / V i t x) ∂weighted ρ) ≤
        ENNReal.ofReal C * I i t := by
    have hU : MeasurableSet {x | 0 < η i t x} :=
      (measurableSet_lt measurable_const (hηm i)).preimage (measurable_const.prodMk measurable_id)
    change _ ≤ ENNReal.ofReal C * (weighted ρ) {x | 0 < η i t x}
    rw [← lintegral_indicator_const hU]
    apply lintegral_mono_ae
    filter_upwards [hCut i hi t] with x hCutx
    obtain ⟨hh,hW⟩ := hCutx
    by_cases hp : 0 < η i t x
    · rw [indicator_of_mem hp]
      obtain ⟨hV,hb⟩ := hW hp
      have hG : |L.localRecoveryCharge η i t x| ≤ B₀ := by
        unfold RecoveryGradientList.localRecoveryCharge
        rw [abs_mul,abs_of_nonneg hp.le]
        exact (mul_le_of_le_one_left (abs_nonneg _) hh.2).trans hb
      have hPow := pow_le_pow_left₀ (abs_nonneg _) hG 2
      rw [sq_abs] at hPow
      apply ENNReal.ofReal_le_ofReal
      exact add_le_add hG ((div_le_div_of_nonneg_right hPow (hw.le.trans hV)).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) hw hV))
    · have hz : η i t x = 0 := le_antisymm (le_of_not_gt hp) hh.1
      rw [indicator_of_notMem hp]
      simp [RecoveryGradientList.localRecoveryCharge,hz]
  have h := actual_recovery_M26_support L hρ hs Q a ha hm η hηm hTU hSupp
  change _ ≤ ENNReal.ofReal C * _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h bot_le)
  rw [← recoveryBracket_const_mul L.indices L.weight L.T hI]
  apply recoveryBracket_mono_ae
  intro i hi
  exact ae_of_all _ (hRow i hi)

end YauGap.Recovery
