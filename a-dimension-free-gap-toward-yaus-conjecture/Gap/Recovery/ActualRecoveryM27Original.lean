module

public import Gap.Recovery.ActualRecoveryOccupation
public import Gap.Recovery.ActualRecoveryList
public import Gap.Moving.SmoothGraph

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Selection Endpoint Moving
open scoped ENNReal ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- Corrected Hessian squared energy of the exact two scaled responses. -/
theorem recovery_corrected_scale {a b : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) (c : ℝ) (x : Amb n) :
    hsSq (correctedTensor ρ A s (c • a) (c • b) x)=c^2*hsSq (correctedTensor ρ A s a b x) := by
  have he : correctedTensor ρ A s (c • a) (c • b) x = c • correctedTensor ρ A s a b x := by
    unfold correctedTensor
    rw [hessS_smul c ha,Pi.smul_apply,Pi.smul_apply,smul_add,smul_smul,smul_smul,smul_smul]
    congr 1 <;> (first | ring | simp only [mul_comm,mul_left_comm,mul_assoc])
  rw [he,hsSq_smul]

/-- First M:27 cost, from the same selected corrected Hessian and actual
nested support, using the simultaneous amplitude/central-band occupation
bound. The coefficient is independent of the retained list. -/
theorem actual_recovery_M27_original
    (L : RecoveryGradientList n ℕ) (hρ : L.ρ=ρ) (hs : L.s=s)
    (Q : ℕ → CommonPhysicalSources hn p pair s ι)
    (a b : Amb n → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hm : ∀ i,L.weight i=ENNReal.ofReal (amplitudeLevel i)^2)
    (hf : ∀ i,L.f i=(amplitudeLevel i)⁻¹ • a) (hB : ∀ i,L.b i=(amplitudeLevel i)⁻¹ • b)
    (β : ℕ → ℝ → Amb n → ℝ) (hβm : ∀ i,Measurable (Function.uncurry (β i)))
    (hTU : ∀ i∈L.indices,2*L.T≤(Q i).U)
    (hSupp : ∀ i∈L.indices,∀ t x,‖x‖=Real.sqrt n → 0<β i t x →
      a x/amplitudeLevel i∈Icc (1/4:ℝ) 6 ∧ x∈centralBand (1/8) 16 s (Q i).scale t) :
    let H := ENNReal.ofReal (8*Real.log 128+Real.log ((2^52:ℝ)*128)/48)
    recoveryBracket L.indices L.weight L.T (fun i t => ENNReal.ofReal (L.detectorOriginal A β (i,t,0,()))) ≤
      (5:ℝ≥0∞)*H*∫⁻ x, ENNReal.ofReal (s⁻¹*hsSq (correctedTensor ρ A s a b x)) ∂round n := by
  intro H
  have hs₀ : 0 < s := hs ▸ L.scale_pos
  let B i := {z : ℝ × Amb n | z.2∈centralBand (1/8) 16 s (Q i).scale z.1}
  let U i := {z : ℝ × Amb n | 0<β i z.1 z.2}
  let F i t x := (U i).indicator (fun z => ENNReal.ofReal
    (s⁻¹*hsSq (correctedTensor ρ A s (L.f i) (L.b i) z.2))) (t,x)
  let E x := ENNReal.ofReal (s⁻¹*hsSq (correctedTensor ρ A s a b x))
  have hBm (i : ℕ) : MeasurableSet (B i) :=
    measurableSet_Icc.preimage ((Q i).scale_joint_measurable hs₀.le)
  have hUm (i : ℕ) : MeasurableSet (U i) := measurableSet_lt measurable_const (hβm i)
  have hSmooth (i : ℕ) : Continuous (correctedTensor ρ A s (L.f i) (L.b i)) := by
    have hH : Continuous (hessS (L.f i)) := (contDiff_covD (contDiff_gradS (L.f_smooth i))).continuous
    have hC : Continuous (complement A) := (contDiff_proj.sub pair.2.1).continuous
    exact ((continuous_const : Continuous (fun _ : Amb n => s)).smul hH).add
      ((pair.1.continuous.mul (L.b_continuous i)).smul hC)
  have hSm : Continuous (correctedTensor ρ A s a b) := by
    have hH : Continuous (hessS a) := (contDiff_covD (contDiff_gradS ha)).continuous
    have hC : Continuous (complement A) := (contDiff_proj.sub pair.2.1).continuous
    exact ((continuous_const : Continuous (fun _ : Amb n => s)).smul hH).add
      ((pair.1.continuous.mul hb.continuous).smul hC)
  have hFm (i : ℕ) : Measurable (Function.uncurry (F i)) :=
    ((continuous_hsSq.measurable.comp ((hSmooth i).measurable.comp measurable_snd)).const_mul
      s⁻¹).ennreal_ofReal.indicator (hUm i)
  have hE : Measurable E :=
    ((continuous_hsSq.measurable.comp hSm.measurable).const_mul s⁻¹).ennreal_ofReal
  have hOcc : ∀ᵐ x ∂round n,∀ i∈L.indices,logTime L.T {t | (t,x)∈B i}≤H := by
    filter_upwards [round_support n] with x hx i hi
    have h := recovery_common_band_occupation (Q i) hs₀ (c := 1/8) (C := 16) (by norm_num) (by norm_num)
      (hTU i hi) hx
    change logTime L.T {t | x ∈ centralBand (1/8) 16 s (Q i).scale t} ≤ _
    exact h.trans_eq (by unfold H; congr 1 <;> ring_nf)
  have hDom (i : ℕ) (hi : i∈L.indices) : ∀ᵐ x ∂round n,∀ t, L.weight i*F i t x ≤
      (B i).indicator (fun _ => if a x/amplitudeLevel i ∈ Icc (1/4:ℝ) 6 then E x else 0) (t,x) := by
    filter_upwards [round_support n] with x hx t
    by_cases hu : (t,x)∈U i
    · obtain ⟨hAmp,hBand⟩ := hSupp i hi t x hx hu
      unfold F
      rw [indicator_of_mem hu,indicator_of_mem (show (t,x)∈B i from hBand),if_pos hAmp,hm,hf,hB,
        recovery_corrected_scale ha,← ENNReal.ofReal_pow (amplitudeLevel_pos i).le,← ENNReal.ofReal_mul (sq_nonneg _)]
      change ENNReal.ofReal _ ≤ ENNReal.ofReal (s⁻¹*hsSq (correctedTensor ρ A s a b x))
      apply ENNReal.ofReal_le_ofReal
      field_simp [(amplitudeLevel_pos i).ne'] <;> exact le_rfl
    · rw [show F i t x=0 from indicator_of_notMem hu _,mul_zero]
      exact bot_le
  have hOccBound := recovery_weighted_occupation (round n) L.indices L.weight L.T a F E B
    (fun i _ => hFm i) hE (fun i _ => hBm i) hOcc hDom
  have hRow (i : ℕ) (t : ℝ) : ENNReal.ofReal (L.detectorOriginal A β (i,t,0,())) =
      ∫⁻ x,F i t x ∂round n := by
    have hSet : MeasurableSet {x | 0<β i t x} := (hUm i).preimage (measurable_const.prodMk measurable_id)
    unfold RecoveryGradientList.detectorOriginal
    rw [hρ,hs,← integral_const_mul,ofReal_integral_eq_lintegral_ofReal]
    · rw [← lintegral_indicator hSet]
      rfl
    · exact ((round_integrable_of_continuous (continuous_hsSq.comp (hSmooth i))).const_mul _).integrableOn
    · exact ae_of_all _ fun _ => mul_nonneg (inv_nonneg.mpr hs₀.le) (sq_nonneg _)
  simpa only [hRow] using hOccBound

end YauGap.Recovery
