module

public import Gap.Recovery.ActualRecoveryM25Area
public import Gap.Recovery.ActualRecoveryM26RetainedAssembly

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection
open scoped ENNReal ContDiff Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- The actual bracket cost of any stationary physical gradient divided
by the original amplitude. A single positive amplitude and central-band
overlap bound pays the entire finite list. -/
theorem actual_recovery_M25_scaled_stationary
    (Q : ℕ → CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) (I : Finset ℕ) (a : Amb n → ℝ)
    (η : ℕ → ℝ → Amb n → ℝ) (hηm : ∀ i, Measurable (Function.uncurry (η i)))
    (hTU : ∀ i∈I, 2*T ≤ (Q i).U)
    (hSupp : ∀ i∈I, ∀ t x, ‖x‖ = Real.sqrt n → 0 < η i t x →
      a x / amplitudeLevel i ∈ Icc (1/4:ℝ) 6 ∧
      x ∈ centralBand (1/8) 16 s (Q i).scale t)
    (v : Amb n → Amb n) (hv : Measurable v) :
    let H := ENNReal.ofReal (8*Real.log 128 + Real.log ((2^52:ℝ)*128)/48)
    recoveryBracket I (fun i => ENNReal.ofReal (amplitudeLevel i)^2) T
      (fun i t => ∫⁻ x in {x | 0 < η i t x},
        ENNReal.ofReal (s*‖(amplitudeLevel i)⁻¹ • v x‖^2) ∂round n) ≤
      (5:ℝ≥0∞)*H*∫⁻ x, ENNReal.ofReal (s*‖v x‖^2) ∂round n := by
  intro H
  let B i := {z : ℝ×Amb n | z.2 ∈ centralBand (1/8) 16 s (Q i).scale z.1}
  let U i := {z : ℝ×Amb n | 0 < η i z.1 z.2}
  let F i t x := (U i).indicator (fun z =>
    ENNReal.ofReal (s*‖(amplitudeLevel i)⁻¹ • v z.2‖^2)) (t,x)
  let E x := ENNReal.ofReal (s*‖v x‖^2)
  have hBm (i : ℕ) : MeasurableSet (B i) := measurableSet_Icc.preimage ((Q i).scale_joint_measurable hs.le)
  have hUm (i : ℕ) : MeasurableSet (U i) := measurableSet_lt measurable_const (hηm i)
  have hFm (i : ℕ) : Measurable (Function.uncurry (F i)) :=
    ((((hv.comp measurable_snd).const_smul ((amplitudeLevel i)⁻¹)).norm.pow_const (2:ℕ)).const_mul
      s).ennreal_ofReal.indicator (hUm i)
  have hE : Measurable E := ((hv.norm.pow_const (2:ℕ)).const_mul s).ennreal_ofReal
  have hOcc : ∀ᵐ x ∂round n, ∀ i∈I, logTime T {t | (t,x) ∈ B i} ≤ H := by
    filter_upwards [round_support n] with x hx i hi
    have h := recovery_common_band_occupation (Q i) hs (c := 1/8) (C := 16)
      (by norm_num) (by norm_num) (hTU i hi) hx
    exact h.trans_eq (by unfold H; congr 1 <;> ring_nf)
  have hDom (i : ℕ) (hi : i∈I) : ∀ᵐ x ∂round n, ∀ t,
      ENNReal.ofReal (amplitudeLevel i)^2 * F i t x ≤
        (B i).indicator (fun _ => if a x / amplitudeLevel i ∈ Icc (1/4:ℝ) 6 then E x else 0) (t,x) := by
    filter_upwards [round_support n] with x hx t
    by_cases hu : (t,x) ∈ U i
    · obtain ⟨hAmp,hBand⟩ := hSupp i hi t x hx hu
      unfold F
      rw [indicator_of_mem hu,indicator_of_mem (show (t,x) ∈ B i from hBand),if_pos hAmp,norm_smul,
        Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (amplitudeLevel_pos i).le),
        ← ENNReal.ofReal_pow (amplitudeLevel_pos i).le,← ENNReal.ofReal_mul (sq_nonneg _)]
      unfold E
      apply ENNReal.ofReal_le_ofReal
      simp only [mul_pow]
      field_simp [(amplitudeLevel_pos i).ne'] <;> exact le_rfl
    · rw [show F i t x = 0 from indicator_of_notMem hu _,mul_zero]
      exact bot_le
  have h := recovery_weighted_occupation (round n) I (fun i => ENNReal.ofReal (amplitudeLevel i)^2) T a F E B
    (fun i _ => hFm i) hE (fun i _ => hBm i) hOcc hDom
  have hEq (i : ℕ) (t : ℝ) : (∫⁻ x,F i t x ∂round n) =
      ∫⁻ x in {x | 0 < η i t x}, ENNReal.ofReal (s*‖(amplitudeLevel i)⁻¹ • v x‖^2) ∂round n := by
    have hm : MeasurableSet {x | 0 < η i t x} := (hUm i).preimage (measurable_const.prodMk measurable_id)
    rw [← lintegral_indicator hm]
    rfl
  simpa only [hEq,E] using h

/-- Fixed-order stationary obstacle/base-marker costs: the pointwise
central-band time-length theorem pays each row's actual volume gradient.
No dyadic multiplicity is needed because the row norms are retained in
their original weighted sum. -/
theorem actual_recovery_M25_row_stationary
    (Q : ℕ → CommonPhysicalSources hn p pair s ι) (hs : 0<s)
    (I : Finset ℕ) (m : ℕ → ℝ≥0∞)
    (η : ℕ → ℝ → Amb n → ℝ) (hηm : ∀ i, Measurable (Function.uncurry (η i)))
    (hTU : ∀ i∈I, 2*T≤(Q i).U)
    (hSupp : ∀ i∈I, ∀ t x, ‖x‖ = Real.sqrt n → 0 < η i t x →
      x ∈ centralBand (1/8) 16 s (Q i).scale t)
    (v : ℕ → Amb n → Amb n) (hv : ∀ i, Measurable (v i)) :
    let H := ENNReal.ofReal (8*Real.log 128 + Real.log ((2^52:ℝ)*128)/48)
    recoveryBracket I m T (fun i t => ∫⁻ x in {x | 0 < η i t x},
      ENNReal.ofReal (s*‖v i x‖^2) ∂round n) ≤
      H*(∑ i∈I,m i*∫⁻ x, ENNReal.ofReal (s*‖v i x‖^2) ∂round n) := by
  intro H
  unfold recoveryBracket
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_assoc, mul_comm H (m i),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ bot_le
  let E x := ENNReal.ofReal (s*‖v i x‖^2)
  have hE : Measurable E := (((hv i).norm.pow_const (2:ℕ)).const_mul s).ennreal_ofReal
  refine (lintegral_mono fun t => ?_).trans (actual_recovery_row_stationary (Q i) hs (hTU i hi) E hE)
  have hU : MeasurableSet {x | 0<η i t x} :=
    (measurableSet_lt measurable_const (hηm i)).preimage (measurable_const.prodMk measurable_id)
  have hBand := Transport.band_measurable (Q i) hs.le (1/8) 16 t
  change (∫⁻ x in {x | 0 < η i t x}, E x ∂round n) ≤
    ∫⁻ x in centralBand (1/8) 16 s (Q i).scale t, E x ∂round n
  rw [← lintegral_indicator hU,← lintegral_indicator hBand]
  apply lintegral_mono_ae
  filter_upwards [round_support n] with x hx
  by_cases hu : 0<η i t x
  · rw [indicator_of_mem hu,indicator_of_mem (hSupp i hi t x hx hu)]
  · rw [indicator_of_notMem hu]
    exact bot_le

end YauGap.Recovery
