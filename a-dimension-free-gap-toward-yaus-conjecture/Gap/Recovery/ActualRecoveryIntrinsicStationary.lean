module

public import Gap.Recovery.ActualRecoveryIntrinsicJet

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem actual_recovery_intrinsic_scaled_stationary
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
        ENNReal.ofReal ⟪A x ((amplitudeLevel i)⁻¹ • v x),(amplitudeLevel i)⁻¹ • v x⟫_ℝ ∂weighted ρ) ≤
      (5:ℝ≥0∞)*H*∫⁻ x, ENNReal.ofReal ⟪A x (v x),v x⟫_ℝ ∂weighted ρ := by
  intro H
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  let B i := {z : ℝ×Amb n | z.2 ∈ centralBand (1/8) 16 s (Q i).scale z.1}
  let U i := {z : ℝ×Amb n | 0 < η i z.1 z.2}
  let F i t x := (U i).indicator (fun z =>
    ENNReal.ofReal ⟪A z.2 ((amplitudeLevel i)⁻¹ • v z.2),(amplitudeLevel i)⁻¹ • v z.2⟫_ℝ) (t,x)
  let E x := ENNReal.ofReal ⟪A x (v x),v x⟫_ℝ
  have hBm (i : ℕ) : MeasurableSet (B i) := measurableSet_Icc.preimage ((Q i).scale_joint_measurable hs.le)
  have hUm (i : ℕ) : MeasurableSet (U i) := measurableSet_lt measurable_const (hηm i)
  have hA : Measurable A := pair.2.1.continuous.measurable
  have hMeas (z : Amb n → Amb n) (hz : Measurable z) : Measurable (fun x => ⟪A x (z x),z x⟫_ℝ) :=
    (((continuous_fst.clm_apply continuous_snd : Continuous (fun p : End n×Amb n => p.1 p.2)).measurable.comp (hA.prodMk hz))).inner hz
  have hFm (i : ℕ) : Measurable (Function.uncurry (F i)) :=
    ((hMeas _ (hv.const_smul ((amplitudeLevel i)⁻¹))).ennreal_ofReal.comp measurable_snd).indicator (hUm i)
  have hE : Measurable E := (hMeas v hv).ennreal_ofReal
  have hOcc : ∀ᵐ x ∂weighted ρ, ∀ i∈I, logTime T {t | (t,x) ∈ B i} ≤ H := by
    filter_upwards [pair.2.2.1.2.1] with x hx i hi
    have h := recovery_common_band_occupation (Q i) hs (c := 1/8) (C := 16)
      (by norm_num) (by norm_num) (hTU i hi) hx
    exact h.trans_eq (by unfold H; congr 1 <;> ring_nf)
  have hDom (i : ℕ) (hi : i∈I) : ∀ᵐ x ∂weighted ρ, ∀ t,
      ENNReal.ofReal (amplitudeLevel i)^2 * F i t x ≤
        (B i).indicator (fun _ => if a x / amplitudeLevel i ∈ Icc (1/4:ℝ) 6 then E x else 0) (t,x) := by
    filter_upwards [pair.2.2.1.2.1] with x hx t
    by_cases hu : (t,x) ∈ U i
    · obtain ⟨hAmp,hBand⟩ := hSupp i hi t x hx hu
      unfold F
      rw [indicator_of_mem hu,indicator_of_mem (show (t,x) ∈ B i from hBand),if_pos hAmp,map_smul,real_inner_smul_left,real_inner_smul_right,
        ← ENNReal.ofReal_pow (amplitudeLevel_pos i).le,← ENNReal.ofReal_mul (sq_nonneg _)]
      unfold E
      apply ENNReal.ofReal_le_ofReal
      field_simp [(amplitudeLevel_pos i).ne'] <;> exact le_rfl
    · rw [show F i t x = 0 from indicator_of_notMem hu _,mul_zero]
      exact bot_le
  have h := recovery_weighted_occupation (weighted ρ) I (fun i => ENNReal.ofReal (amplitudeLevel i)^2) T a F E B
    (fun i _ => hFm i) hE (fun i _ => hBm i) hOcc hDom
  have hEq (i : ℕ) (t : ℝ) : (∫⁻ x,F i t x ∂weighted ρ) =
      ∫⁻ x in {x | 0 < η i t x}, ENNReal.ofReal ⟪A x ((amplitudeLevel i)⁻¹ • v x),(amplitudeLevel i)⁻¹ • v x⟫_ℝ ∂weighted ρ := by
    have hm : MeasurableSet {x | 0 < η i t x} := (hUm i).preimage (measurable_const.prodMk measurable_id)
    rw [← lintegral_indicator hm]
    rfl
  simpa only [hEq,E] using h


theorem actual_recovery_weighted_row_stationary (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0<s) (hTU : 2*T≤Q.U) (E : Amb n → ℝ≥0∞) (hE : Measurable E) :
    (∫⁻ t,∫⁻ x in centralBand (1/8) 16 s Q.scale t,E x ∂weighted ρ ∂logTime T) ≤
      ENNReal.ofReal (8*Real.log 128+Real.log ((2^52:ℝ)*128)/48)*∫⁻ x,E x ∂weighted ρ := by
  let B := {z : ℝ×Amb n | z.2∈centralBand (1/8) 16 s Q.scale z.1}
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  let _ : SigmaFinite (logTime T) := by unfold logTime; infer_instance
  have hB : MeasurableSet B := measurableSet_Icc.preimage (Q.scale_joint_measurable hs.le)
  let F (t : ℝ) (x : Amb n) := B.indicator (fun z=>E z.2) (t,x)
  have hF : Measurable (Function.uncurry F) := (hE.comp measurable_snd).indicator hB
  have hEq (t : ℝ) : (∫⁻x in centralBand (1/8) 16 s Q.scale t,E x ∂weighted ρ)=
    ∫⁻ x,F t x ∂weighted ρ := by
    have hSlice := Transport.band_measurable Q hs.le (1/8) 16 t
    rw [← lintegral_indicator hSlice]
    rfl
  simp only [hEq]
  rw [lintegral_lintegral_swap hF.aemeasurable,← lintegral_const_mul _ hE]
  apply lintegral_mono_ae
  filter_upwards [pair.2.2.1.2.1] with x hx
  have hSlice : MeasurableSet {t | (t,x)∈B} := hB.preimage (measurable_id.prodMk measurable_const)
  have hEq' : (fun t => F t x) = {t | (t,x)∈B}.indicator (fun _=>E x) := by
    funext t
    rfl
  rw [hEq',lintegral_indicator_const hSlice]
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ bot_le
  have h := recovery_common_band_occupation Q hs (c:=1/8) (C:=16)
    (by norm_num) (by norm_num) hTU hx
  exact h.trans_eq (by congr 1 <;> ring_nf)


theorem actual_recovery_intrinsic_row_stationary
    (Q : ℕ → CommonPhysicalSources hn p pair s ι) (hs : 0<s)
    (I : Finset ℕ) (m : ℕ → ℝ≥0∞)
    (η : ℕ → ℝ → Amb n → ℝ) (hηm : ∀ i, Measurable (Function.uncurry (η i)))
    (hTU : ∀ i∈I, 2*T≤(Q i).U)
    (hSupp : ∀ i∈I, ∀ t x, ‖x‖ = Real.sqrt n → 0 < η i t x →
      x ∈ centralBand (1/8) 16 s (Q i).scale t)
    (v : ℕ → Amb n → Amb n) (hv : ∀ i, Measurable (v i)) :
    let H := ENNReal.ofReal (8*Real.log 128 + Real.log ((2^52:ℝ)*128)/48)
    recoveryBracket I m T (fun i t => ∫⁻ x in {x | 0 < η i t x},
      ENNReal.ofReal ⟪A x (v i x),v i x⟫_ℝ ∂weighted ρ) ≤
      H*(∑ i∈I,m i*∫⁻ x, ENNReal.ofReal ⟪A x (v i x),v i x⟫_ℝ ∂weighted ρ) := by
  intro H
  unfold recoveryBracket
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_assoc, mul_comm H (m i),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ bot_le
  let E x := ENNReal.ofReal ⟪A x (v i x),v i x⟫_ℝ
  have hE : Measurable E := ((((continuous_fst.clm_apply continuous_snd : Continuous (fun p : End n×Amb n => p.1 p.2)).measurable.comp (pair.2.1.continuous.measurable.prodMk (hv i)))).inner (hv i)).ennreal_ofReal
  refine (lintegral_mono fun t => ?_).trans (actual_recovery_weighted_row_stationary (Q i) hs (hTU i hi) E hE)
  have hU : MeasurableSet {x | 0<η i t x} :=
    (measurableSet_lt measurable_const (hηm i)).preimage (measurable_const.prodMk measurable_id)
  have hBand := Transport.band_measurable (Q i) hs.le (1/8) 16 t
  change (∫⁻ x in {x | 0 < η i t x}, E x ∂weighted ρ) ≤
    ∫⁻ x in centralBand (1/8) 16 s (Q i).scale t, E x ∂weighted ρ
  rw [← lintegral_indicator hU,← lintegral_indicator hBand]
  apply lintegral_mono_ae
  filter_upwards [pair.2.2.1.2.1] with x hx
  by_cases hu : 0<η i t x
  · rw [indicator_of_mem hu,indicator_of_mem (hSupp i hi t x hx hu)]
  · rw [indicator_of_notMem hu]
    exact bot_le


end YauGap.Recovery
