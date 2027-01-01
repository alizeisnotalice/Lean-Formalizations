module

public import Gap.Recovery.ActualRecoveryM26
public import Gap.Recovery.ActualRecoveryOccupation

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection
open scoped ENNReal ContDiff Topology
variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- The full physical M:26 signed error comes from one global difference
between the selected responses. The weight cancellation is exact; no
uniform smallness of rowwise charges is imposed. -/
theorem actual_recovery_M26_overlap
    (L : RecoveryGradientList n ℕ) (hρ : L.ρ=ρ) (hs : L.s=s)
    (Q : ℕ → CommonPhysicalSources hn p pair s ι)
    (a b : Amb n → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hm : ∀ i,L.weight i=ENNReal.ofReal (amplitudeLevel i)^2)
    (hf : ∀ i,L.f i=(amplitudeLevel i)⁻¹ • a) (hB : ∀ i,L.b i=(amplitudeLevel i)⁻¹ • b)
    (η : ℕ → ℝ → Amb n → ℝ) (hηm : ∀ i,Measurable (Function.uncurry (η i)))
    (hη : ∀ i t x,‖x‖=Real.sqrt n → η i t x∈Icc (0:ℝ) 1)
    (hTU : ∀ i∈L.indices,2*L.T≤(Q i).U)
    (hSupp : ∀ i∈L.indices,∀ t x,‖x‖=Real.sqrt n → 0<η i t x →
      a x/amplitudeLevel i∈Icc (1/4:ℝ) 6 ∧ x∈centralBand (1/8) 16 s (Q i).scale t) :
    let H := ENNReal.ofReal (8*Real.log 128+Real.log ((2^52:ℝ)*128)/48)
    recoveryBracket L.indices L.weight L.T (fun i t => (L.localRecoveryError η i t) univ) ≤
      (5:ℝ≥0∞)*H*∫⁻ x,ENNReal.ofReal (4 * |a x| * |b x - a x|) ∂weighted ρ := by
  intro H
  let hs₀ : 0<s := hs ▸ L.scale_pos
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  let B i := {z : ℝ×Amb n | z.2∈centralBand (1/8) 16 s (Q i).scale z.1}
  let F i t x := ENNReal.ofReal (η i t x * |L.b i x - L.f i x|)
  let E x := ENNReal.ofReal (4 * |a x| * |b x - a x|)
  have hBm (i : ℕ) : MeasurableSet (B i) := measurableSet_Icc.preimage ((Q i).scale_joint_measurable hs₀.le)
  have hFm (i : ℕ) : Measurable (Function.uncurry (F i)) :=
    ((hηm i).mul (continuous_abs.measurable.comp
      (((L.b_continuous i).measurable.comp measurable_snd).sub
        (((L.f_smooth i).continuous.measurable).comp measurable_snd)))).ennreal_ofReal
  have hE : Measurable E := (((ha.continuous.abs.measurable).const_mul 4).mul
    (hb.continuous.sub ha.continuous).abs.measurable).ennreal_ofReal
  have hOcc : ∀ᵐ x ∂weighted ρ,∀ i∈L.indices,logTime L.T {t | (t,x)∈B i}≤H := by
    filter_upwards [pair.2.2.1.2.1] with x hx i hi
    have h := recovery_common_band_occupation (Q i) hs₀ (c := 1/8) (C := 16) (by norm_num) (by norm_num)
      (hTU i hi) hx
    exact h.trans_eq (by unfold H; congr 1 <;> ring_nf)
  have hDom (i : ℕ) (hi : i∈L.indices) : ∀ᵐ x ∂weighted ρ,∀ t,L.weight i*F i t x≤
      (B i).indicator (fun _ => if a x/amplitudeLevel i ∈ Icc (1/4:ℝ) 6 then E x else 0) (t,x) := by
    filter_upwards [pair.2.2.1.2.1] with x hx t
    by_cases hPos : 0<η i t x
    · obtain ⟨hAmp,hBand⟩ := hSupp i hi t x hx hPos
      have hA' := (le_div_iff₀ (amplitudeLevel_pos i)).mp hAmp.1
      have hPosA : 0≤a x := by linarith only [hA',amplitudeLevel_pos i]
      have hM : amplitudeLevel i≤4*a x := by linarith only [hA']
      rw [indicator_of_mem (show (t,x)∈B i from hBand),if_pos hAmp,hm]
      unfold F E
      rw [hf,hB,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub,abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (amplitudeLevel_pos i).le),← ENNReal.ofReal_pow (amplitudeLevel_pos i).le,
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      rw [abs_of_nonneg hPosA]
      have hEq : (amplitudeLevel i)^2*(η i t x*((amplitudeLevel i)⁻¹ * |b x - a x|)) =
          amplitudeLevel i * η i t x * |b x - a x| := by field_simp [(amplitudeLevel_pos i).ne']
      rw [hEq]
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (amplitudeLevel_pos i).le (hη i t x hx).2).trans hM) (abs_nonneg _)
    · have hz : η i t x=0 := le_antisymm (le_of_not_gt hPos) (hη i t x hx).1
      simp [F,hz]
  have h := recovery_weighted_occupation (weighted ρ) L.indices L.weight L.T a F E B
    (fun i _ => hFm i) hE (fun i _ => hBm i) hOcc hDom
  simpa only [F,E,RecoveryGradientList.localRecoveryError,hρ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] using h

end YauGap.Recovery
