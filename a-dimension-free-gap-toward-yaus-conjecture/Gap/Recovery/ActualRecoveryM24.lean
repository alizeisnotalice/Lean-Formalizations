module

public import Gap.Recovery.ActualRecoveryOccupation
public import Gap.Recovery.ActualRecoveryList
public import Gap.Geometry.PointwiseRoundBochner

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Moving Selection Endpoint Geometry
open scoped ENNReal ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- The physical M:24 budget for the exact selected normalized responses,
with distinct row centers. The normal charge cost is paid by the one
global |a b| mass and the derivative by the one global gradient energy. -/
theorem actual_recovery_M24
    (L : RecoveryGradientList n ℕ) (hρ : L.ρ=ρ) (hs : L.s=s) (Q : ℕ → CommonPhysicalSources hn p pair s ι)
    (a b : Amb n → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hm : ∀ i, L.weight i=ENNReal.ofReal (amplitudeLevel i)^2)
    (hf : ∀ i,L.f i=(amplitudeLevel i)⁻¹ • a) (hB : ∀ i,L.b i=(amplitudeLevel i)⁻¹ • b)
    (hTU : ∀ i∈L.indices,2*L.T≤(Q i).U) (j : ℤ) :
    let g := fun i t x => Real.log ((Q i).scale t x/s)
    let H := ENNReal.ofReal (8*Real.log 2+Real.log ((2^52:ℝ)*2)/48)
    recoveryBracket L.indices L.weight L.T (fun i t =>
      let J := {x | L.f i x ∈ Icc (1/4:ℝ) 6} ∩ logarithmicDyadicBands (g i t) j
      (∫⁻ x in J,ENNReal.ofReal (s*‖gradS (L.f i) x‖^2) ∂round n)+
      (∫⁻ x in J,ENNReal.ofReal |L.b i x| ∂weighted ρ)) ≤
      (5:ℝ≥0∞)*H*((∫⁻ x,ENNReal.ofReal (s*‖gradS a x‖^2) ∂round n)+
        ∫⁻ x,ENNReal.ofReal (4*|a x*b x|) ∂weighted ρ) := by
  intro g H
  let hs₀ : 0 < s := hs ▸ L.scale_pos
  let B i := {z : ℝ × Amb n | z.2 ∈ logarithmicDyadicBands (g i z.1) j}
  let U i := {z : ℝ × Amb n | L.f i z.2 ∈ Icc (1/4:ℝ) 6} ∩ B i
  let F i t x := (U i).indicator (fun z => ENNReal.ofReal (s*‖gradS (L.f i) z.2‖^2)) (t,x)
  let G i t x := (U i).indicator (fun z => ENNReal.ofReal |L.b i z.2|) (t,x)
  let E x := ENNReal.ofReal (s*‖gradS a x‖^2)
  let E' x := ENNReal.ofReal (4*|a x*b x|)
  have hBm (i : ℕ) : MeasurableSet (B i) := by
    have hMeas : Measurable (fun z : ℝ × Amb n => g i z.1 z.2) :=
      Real.measurable_log.comp (((Q i).scale_joint_measurable hs₀.le).div_const s)
    exact logarithmicDyadicBands_measurable hMeas j
  have hUm (i : ℕ) : MeasurableSet (U i) :=
    (measurableSet_Icc.preimage ((L.f_smooth i).continuous.measurable.comp measurable_snd)).inter (hBm i)
  have hFm (i : ℕ) : Measurable (Function.uncurry (F i)) :=
    (((contDiff_gradS (L.f_smooth i)).continuous.norm.measurable.comp measurable_snd).pow_const
      (2:ℕ)).const_mul s |>.ennreal_ofReal |>.indicator (hUm i)
  have hGm (i : ℕ) : Measurable (Function.uncurry (G i)) :=
    (continuous_abs.measurable.comp ((L.b_continuous i).measurable.comp measurable_snd)).ennreal_ofReal.indicator (hUm i)
  have hE : Measurable E := (((contDiff_gradS ha).continuous.norm.measurable.pow_const (2:ℕ)).const_mul s).ennreal_ofReal
  have hE' : Measurable E' := ((continuous_abs.measurable.comp
    (ha.continuous.measurable.mul hb.continuous.measurable)).const_mul 4).ennreal_ofReal
  have hOcc : ∀ x,‖x‖=Real.sqrt n → ∀ i∈L.indices,
      logTime L.T {t | (t,x)∈B i} ≤ H := by
    intro x hx i hi
    exact recovery_common_dyadic_occupation (Q i) hs₀ (hTU i hi) hx j
  have hmg (i : ℕ) (t : ℝ) (x : Amb n) : L.weight i*F i t x ≤
      (B i).indicator (fun _ => if a x/amplitudeLevel i ∈ Icc (1/4:ℝ) 6 then E x else 0) (t,x) := by
    have hA : L.f i x=a x/amplitudeLevel i := by rw [hf]; simp [div_eq_mul_inv,mul_comm]
    by_cases hU : (t,x)∈U i
    · obtain ⟨hAmp,hBi⟩ := hU
      change L.f i x ∈ Icc (1/4:ℝ) 6 at hAmp
      rw [hA] at hAmp
      unfold F
      have hU : (t,x)∈U i := ⟨by change L.f i x ∈ Icc (1/4:ℝ) 6; rw [hA]; exact hAmp,hBi⟩
      rw [indicator_of_mem hU,indicator_of_mem hBi,if_pos hAmp,hm,hf,gradS_const_smul,norm_smul,
        Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (amplitudeLevel_pos i).le),
        ← ENNReal.ofReal_pow (amplitudeLevel_pos i).le,
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      change ENNReal.ofReal _ ≤ ENNReal.ofReal (s*‖gradS a x‖^2)
      apply ENNReal.ofReal_le_ofReal
      simp only [mul_pow]
      field_simp [(amplitudeLevel_pos i).ne'] <;> exact le_rfl
    · have hZ : F i t x=0 := indicator_of_notMem hU _
      rw [hZ,mul_zero]; exact bot_le
  have hmG (i : ℕ) (t : ℝ) (x : Amb n) : L.weight i*G i t x ≤
      (B i).indicator (fun _ => if a x/amplitudeLevel i ∈ Icc (1/4:ℝ) 6 then E' x else 0) (t,x) := by
    have hA : L.f i x=a x/amplitudeLevel i := by rw [hf]; simp [div_eq_mul_inv,mul_comm]
    by_cases hU : (t,x)∈U i
    · obtain ⟨hAmp,hBi⟩ := hU
      change L.f i x ∈ Icc (1/4:ℝ) 6 at hAmp
      rw [hA] at hAmp
      have hA' := (le_div_iff₀ (amplitudeLevel_pos i)).mp hAmp.1
      have hPos : 0 ≤ a x := by linarith only [hA',amplitudeLevel_pos i]
      have hM : amplitudeLevel i≤4*a x := by linarith only [hA']
      unfold G
      have hU : (t,x)∈U i := ⟨by change L.f i x ∈ Icc (1/4:ℝ) 6; rw [hA]; exact hAmp,hBi⟩
      rw [indicator_of_mem hU,indicator_of_mem hBi,if_pos hAmp,hm,hB,Pi.smul_apply,smul_eq_mul,
        abs_mul,abs_of_nonneg (inv_nonneg.mpr (amplitudeLevel_pos i).le),← ENNReal.ofReal_pow (amplitudeLevel_pos i).le,
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      change ENNReal.ofReal _ ≤ ENNReal.ofReal (4*|a x*b x|)
      apply ENNReal.ofReal_le_ofReal
      rw [abs_mul,abs_of_nonneg hPos]
      have hEq : (amplitudeLevel i)^2*((amplitudeLevel i)⁻¹*|b x|)=amplitudeLevel i*|b x| := by
        field_simp [(amplitudeLevel_pos i).ne']
      rw [hEq]
      exact (mul_le_mul_of_nonneg_right hM (abs_nonneg (b x))).trans_eq (by ring)
    · have hZ : G i t x=0 := indicator_of_notMem hU _
      rw [hZ,mul_zero]; exact bot_le
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  have h₁ := recovery_weighted_occupation (round n) L.indices L.weight L.T a F E B
    (fun i _ => hFm i) hE (fun i _ => hBm i) ((round_support n).mono hOcc)
    (fun i _ => ae_of_all _ fun x t => hmg i t x)
  have h₂ := recovery_weighted_occupation (weighted ρ) L.indices L.weight L.T a G E' B
    (fun i _ => hGm i) hE' (fun i _ => hBm i) (pair.2.2.1.2.1.mono hOcc)
    (fun i _ => ae_of_all _ fun x t => hmG i t x)
  have hEqF (i : ℕ) (t : ℝ) : (∫⁻ x,F i t x ∂round n) =
      ∫⁻ x in {x | L.f i x ∈ Icc (1/4:ℝ) 6} ∩ logarithmicDyadicBands (g i t) j,
        ENNReal.ofReal (s*‖gradS (L.f i) x‖^2) ∂round n := by
    have hSet : MeasurableSet ({x | L.f i x ∈ Icc (1/4:ℝ) 6} ∩ logarithmicDyadicBands (g i t) j) :=
      (hUm i).preimage (measurable_const.prodMk measurable_id)
    rw [← lintegral_indicator hSet]
    rfl
  have hEqG (i : ℕ) (t : ℝ) : (∫⁻ x,G i t x ∂weighted ρ) =
      ∫⁻ x in {x | L.f i x ∈ Icc (1/4:ℝ) 6} ∩ logarithmicDyadicBands (g i t) j,
        ENNReal.ofReal |L.b i x| ∂weighted ρ := by
    have hSet : MeasurableSet ({x | L.f i x ∈ Icc (1/4:ℝ) 6} ∩ logarithmicDyadicBands (g i t) j) :=
      (hUm i).preimage (measurable_const.prodMk measurable_id)
    rw [← lintegral_indicator hSet]
    rfl
  simp_rw [← hEqF,← hEqG]
  have hMF (i : ℕ) : Measurable (fun t => ∫⁻ x,F i t x ∂round n) := (hFm i).lintegral_prod_right'
  rw [recoveryBracket_add L.indices L.weight L.T (F := fun i t => ∫⁻ x,F i t x ∂round n)
    (G := fun i t => ∫⁻ x,G i t x ∂weighted ρ) (fun i _ => hMF i),mul_add]
  exact add_le_add h₁ h₂

end YauGap.Recovery
