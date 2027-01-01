module

public import Gap.Selection.AmplitudeAverage
public import Gap.Selection.PhysicalMajorant
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff BigOperators Topology ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem majorantLaw_ac_round (ρ w : Amb n → ℝ) :
    majorantLaw ρ w ≪ round n :=
  (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous _ _)

theorem smooth_cutoff_tail_estimate :
    ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ (ρ : Amb n → ℝ) (A : Amb n → End n),
    SmoothPair ρ A → ∀ w : Amb n → ℝ, ContDiff ℝ ∞ w → (∀ y, 0 ≤ w y) →
    (∀ y, ‖y‖ = Real.sqrt n → Lop A w y ≤ (3/2)*w y) →
    (∫ y, w y ∂weighted ρ) ≤ 25/9 → ∀ v : Amb n → ℝ,
    ContDiff ℝ ∞ v → cutoffEnergy v ≤ K → ∀ J : ℕ, 3 ≤ J →
    ∃ j ∈ Finset.Icc J (2*J), amplitude j^2 *
      (∫ x, (amplitudeCutoff (amplitude j) (v x))^2 ∂majorantLaw ρ w) ≤ C*(J:ℝ)^(-1/8:ℝ) := by
  intro K hK
  obtain ⟨B,hB,hDeriv⟩ := amplitudeCutoff_deriv_bound
  obtain ⟨D,hD,hTrace⟩ := majorantLaw_trace
  let M := max 1 ((16/3+B^2)*K)
  have hM : 1 ≤ M := le_max_left _ _
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  refine ⟨D*(8*Real.exp 1*M), by positivity,?_⟩
  intro n hn ρ A hPair w hw hw₀ hGen hMass v hv hvK J hJ
  have hBudget : (16/3+B^2)*cutoffEnergy v ≤ M :=
    (mul_le_mul_of_nonneg_left hvK (by positivity)).trans (le_max_right _ _)
  obtain ⟨j,hj,hSmall⟩ := exists_small_amplitude_cutoffEnergy hJ hv hB hDeriv hM₀ hBudget
  let F := amplitudeCutoff (amplitude j) ∘ v
  let L := amplitude j
  let p := 2*(J:ℝ)
  have hp : 3 ≤ p := by
    have hh : 3 ≤ (J:ℝ) := by exact_mod_cast hJ
    unfold p
    linarith
  have hF : ContDiff ℝ ∞ F := (amplitudeCutoff_smooth L).comp hv
  have hF₁ (x : Amb n) (_ : ‖x‖ = Real.sqrt n) : |F x| ≤ 1 := by
    have h := amplitudeCutoff_range (amplitude_pos j) (v x)
    exact (abs_of_nonneg h.1).trans_le h.2
  have h := hTrace n hn ρ A hPair w hw hw₀ hGen hMass p hp F hF hF₁
  change (∫ x, F x^2 ∂majorantLaw ρ w) ≤ D*p^(7/8:ℝ)*(cutoffEnergy F)^(1-1/p:ℝ) at h
  have hGain := amplitude_gain_arithmetic hJ (Finset.mem_Icc.mp hj).2 (U := cutoffEnergy F)
    hM (cutoffEnergy_nonneg F) hSmall
  refine ⟨j,hj,?_⟩
  change L^2*(∫ x, F x^2 ∂majorantLaw ρ w) ≤ _
  calc
    _ ≤ L^2*(D*p^(7/8:ℝ)*(cutoffEnergy F)^(1-1/p:ℝ)) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = D*(L^2*p^(7/8:ℝ)*(cutoffEnergy F)^(1-1/p:ℝ)) := by ring
    _ ≤ D*((8*Real.exp 1*M)*(J:ℝ)^(-1/8:ℝ)) := mul_le_mul_of_nonneg_left hGain hD
    _ = _ := by ring

theorem volumeHOne_smooth_bounded_ae {v : Amb n → ℝ} {dv : Amb n → Amb n}
    (hv : VolumeHOne v dv) {K : ℝ}
    (hNorm : (∫ x, v x^2 ∂round n) + (∫ x, ‖dv x‖^2 ∂round n) ≤ K^2) :
    ∃ f : ℕ → Amb n → ℝ, (∀ i, ContDiff ℝ ∞ (f i)) ∧
      (∀ᵐ x ∂round n, Tendsto (fun i => f i x) atTop (𝓝 (v x))) ∧
      ∀ᶠ i in atTop, cutoffEnergy (f i) ≤ 2*(K^2+1) := by
  obtain ⟨hV,hDv,f,hf,hErr,hErrG⟩ := hv
  have hLp (i : ℕ) : MemLp (f i-v) 2 (round n) :=
    (Entropy.shell_memLp (hf i).continuous 2).sub hV
  have hL2 (i : ℕ) : eLpNorm (f i - v) 2 (round n) =
      ENNReal.ofReal (Real.sqrt (∫ x, (f i x-v x)^2 ∂round n)) := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp) (hLp i)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Pi.sub_apply, Real.norm_eq_abs, sq_abs,
      Real.sqrt_eq_rpow]
    norm_num
  have hM : TendstoInMeasure (round n) f atTop v := by
    apply tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by norm_num) (by simp)
    simp_rw [hL2]
    simpa only [Function.comp_def,Real.sqrt_zero,ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hErr.sqrt)
  obtain ⟨ns,hns,hAe⟩ := hM.exists_seq_tendsto_ae
  have hE (i : ℕ) : cutoffEnergy (f i) ≤
      2*((∫ x, v x^2 ∂round n) + (∫ x, ‖dv x‖^2 ∂round n) +
        ((∫ x, (f i x-v x)^2 ∂round n) +
          (∫ x, ‖gradS (f i) x-dv x‖^2 ∂round n))) := by
    have hI : Integrable (fun x => (f i x-v x)^2) (round n) := (hLp i).integrable_sq
    have hD₁ : MemLp (gradS (f i)) 2 (round n) :=
      YauGap.Moving.memLp_roundSupport (round_support n) (contDiff_gradS (hf i)).continuous
    have hD₂ : MemLp (gradS (f i)-dv) 2 (round n) := hD₁.sub hDv
    have hG := (memLp_two_iff_integrable_sq_norm hD₂.aestronglyMeasurable).1 hD₂
    have hDV := (memLp_two_iff_integrable_sq_norm hDv.aestronglyMeasurable).1 hDv
    have hV₂ := hV.integrable_sq
    have hMass : (∫ x, f i x^2 ∂round n) ≤
        2*((∫ x, (f i x-v x)^2 ∂round n) + ∫ x, v x^2 ∂round n) := by
      rw [← integral_add hI hV₂,← integral_const_mul]
      apply integral_mono ((Entropy.shell_memLp (hf i).continuous 2).integrable_sq)
        ((hI.add hV₂).const_mul _)
      intro x
      change f i x^2 ≤ 2*((f i x-v x)^2+v x^2)
      nlinarith only [sq_nonneg (f i x-2*v x)]
    have hGrad : (∫ x, ‖gradS (f i) x‖^2 ∂round n) ≤
        2*((∫ x, ‖gradS (f i) x-dv x‖^2 ∂round n) + ∫ x, ‖dv x‖^2 ∂round n) := by
      change Integrable (fun x => ‖gradS (f i) x-dv x‖^2) (round n) at hG
      rw [← integral_add hG hDV,← integral_const_mul]
      apply integral_mono ((Smoothing.round_param n).integrable ((contDiff_gradS (hf i)).continuous.norm.pow 2))
        ((hG.add hDV).const_mul _)
      intro x
      change ‖gradS (f i) x‖^2 ≤ 2*(‖gradS (f i) x-dv x‖^2+‖dv x‖^2)
      have h := pow_le_pow_left₀ (norm_nonneg (gradS (f i) x))
        (norm_le_norm_sub_add (gradS (f i) x) (dv x)) 2
      nlinarith only [h,sq_nonneg (‖gradS (f i) x-dv x‖-‖dv x‖)]
    unfold cutoffEnergy
    linarith only [hMass,hGrad]
  have hLim := hErr.add hErrG
  have hSmall := (show (0:ℝ)+0 < 1 by norm_num)
  refine ⟨f ∘ ns,fun i => hf (ns i),hAe,?_⟩
  have hEv := hns.tendsto_atTop.eventually (hLim.eventually_lt_const hSmall)
  filter_upwards [hEv] with i hi
  exact (hE (ns i)).trans (by linarith only [hNorm,hi])

theorem cutoff_integral_tendsto {ν : Measure (Amb n)} [IsFiniteMeasure ν]
    (hν : ν ≪ round n) {f : ℕ → Amb n → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    {v : Amb n → ℝ} (hAe : ∀ᵐ x ∂round n, Tendsto (fun i => f i x) atTop (𝓝 (v x)))
    {L : ℝ} (hL : 0 < L) :
    Tendsto (fun i => ∫ x, (amplitudeCutoff L (f i x))^2 ∂ν) atTop
      (𝓝 (∫ x, (amplitudeCutoff L (v x))^2 ∂ν)) := by
  have hC := (amplitudeCutoff_smooth L).continuous
  refine tendsto_integral_filter_of_dominated_convergence (fun _ : Amb n => (1:ℝ)) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun i => ((hC.comp (hf i).continuous).pow 2).aestronglyMeasurable
  · refine Eventually.of_forall fun i => ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have h := amplitudeCutoff_range hL (f i x)
    simpa using pow_le_pow_left₀ h.1 h.2 2
  · have hAeν : ∀ᵐ x ∂ν, Tendsto (fun i => f i x) atTop (𝓝 (v x)) := hν.ae_le hAe
    exact hAeν.mono fun x hx => (hC.continuousAt.tendsto.comp hx).pow 2

theorem volumeHOne_cutoff_tail_estimate :
    ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ (ρ : Amb n → ℝ) (A : Amb n → End n),
    SmoothPair ρ A → ∀ w : Amb n → ℝ, ContDiff ℝ ∞ w → (∀ y, 0 ≤ w y) →
    (∀ y, ‖y‖ = Real.sqrt n → Lop A w y ≤ (3/2)*w y) →
    (∫ y, w y ∂weighted ρ) ≤ 25/9 → ∀ (v : Amb n → ℝ) (dv : Amb n → Amb n),
    VolumeHOne v dv → (∫ x, v x^2 ∂round n) + (∫ x, ‖dv x‖^2 ∂round n) ≤ K^2 →
    ∀ J : ℕ, 3 ≤ J → ∃ j ∈ Finset.Icc J (2*J), amplitude j^2 *
      (∫ x, (amplitudeCutoff (amplitude j) (v x))^2 ∂majorantLaw ρ w) ≤ C*(J:ℝ)^(-1/8:ℝ) := by
  intro K hK
  obtain ⟨C,hC,h⟩ := smooth_cutoff_tail_estimate (2*(K^2+1)) (by positivity)
  refine ⟨C,hC,?_⟩
  intro n hn ρ A hPair w hw hw₀ hGen hMass v dv hv hvK J hJ
  let ν := majorantLaw ρ w
  letI : IsFiniteMeasure ν := majorantLaw_finite hPair hw.continuous
  let I := Finset.Icc J (2*J)
  let M := C*(J:ℝ)^(-1/8:ℝ)
  obtain ⟨f,hf,hAe,hEb⟩ := volumeHOne_smooth_bounded_ae hv hvK
  by_contra! hNone
  have hAll : ∀ᶠ i in atTop, ∀ j ∈ I, M < amplitude j^2 *
      (∫ x, (amplitudeCutoff (amplitude j) (f i x))^2 ∂ν) := by
    apply I.eventually_all.mpr
    intro j hj
    have hLimit := (cutoff_integral_tendsto (majorantLaw_ac_round ρ w) hf hAe
      (amplitude_pos j)).const_mul (amplitude j^2)
    exact hLimit.eventually_const_lt (hNone j hj)
  have hbad := (hAll.and hEb).exists
  obtain ⟨i,hi,hEi⟩ := hbad
  obtain ⟨j,hj,hij⟩ := h n hn ρ A hPair w hw hw₀ hGen hMass (f i) (hf i) hEi J hJ
  exact (not_lt_of_ge hij) (hi j hj)

theorem low_band_tail_le_cutoff {w z v : Amb n → ℝ} (hPair : SmoothPair ρ A)
    (hw : Continuous w) (hw₀ : ∀ x, 0 ≤ w x)
    (hz : MemLp z 2 (weighted ρ)) (hzW : ∀ᵐ x ∂weighted ρ, z x^2 ≤ w x)
    (hv : AEMeasurable v (round n)) {L : ℝ} (hL : 0 < L) :
    (∫ x in {x | L < |v x|}, z x^2 ∂weighted ρ) ≤
      ∫ x, (amplitudeCutoff L (v x))^2 ∂majorantLaw ρ w := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := hPair.2.2.1.1
  let S := {x | L < |v x|}
  let F := fun x => amplitudeCutoff L (v x)^2
  have hvτ := hv.mono_ac (withDensity_absolutelyContinuous (round n) (fun x => ENNReal.ofReal (ρ x)))
  have hAbs := continuous_abs.measurable.comp_aemeasurable hvτ
  have hS : NullMeasurableSet S τ := hAbs.nullMeasurableSet_preimage measurableSet_Ioi
  have hWF : Integrable (fun x => w x * F x) τ := by
    refine (hPair.2.2.1.integrable hw).mono' (hw.measurable.aemeasurable.mul
      (((amplitudeCutoff_smooth L).continuous.measurable.comp_aemeasurable hvτ).pow_const 2)
      |>.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    change ‖w x * F x‖ ≤ w x
    have h := amplitudeCutoff_range hL (v x)
    have hF : F x ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ h.1 h.2 2
    rw [Real.norm_of_nonneg (mul_nonneg (hw₀ x) (sq_nonneg _))]
    exact mul_le_of_le_one_right (hw₀ x) hF
  rw [majorantLaw_integral hw hw₀]
  change (∫ x in S, z x^2 ∂τ) ≤ ∫ x, w x*F x ∂τ
  calc
    _ ≤ ∫ x in S, w x*F x ∂τ := by
      apply integral_mono_ae hz.integrable_sq.integrableOn hWF.integrableOn
      filter_upwards [ae_restrict_of_ae hzW,ae_restrict_mem₀ hS] with x hx hxs
      change L < |v x| at hxs
      change z x^2 ≤ w x*F x
      have hF : F x = 1 := by unfold F; rw [amplitudeCutoff_eq_one hL hxs.le,one_pow]
      simpa only [hF,mul_one] using hx
    _ ≤ _ := setIntegral_le_integral hWF (ae_of_all _ fun x => mul_nonneg (hw₀ x) (sq_nonneg _))

/-- Lemma 3.3, in the original dimension-uniform order of all quantifiers
and for the true volume Sobolev closure. -/
theorem lemma33 : lemma33Target := by
  intro K hK
  obtain ⟨C,hC,h⟩ := volumeHOne_cutoff_tail_estimate K hK
  refine ⟨C,hC,?_⟩
  intro n hn ρ A hPair z hBand hz v dv hv hNorm J hJ
  obtain ⟨w,hw,hw₀,hzw,hMass,hGen⟩ :=
    exists_physical_low_band_majorant (by omega : 0 < n) hPair z hBand
  have hwMass : (∫ x, w x ∂weighted ρ) ≤ 25/9 :=
    hMass.trans (by nlinarith only [hz])
  obtain ⟨j,hj,hcut⟩ := h n hn ρ A hPair w hw hw₀ hGen hwMass v dv hv hNorm J hJ
  have hI := Finset.mem_Icc.mp hj
  refine ⟨j,hI.1,hI.2,?_⟩
  have hvLp : MemLp v 2 (round n) := (show MemLp v 2 (round n) ∧ _ from hv).1
  exact (mul_le_mul_of_nonneg_left (low_band_tail_le_cutoff hPair hw.continuous hw₀
    hBand.1 hzw hvLp.aestronglyMeasurable.aemeasurable (amplitude_pos j)) (sq_nonneg _)).trans hcut

end YauGap.Selection
