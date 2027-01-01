module

public import Gap.Recovery.ActualRecoveryIntrinsicWindowAssembly
public import Gap.Recovery.ActualRecoveryM27ShortHeat

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

theorem recovery_stress_add_sq {x u v : Amb n} {A : End n} (h : Admissible x A) :
    ⟪A (u+v),u+v⟫_ℝ≤2*(⟪A u,u⟫_ℝ+⟪A v,v⟫_ℝ) := by
  have hh := h.2.2.1 (u-v)
  simp only [map_sub,inner_sub_left,inner_sub_right] at hh
  simp only [map_add,inner_add_left,inner_add_right]
  linarith only [hh]

/-- The two first-jet representatives of the same genuine function
coincide in the actual physical L² gradient graph. -/
theorem recovery_volumeHOne_gradient_unique (hn : 0<n) {u : Amb n→ℝ} {du dv : Amb n→Amb n}
    (hu : VolumeHOne u du) (hv : VolumeHOne u dv) : du=ᵐ[round n] dv := by
  have h := Transport.hOne_add hu (Transport.hOne_smul hv (-1:ℝ))
  have hZ : VolumeHOne 0 (du-dv) := by
    apply volumeHOne_congr_ae h
    · apply ae_of_all
      intro x
      simp
    · apply ae_of_all
      intro x
      simp [sub_eq_add_neg]
  exact (volumeHOne_zero_gradient hn hZ).mono fun x hx=>sub_eq_zero.mp hx

set_option maxHeartbeats 900000 in
/-- The original localized charge g=ηb has genuine supported weak
current. Both the squared current divided by W and its numerator are
bounded by the real intrinsic cutoff and original charge gradient costs. -/
theorem actual_recovery_M27_current_cost (hn : 0<n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) (η b W : Amb n→ℝ) (dη : Amb n→Amb n)
    (hηm : Measurable η) (hdηm : Measurable dη) (hWm : Measurable W)
    (hη : VolumeHOne η dη) (hb : ContDiff ℝ ∞ b)
    (hηB : ∀ᵐ x ∂round n,η x∈Icc (0:ℝ) 1)
    {w D : ℝ} (hw : 0<w) (hD : 0≤D)
    (hW : ∀ᵐ x ∂weighted ρ,0<η x→w≤W x ∧ |b x|≤D) :
    let g x := η x*b x
    let dg x := b x • dη x+η x • gradS b x
    VolumeHOne g dg ∧ Measurable dg ∧
    (∀ᵐ x ∂weighted ρ,η x=0→ dg x=0) ∧
    (Integrable (currentFisher A dg W) (weighted ρ)) ∧
    (∫ x,currentFisher A dg W x ∂weighted ρ)≤
      (2/w)*(D^2*(∫ x,⟪A x (dη x),dη x⟫_ℝ ∂weighted ρ)+
        ∫ x in {x | 0<η x},⟪A x (gradS b x),gradS b x⟫_ℝ ∂weighted ρ) := by
  intro g dg
  let μ := weighted ρ
  let S := {x | 0<η x}
  let F x := ⟪A x (dη x),dη x⟫_ℝ
  let G x := ⟪A x (gradS b x),gradS b x⟫_ℝ
  let E := currentFisher A dg W
  let B x := (2/w)*(D^2*F x+S.indicator G x)
  have hG : VolumeHOne g dg := volumeHOne_mul_smooth hη hb
  have hdm : Measurable dg := (hb.continuous.measurable.smul hdηm).add
    (hηm.smul (contDiff_gradS hb).continuous.measurable)
  have hAC := Measure.absolutelyContinuous_of_le_smul p.weighted_le
  have hZero : ∀ᵐ x ∂μ,η x=0→dη x=0 := hAC.ae_le (volumeHOne_gradient_zero_on_value_zero hn hη hηm)
  have hZeroG : ∀ᵐ x ∂μ,η x=0→dg x=0 := by
    filter_upwards [hZero] with x hx hz
    simp only [dg,hx hz,hz,smul_zero,zero_smul,add_zero]
  have hBox : ∀ᵐ x ∂μ,η x∈Icc (0:ℝ) 1 := hAC.ae_le hηB
  have hL : MemLp dη 2 μ := (hη.2.1.smul_measure ENNReal.coe_lt_top.ne).mono_measure p.weighted_le
  have hLb : MemLp (gradS b) 2 μ :=
    ((memLp_roundSupport (round_support n) (contDiff_gradS hb).continuous).smul_measure ENNReal.coe_lt_top.ne).mono_measure p.weighted_le
  have hFI : Integrable F μ := weak_stress_energy_integrable pair hL
  have hGI : Integrable G μ := weak_stress_energy_integrable pair hLb
  have hSM : MeasurableSet S := measurableSet_lt measurable_const hηm
  have hBI : Integrable B μ := ((hFI.const_mul (D^2)).add (hGI.indicator hSM)).const_mul _
  have hEm : Measurable E := by
    have hApply : Continuous (fun z : End n×Amb n=>z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    exact ((hApply.measurable.comp (pair.2.1.continuous.measurable.prodMk hdm)).inner hdm).div hWm
  have hBound : ∀ᵐ x ∂μ,0≤E x ∧ E x≤B x := by
    filter_upwards [pair.2.2.1.2.1,hBox,hW,hZeroG] with x hx hηx hWx hZx
    have hA := (pair.2.2.2 x hx).2.1
    by_cases hS : x∈S
    · have hWx := hWx hS
      have hW₀ : 0<W x := hw.trans_le hWx.1
      refine ⟨div_nonneg (hA.2.2.1 _) hW₀.le,?_⟩
      have hSum := recovery_stress_add_sq (u:=b x • dη x) (v:=η x • gradS b x) hA
      simp only [map_smul,real_inner_smul_left,real_inner_smul_right] at hSum
      have hbSq : (b x)^2≤D^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hWx.2 2
      have hηSq : (η x)^2≤1 := pow_le_one₀ hηx.1 hηx.2
      have hF₀ : 0≤F x := hA.2.2.1 _
      have hG₀ : 0≤G x := hA.2.2.1 _
      have hN : ⟪A x (dg x),dg x⟫_ℝ≤2*(D^2*F x+G x) := by
        change _ ≤ 2*(D^2*⟪A x (dη x),dη x⟫_ℝ+⟪A x (gradS b x),gradS b x⟫_ℝ)
        have h1 := mul_le_mul_of_nonneg_right hbSq hF₀
        have h2 := mul_le_mul_of_nonneg_right hηSq hG₀
        change ⟪A x (dg x),dg x⟫_ℝ≤_ at hSum
        linarith only [hSum,h1,h2]
      change ⟪A x (dg x),dg x⟫_ℝ/W x≤B x
      rw [show B x=(2/w)*(D^2*F x+G x) by unfold B; rw [indicator_of_mem hS]]
      refine (div_le_div_of_nonneg_right hN hW₀.le).trans ?_
      have hN₀ : 0≤2*(D^2*F x+G x) := by positivity
      exact (div_le_div_of_nonneg_left hN₀ hw hWx.1).trans_eq (by ring)
    · have hz : η x=0 := le_antisymm (le_of_not_gt hS) hηx.1
      have hEq : E x=0 := by unfold E currentFisher; rw [hZx hz,map_zero,inner_zero_right,zero_div]
      rw [hEq]
      refine ⟨le_rfl,?_⟩
      unfold B
      rw [indicator_of_notMem hS,add_zero]
      exact mul_nonneg (div_nonneg (by norm_num) hw.le) (mul_nonneg (sq_nonneg _) (hA.2.2.1 _))
  have hEI : Integrable E μ := hBI.mono' hEm.aestronglyMeasurable
    (hBound.mono fun x hx=>by rw [Real.norm_of_nonneg hx.1]; exact hx.2)
  refine ⟨hG,hdm,hZeroG,hEI,?_⟩
  refine (integral_mono_ae hEI hBI (hBound.mono fun _ hx=>hx.2)).trans_eq ?_
  unfold B
  rw [integral_const_mul,integral_add (hFI.const_mul _) (hGI.indicator hSM),integral_const_mul,
    integral_indicator hSM]

end YauGap.Recovery
