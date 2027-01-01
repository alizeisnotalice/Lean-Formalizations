module

public import Gap.Angular.CommonMixedAngleFiniteness
public import Gap.Angular.CommonShortAngleCutoff
public import Gap.Geometry.CommonInitialRealW20
public import Gap.Angular.CommonDyadicMellinBudget

open MeasureTheory Filter Set InnerProductSpace Function
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery YauGap.Comparison YauGap.Heat

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1800000 in
/-- The fixed-fraction original and retained angular observations have
finite real logarithmic-time integrals, and their difference pays the
physical high-cutoff loss only. -/
theorem common_short_angles_real (Q : CommonPhysicalSources hn p pair s ι)
    {c C T : ℝ} (B : Transport.Range Q c C T) (hT₁ : T ≤ 1) (hCut : 2*cutoffTime T ≤ Q.U)
    (hN : (10^9 : ℝ)*9 ≤ -Real.log T) (hLog : Real.log C ≤ 3*(-Real.log T))
    {F : ℝ → Amb n → ℝ} (m : CommonMask Q c C T 1 F) {W : Amb n → ℝ} (hW : Charge W)
    (hLaw : raw (ρ*W) = Q.law) {η : ℝ} (hη : η ∈ Ioc 0 1) :
    let G t := W*F t
    let H := commonRetainedWeight Q W
    let I t := RoundNormal.angularI n hn ρ A (η*t) ((G t) ∘ radial n) (W ∘ radial n)
    let J t := RoundNormal.angularI n hn ρ A (η*t) ((G t) ∘ radial n) ((H t) ∘ radial n)
    Integrable I (logTime T) ∧ Integrable J (logTime T) ∧
      (∫ t,I t ∂logTime T) ≤ (∫ t,J t ∂logTime T)+commonCutoffNearCoeff C*s*(Q.law univ).toReal := by
  intro G H I J
  let τ := logTime T
  let ν := Q.law
  let : IsFiniteMeasure ν := ⟨(Q.law_mass_sq_budget B.hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have hG (t : ℝ) (ht : t ∈ Ioc 0 T) : Charge (G t) := hW.mul (m.mask t ht).charge
  have hH (t : ℝ) (ht : t ∈ Ioc 0 T) : Charge (H t) := (common_cutoff_charges Q B.hs ht.1 hW hLaw).2.1
  have hGm : Measurable (Function.uncurry G) := (hW.meas.comp measurable_snd).mul m.meas
  have hHm : Measurable (Function.uncurry H) := common_retained_charge_measurable Q B.hs hW
  let I₀ t := physicalAngularBoundary hn ρ A (η*t) (G t) W
  let J₀ t := physicalAngularBoundary hn ρ A (η*t) (G t) (H t)
  have hWm : Measurable (Function.uncurry (fun _ : ℝ ↦ W)) := hW.meas.comp measurable_snd
  have hI₀ : Measurable I₀ := (physical_angular_boundary_borel hn pair hGm hWm).comp
    (measurable_id.prodMk (measurable_id.const_mul η))
  have hJ₀ : Measurable J₀ := (physical_angular_boundary_borel hn pair hGm hHm).comp
    (measurable_id.prodMk (measurable_id.const_mul η))
  have hIm : AEStronglyMeasurable I τ :=
    hI₀.aestronglyMeasurable.congr ((ae_time T).mono fun t ht ↦
      physicalAngularBoundary_eq_angularI hn p pair (η*t) (hG t ht) hW)
  have hJm : AEStronglyMeasurable J τ :=
    hJ₀.aestronglyMeasurable.congr ((ae_time T).mono fun t ht ↦
      physicalAngularBoundary_eq_angularI hn p pair (η*t) (hG t ht) (hH t ht))
  have hPos : ∀ᵐ t ∂τ, 0 ≤ I t ∧ 0 ≤ J t ∧ J t ≤ I t := by
    filter_upwards [ae_time T] with t ht
    have hp := mul_pos hη.1 ht.1
    obtain ⟨hD,hH',hSplit,_,_,_⟩ := common_cutoff_charges Q B.hs ht.1 hW hLaw
    have he := angularI_split_right hn p pair hp (hG t ht) hW hH' hD hSplit
    refine ⟨(actual_angles_le_scalar hn p pair hp (hG t ht) hW).1.1,
      (actual_angles_le_scalar hn p pair hp (hG t ht) (hH t ht)).1.1,?_⟩
    change RoundNormal.angularI n hn ρ A (η*t) ((G t) ∘ radial n) ((H t) ∘ radial n) ≤
      RoundNormal.angularI n hn ρ A (η*t) ((G t) ∘ radial n) (W ∘ radial n)
    rw [he]
    exact le_add_of_nonneg_right (actual_angles_le_scalar hn p pair hp (hG t ht) hD).1.1
  obtain ⟨A₀,hA₀,hA⟩ := common_mixed_angle_uniform_finite Q B m hW hLaw
  have hIeq : (∫⁻ t,ENNReal.ofReal (I t) ∂τ) = mixedTime T η (RoundNormal.angularI n hn ρ A) W W F := by
    unfold mixedTime
    apply lintegral_congr_ae
    filter_upwards [ae_time T] with t ht
    have he₁ := (actual_pair hn p pair (η*t) (hG t ht) hW).1
    have he₂ := (actual_pair hn p pair (η*t) hW (hG t ht)).1
    change ENNReal.ofReal (RoundNormal.angularI n hn ρ A (η*t) ((G t) ∘ radial n) (W ∘ radial n)) =
      ENNReal.ofReal (RoundNormal.angularI n hn ρ A (η*t) (W ∘ radial n) ((G t) ∘ radial n))
    rw [← he₁,← he₂]
    exact pair_comm hn (η*t) ((rho_charge p pair).mul (hG t ht)) ((rho_charge p pair).mul hW) (tangent_obs hn pair)
  have hIL : (∫⁻ t,ENNReal.ofReal (I t) ∂τ) < ⊤ := lt_of_le_of_lt (hIeq.trans_le (hA η).1) hA₀
  have hJL := (lintegral_mono_ae (hPos.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h.2.2)).trans_lt hIL
  have hIi : Integrable I τ := ⟨hIm,(hasFiniteIntegral_iff_ofReal (hPos.mono fun _ h ↦ h.1)).mpr hIL⟩
  have hJi : Integrable J τ := ⟨hJm,(hasFiniteIntegral_iff_ofReal (hPos.mono fun _ h ↦ h.2.1)).mpr hJL⟩
  let P := commonCutoffNearCoeff C*s*(ν univ).toReal
  have hP : 0 ≤ P := by
    have := B.hs
    have := B.hc.trans_le B.hcc
    unfold P commonCutoffNearCoeff bandHeatConstant
    positivity
  have hDom : ∀ᵐ t ∂τ, I t ≤ J t+P*t^7 := by
    filter_upwards [ae_time T] with t ht
    have htCut : 2*cutoffTime t ≤ Q.U :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2 (by norm_num : (0:ℝ) ≤ 11/12))
        (by norm_num)).trans hCut
    have hLog₀ := Real.log_le_log ht.1 ht.2
    exact common_short_angular_cutoff_at_time Q B ht (ht.2.trans hT₁) htCut
      ⟨mul_pos hη.1 ht.1,mul_le_of_le_one_left ht.1.le hη.2⟩
      (by linarith only [hN,hLog₀]) (by linarith only [hLog,hLog₀]) (m.mask t ht) hW hLaw le_rfl
  have h7I : Integrable (fun t : ℝ ↦ t^7) τ := by
    rw [show τ = _ from Comparison.logTime_map B.hT]
    apply (Real.isOpenEmbedding_exp.measurableEmbedding.integrable_map_iff).2
    refine (integrableOn_exp_mul_Iic (a := 7) (by norm_num) (Real.log T)).congr ?_
    exact ae_of_all _ fun r ↦ by
      change Real.exp (7*r) = (Real.exp r)^7
      rw [← Real.exp_natCast_mul]
      norm_num
  have h7B : (∫ t : ℝ,t^7 ∂τ) ≤ 1 := by
    rw [show τ = _ from Comparison.logTime_map B.hT,Real.isOpenEmbedding_exp.measurableEmbedding.integral_map]
    have he : (fun r : ℝ ↦ (Real.exp r)^7) = (fun r ↦ Real.exp (7*r)) := by
      funext r
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [he,integral_exp_mul_Iic (by norm_num : (0:ℝ) < 7)]
    rw [show (7:ℝ) = (7:ℕ) by norm_num,Real.exp_natCast_mul,Real.exp_log B.hT]
    exact (div_le_div_of_nonneg_right (pow_le_one₀ B.hT.le hT₁) (by norm_num)).trans (by norm_num)
  refine ⟨hIi,hJi,?_⟩
  have hLe := integral_mono_ae hIi (hJi.add (h7I.const_mul P)) hDom
  change (∫ t,I t ∂τ) ≤ ∫ t,J t+P*t^7 ∂τ at hLe
  rw [integral_add hJi (h7I.const_mul P),integral_const_mul] at hLe
  exact hLe.trans (add_le_add_right ((mul_le_mul_of_nonneg_left h7B hP).trans_eq (mul_one _)) _)

end YauGap.Geometry
