module

public import Gap.Geometry.CommonGradientLawM6
public import Gap.Endpoint.CommonPhysicalDensity
public import Gap.Endpoint.ActualTemporalActivation

/-! # Finite initial time cutoff for each fixed actual common input -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

set_option maxHeartbeats 1350000 in
theorem actual_common_scale_initial_linear (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s) :
    ∃ L > 0, ∀ t > 0, ∀ x, ‖x‖ = Real.sqrt n → S.scale t x ≤ L*t := by
  classical
  have hB (i : ι) (hi : i ∈ S.indices) : ∃ m ≥ 0, ∀ r ∈ Ioc 0 S.U, ∀ x,
      ‖x‖ = Real.sqrt n → (S.component i).density r x ≤ m := by
    let O := S.component i
    obtain ⟨m,hm,hma⟩ := common_component_density_bounded hn p pair hs O.ε_pos O.b_nonneg O.M_nonneg
      O.u O.q O.source_bound O.obstacle_eq
    exact ⟨m,hm,fun r hr x hx => hma r ⟨hr.1,hr.2.trans (S.within_times i hi)⟩ x hx⟩
  choose m hm hma using hB
  let R i := if hi : i ∈ S.indices then m i hi else 0
  let D := ∑ i ∈ S.indices,S.c i*R i
  have hD : 0 ≤ D := Finset.sum_nonneg fun i hi => mul_nonneg (S.positive i hi).le (by simpa only [R,dite_eq_left hi] using hm i hi)
  have hRaw (r : ℝ) (hr : r ∈ Ioc 0 S.U) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : S.density r x ≤ D := by
    rw [CommonPhysicalSources.density,ite_eq_left hr]
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (by simpa only [R,dite_eq_left hi] using hma i hi r hr x hx) (S.positive i hi).le
  let B := max (2*D) (s/S.U^49)
  have hBp : 0 < B := (div_pos hs (pow_pos S.U_pos _)).trans_le (le_max_right _ _)
  refine ⟨(96/95)*B,by positivity,?_⟩
  intro t ht x hx
  obtain ⟨hm,hPos,hInside,hBound⟩ := S.density_measurable_bounded hs hx
  exact movingScale_linear_bound_of_bounded_density hs S.U_pos hD ht hm hPos (fun l hl => hRaw l hl x hx)


set_option maxHeartbeats 1400000 in
theorem common_scale_gradient_budget_finite (B : Transport.Range S c C T) :
    commonScaleGradientBudget B < ⊤ := by
  rw [common_scale_gradient_budget_law]
  obtain ⟨L,hL,hB⟩ := actual_common_scale_initial_linear S B.hs
  let σ := S.law
  let ν := logTime T
  let δ := min (T/2) (c*s/(2*L))
  have hδ : 0 < δ := lt_min (half_pos B.hT) (div_pos (mul_pos B.hc B.hs) (mul_pos (by norm_num) hL))
  have hδT : δ ≤ T := (min_le_left _ _).trans (half_le_self B.hT.le)
  have hδc : L*δ < c*s := by
    have hh := mul_le_mul_of_nonneg_left (min_le_right (T/2) (c*s/(2*L))) hL.le
    have hp : L*(c*s/(2*L)) = c*s/2 := by field_simp
    rw [hp] at hh
    exact hh.trans_lt (half_lt_self (mul_pos B.hc B.hs))
  have hC : 0 ≤ C := (B.hc.trans_le B.hcc).le
  let D := ENNReal.ofReal (4608*C^2/δ)*σ Set.univ
  let U := Icc δ T
  let : IsFiniteMeasure σ := Transport.law_finite S B.hs.le
  have hD : D < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hU : ν U < ⊤ := by
    have hUV : U = Icc (Real.exp (Real.log δ)) (Real.exp (Real.log T)) := by
      rw [Real.exp_log hδ,Real.exp_log B.hT]
    rw [hUV,logTime_Icc_exp (Real.log_le_log hδ hδT) (Real.exp_log B.hT).le]
    exact ENNReal.ofReal_lt_top
  have hDom : (∫⁻ t,∫⁻ x in centralBand c C s S.scale t,
      ENNReal.ofReal (commonNormalizedScaleStressEnergy S t x) ∂σ ∂ν) ≤ ∫⁻ t,U.indicator (fun _ => D) t ∂ν := by
    apply lintegral_mono_ae
    filter_upwards [Comparison.ae_time T] with t ht
    let V := centralBand c C s S.scale t
    by_cases htd : δ ≤ t
    · rw [Set.indicator_of_mem (show t ∈ U from ⟨htd,ht.2⟩)]
      have hpos : t ≤ S.U := by linarith only [ht.1,(B.time ht).1]
      change (∫⁻ x in V,ENNReal.ofReal (commonNormalizedScaleStressEnergy S t x) ∂σ) ≤ D
      calc
        _ ≤ ∫⁻ _x in V, ENNReal.ofReal (4608*C^2/δ) ∂σ := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_of_ae (s := V) (Transport.law_support S),
            ae_restrict_mem (Transport.band_measurable S B.hs.le c C t)] with x hx hV
          apply ENNReal.ofReal_le_ofReal
          have hA := (pair.2.2.2 x hx).2.1.2.2.2.1 (s⁻¹ • gradS (S.scale t) x)
          change commonNormalizedScaleStressEnergy S t x ≤ _
          refine hA.trans ?_
          have hNorm := (S.spatial B.hs ht.1 hpos hx).1
          have hv₀ : 0 ≤ S.scale t x := (mul_pos B.hc B.hs).le.trans hV.1
          have hv₂ := pow_le_pow_left₀ hv₀ hV.2 2
          rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr B.hs.le),mul_pow]
          have hNorm' : ‖gradS (S.scale t) x‖^2*t ≤ 4608*(S.scale t x)^2 := by
            simpa only [mul_comm] using hNorm
          have h : ‖gradS (S.scale t) x‖^2 ≤ 4608*(C*s)^2/t :=
            (le_div_iff₀ ht.1).2 (hNorm'.trans (mul_le_mul_of_nonneg_left hv₂ (by norm_num)))
          refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
          have he : s⁻¹^2*(4608*(C*s)^2/t) = 4608*C^2/t := by field_simp [B.hs.ne']
          rw [he]
          exact div_le_div_of_nonneg_left (by positivity) hδ htd
        _ ≤ D := by
          rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
          exact mul_le_mul_right (measure_mono (Set.subset_univ _)) _
    · have htδ := lt_of_not_ge htd
      rw [Set.indicator_of_notMem (fun htU : t ∈ U => htd htU.1)]
      have hempty : ∀ᵐ x ∂σ, x ∉ V := (Transport.law_support S).mono fun x hx hxV =>
        (not_lt_of_ge hxV.1) ((hB t ht.1 x hx).trans_lt
          ((mul_lt_mul_of_pos_left htδ hL).trans hδc))
      have hν : σ V = 0 := by simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp hempty
      rw [Measure.restrict_eq_zero.mpr hν,lintegral_zero_measure]
  refine hDom.trans_lt ?_
  rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact ENNReal.mul_lt_top hD hU

end YauGap.Geometry
