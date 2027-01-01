module

public import Gap.Geometry.CommonPrimitiveGradientBound
public import Gap.Geometry.CommonCutoffRootIntegrable
public import Gap.Angular.CommonPrimitiveBorel
public import Gap.Angular.ActualCommonPrimitiveHOne

/-! # Finite physical derivative cost before the common-weight absorption -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

set_option maxHeartbeats 1500000 in
theorem actual_common_primitive_cutoff_root_integrable (B : Transport.Range S c C T)
    {a K : ℝ} (ha : 0 < a) (hK : 0 ≤ K) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfC : HasCompactSupport f) (hSupp : ∀ r < a, f r = 0) (hD : ∀ r, |deriv f r| ≤ K) :
    Integrable (fun t => ∫ x in centralBand c C s S.scale t,
      commonCutoffRootCost S
        (fun x => deriv f (scalePrimitive S.scale t x/s) • (s⁻¹ • scalePrimitiveGradient S.scale t x)) x
      ∂weighted ρ) (logTime T) := by
  let H t x := f (scalePrimitive S.scale t x/s)
  let D t x := deriv f (scalePrimitive S.scale t x/s) •
    (if t ≤ S.U then s⁻¹ • scalePrimitiveGradient S.scale t x else 0)
  let τ := weighted ρ
  let μ := logTime T
  let F t x := commonCutoffRootCost S (D t) x
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  have hTU := (B.time (show T ∈ Ioc 0 T from ⟨B.hT,le_rfl⟩)).1
  have hTU' (t : ℝ) (ht : t ∈ Ioc 0 T) : t ≤ S.U := by linarith only [ht.1,(B.time ht).1]
  have hBorel := common_primitive_borel S B.hs
  have hDM : Measurable (Function.uncurry D) :=
    ((hf.continuous_deriv (by simp)).measurable.comp hBorel.1).smul hBorel.2
  have hH (t : ℝ) (ht : t ∈ Ioc 0 T) : VolumeHOne (H t) (D t) := by
    simpa only [H,D,ite_eq_left (hTU' t ht)] using volumeHOne_comp_smooth_compact
      (actual_common_normalized_primitive_HOne S B.hs ht.1 (B.time ht).1) hf hfC
  have hd₀ (r : ℝ) (hr : r < a) : deriv f r = 0 := by
    have hh : f =ᶠ[𝓝 r] fun _ : ℝ => 0 := by
      filter_upwards [Iio_mem_nhds hr] with z hz
      exact hSupp z hz
    exact ((hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq hh).deriv
  obtain ⟨δ,hδ,hVan⟩ := actual_common_primitive_cutoff_initial_zero S B.hs ha (deriv f) hd₀
  obtain ⟨L,hL,hLbd⟩ := actual_common_primitive_gradient_initial_bound S B.hs B.hT hTU
  let W := ∑ i ∈ S.indices,S.c i*(S.component i).M^4
  let M := ENNReal.ofReal (W*(K*(s⁻¹*L))^2)
  let J := Icc (min δ T) T
  have hJν : μ J < ⊤ := by
    have hδT := lt_min hδ B.hT
    have hJ : J = Icc (Real.exp (Real.log (min δ T))) (Real.exp (Real.log T)) := by
      rw [Real.exp_log hδT,Real.exp_log B.hT]
    rw [hJ,logTime_Icc_exp (Real.log_le_log hδT (min_le_right δ T)) (Real.exp_log B.hT).le]
    exact ENNReal.ofReal_lt_top
  have hDom : (∫⁻ t,∫⁻ x in centralBand c C s S.scale t,ENNReal.ofReal (F t x) ∂τ ∂μ) ≤
      ∫⁻ t,J.indicator (fun _ => M) t ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [Comparison.ae_time T] with t ht
    let V := centralBand c C s S.scale t
    by_cases hJ : t ∈ J
    · rw [Set.indicator_of_mem hJ]
      calc
        _ ≤ ∫⁻ _ in V,M ∂τ := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_of_ae (s := V) pair.2.2.1.2.1,
            ae_restrict_of_ae (s := V) (S.weight_bounded B.hs.le).2.2] with x hx hw
          apply ENNReal.ofReal_le_ofReal
          have hDx : ‖D t x‖ ≤ K*(s⁻¹*L) := by
            unfold D
            rw [ite_eq_left (hTU' t ht),norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg (inv_nonneg.mpr B.hs.le)]
            exact mul_le_mul (hD _) (mul_le_mul_of_nonneg_left (hLbd t ht x hx).2 (inv_nonneg.mpr B.hs.le))
              (mul_nonneg (inv_nonneg.mpr B.hs.le) (norm_nonneg _)) hK
          have hA := (pair.2.2.2 x hx).2.1.2.2.2.1 (D t x)
          have hN := (pair.2.2.2 x hx).2.1.2.2.1 (D t x)
          exact mul_le_mul hw (hA.trans (pow_le_pow_left₀ (norm_nonneg _) hDx 2)) hN
            (((S.weight_bounded B.hs.le).1 x).trans hw)
        _ ≤ M := by
          rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
          have hMass : τ V ≤ 1 := by
            have hMon : τ V ≤ τ univ := measure_mono (subset_univ V)
            simpa only [measure_univ] using hMon
          simpa only [mul_one] using mul_le_mul_right hMass M
    · rw [Set.indicator_of_notMem hJ]
      have htδ : t ≤ δ := by
        by_contra hnδ
        exact hJ ⟨(min_le_left δ T).trans (lt_of_not_ge hnδ).le,ht.2⟩
      have he : ∀ᵐ x ∂τ.restrict V, ENNReal.ofReal (F t x) = 0 := by
        filter_upwards [ae_restrict_of_ae (s := V) pair.2.2.1.2.1] with x hx
        have hz := hVan t ⟨ht.1,htδ⟩ x hx
        simp only [F,D,hz,zero_smul,commonCutoffRootCost,map_zero,inner_zero_left,mul_zero,ENNReal.ofReal_zero]
      rw [lintegral_congr_ae he,lintegral_zero]
  have hFin := hDom.trans_lt (by
    rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJν)
  refine (common_cutoff_root_energy_integrable B H D hDM hH hFin).congr ?_
  filter_upwards [Comparison.ae_time T] with t ht
  simp only [D,ite_eq_left (hTU' t ht)]

end YauGap.Geometry
