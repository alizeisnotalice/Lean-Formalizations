module
public import Gap.Recovery.RecoveryBracketCauchy

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter
open scoped ENNReal

/-- Product-measure Cauchy bound for the actual first mixed pairing. -/
theorem actual_m13_product_cauchy {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {a b q : X×Y → ℝ} (ha : Measurable a) (hb : Measurable b) (hq : Measurable q)
    (ha₀ : 0 ≤ᵐ[μ.prod ν] a) (hb₀ : 0 ≤ᵐ[μ.prod ν] b)
    (hPair : ∀ᵐ z∂μ.prod ν, |q z| ≤ Real.sqrt (a z)*Real.sqrt (b z))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hA' : (∫⁻ x,∫⁻ y,ENNReal.ofReal (a (x,y)) ∂ν ∂μ) ≤ ENNReal.ofReal A)
    (hB' : (∫⁻ x,∫⁻ y,ENNReal.ofReal (b (x,y)) ∂ν ∂μ) ≤ ENNReal.ofReal B) :
    Integrable q (μ.prod ν) ∧
      |∫ x,∫ y,q (x,y) ∂ν ∂μ| ≤ Real.sqrt A*Real.sqrt B := by
  let σ := μ.prod ν
  have haB : (∫⁻z,ENNReal.ofReal (a z) ∂σ) ≤ ENNReal.ofReal A := by
    rw [lintegral_prod _ ha.ennreal_ofReal.aemeasurable]; exact hA'
  have hbB : (∫⁻z,ENNReal.ofReal (b z) ∂σ) ≤ ENNReal.ofReal B := by
    rw [lintegral_prod _ hb.ennreal_ofReal.aemeasurable]; exact hB'
  have hCS := lintegral_recovery_sqrt_mul_le σ ha hb ha₀ hb₀ hA hB haB hbB
  have hQ : (∫⁻ z,ENNReal.ofReal |q z| ∂σ) ≤ ENNReal.ofReal (Real.sqrt A*Real.sqrt B) :=
    (lintegral_mono_ae (hPair.mono fun z hz => ENNReal.ofReal_le_ofReal hz)).trans hCS
  have hqi : Integrable q σ := by
    apply integrable_norm_iff hq.aestronglyMeasurable |>.mp
    have hN : Integrable (fun z=>|q z|) σ :=
      ⟨(continuous_abs.measurable.comp hq).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun z=>abs_nonneg (q z)))).2
        (hQ.trans_lt ENNReal.ofReal_lt_top)⟩
    simpa only [Real.norm_eq_abs] using hN
  refine ⟨hqi,?_⟩
  rw [←integral_prod q hqi]
  have hN := norm_integral_le_integral_norm (μ:=σ) q
  simp only [Real.norm_eq_abs] at hN
  refine hN.trans ?_
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).1
  rw [ofReal_integral_eq_lintegral_ofReal (by simpa only [Real.norm_eq_abs] using hqi.norm) (ae_of_all _ (fun z=>abs_nonneg (q z)))]
  exact hQ

end YauGap.Recovery
