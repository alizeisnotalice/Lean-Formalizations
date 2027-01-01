module
public import Gap.Recovery.Section10.ActualM13ProductCauchy
public import Gap.Recovery.Section10.ActualM13RetainedTime
public import Gap.Angular.CommonShortSignedBudget
public import Gap.Geometry.CommonSquarePhysicalJet

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Geometry Endpoint Moving Selection Heat Transport Comparison Filter Function
open scoped ENNReal NNReal InnerProductSpace Topology ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 2200000 in
/-- Actual first mixed integral is paid by the original square-cutoff
Fisher energy and the retained primitive's physical stress energy. -/
theorem actual_m13_first_mixed (Q : CommonPhysicalSources hn p pair s ι)
    {c C T η : ℝ} (B : Transport.Range Q c C T) (hη : η ∈ Ioc 0 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f)
    (hF : ∀ z,|f z|≤1) (hSupp : ∀ z∉Icc c C,f z=0)
    {W : Amb n → ℝ} (hW : Charge W) (hWL : W =ᵐ[weighted ρ] Q.weight)
    {K L : ℝ} (hK : 0≤K) (hL : 0≤L)
    (hFB : (∫⁻t,∫⁻x,ENNReal.ofReal (commonCutoffFisher Q (commonScaleFactor Q f t)
      (commonScaleFactorGrad Q f t) x) ∂weighted ρ ∂logTime T) ≤ ENNReal.ofReal K)
    (hRB : (∫⁻t,∫⁻x,ENNReal.ofReal (Q.weight x*commonScaleFactor Q (f^2) t x*
      ⟪A x (stressHeatPrimitiveGradient (weighted ρ) (commonRetainedWeight Q W t) t (η*t) x),
      stressHeatPrimitiveGradient (weighted ρ) (commonRetainedWeight Q W t) t (η*t) x⟫_ℝ)
      ∂weighted ρ ∂logTime T) ≤ ENNReal.ofReal L) :
    |∫t,∫x,⟪commonScaleChargeJet Q (f^2) t x,A x
        (stressHeatPrimitiveGradient (weighted ρ) (commonRetainedWeight Q W t) t (η*t) x)⟫_ℝ
        ∂weighted ρ ∂logTime T| ≤ Real.sqrt K*Real.sqrt L := by
  let τ := weighted ρ
  let μ := logTime T
  let _ : IsProbabilityMeasure τ := pair.2.2.1.1
  obtain ⟨g,d,hgm,hdm,hJ,hJS,hgE,hdE,hZero⟩ :=
    actual_common_square_physical_jet B hf hfC hF hSupp
  obtain ⟨U,V,hU,hV,hUE,hVE⟩ := actual_m13_primitive_borel Q B (η:=η) hW hWL
  let P z := U z-V z
  let a (z:ℝ×Amb n) := ⟪A z.2 (d z.1 z.2),d z.1 z.2⟫_ℝ/g z.1 z.2
  let b (z:ℝ×Amb n) := g z.1 z.2*⟪A z.2 (P z),P z⟫_ℝ
  let q (z:ℝ×Amb n) := ⟪d z.1 z.2,A z.2 (P z)⟫_ℝ
  have hC : Continuous (fun z:End n×Amb n => z.1 z.2) := continuous_fst.clm_apply continuous_snd
  have hAm : Measurable (fun z:ℝ×Amb n=>A z.2) := pair.2.1.continuous.measurable.comp measurable_snd
  have hPm : Measurable P := hU.sub hV
  have ha : Measurable a := ((hC.measurable.comp (hAm.prodMk hdm)).inner hdm).div hgm
  have hb : Measurable b := hgm.mul ((hC.measurable.comp (hAm.prodMk hPm)).inner hPm)
  have hq : Measurable q := hdm.inner (hC.measurable.comp (hAm.prodMk hPm))
  have hRow (t:ℝ)(ht:t∈Ioc 0 T) : ∀ᵐ x∂τ,
      0≤a (t,x) ∧ 0≤b (t,x) ∧ |q (t,x)|≤Real.sqrt (a (t,x))*Real.sqrt (b (t,x)) := by
    filter_upwards [hgE t ht,hdE t ht,pair.2.2.1.2.1] with x hg hd hx
    let α := commonScaleFactor Q f t x
    have hG : 0≤g t x := hg ▸ mul_nonneg ((Q.weight_bounded B.hs.le).1 x) (sq_nonneg _)
    have hPos := (pair.2.2.2 x hx).2.1.2.2.1
    have hSym := (pair.2.2.2 x hx).2.1.2.1
    have hD0 : g t x=0 → d t x=0 := by
      intro hz
      rw [hg] at hz
      rcases mul_eq_zero.mp hz with hw|hz
      · rw [hd,hw,Transport.commonGradient_zero Q hw]; simp
      · have eq := sq_eq_zero_iff.mp hz
        rw [hd,eq]; simp
    exact ⟨div_nonneg (hPos _) hG,mul_nonneg hG (hPos _),
      stress_mixed_weighted_le hSym hPos hG (d t x) (P (t,x)) hD0⟩
  have ha₀ : 0≤ᵐ[μ.prod τ] a := (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const ha)).2
    ((ae_time T).mono fun t ht=>(hRow t ht).mono fun x hx=>hx.1)
  have hb₀ : 0≤ᵐ[μ.prod τ] b := (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hb)).2
    ((ae_time T).mono fun t ht=>(hRow t ht).mono fun x hx=>hx.2.1)
  have hPairSet : MeasurableSet {z:ℝ×Amb n| |q z|≤Real.sqrt (a z)*Real.sqrt (b z)} :=
    measurableSet_le (continuous_abs.measurable.comp hq)
      ((Real.continuous_sqrt.measurable.comp ha).mul (Real.continuous_sqrt.measurable.comp hb))
  have hPair : ∀ᵐ z∂μ.prod τ, |q z|≤Real.sqrt (a z)*Real.sqrt (b z) :=
    (Measure.ae_prod_iff_ae_ae hPairSet).2 ((ae_time T).mono fun t ht=>(hRow t ht).mono fun x hx=>hx.2.2)
  have hAB : (∫⁻t,∫⁻x,ENNReal.ofReal (a (t,x))∂τ∂μ) ≤ ENNReal.ofReal K := by
    refine (lintegral_mono_ae ((ae_time T).mono fun t ht => lintegral_mono_ae ?_)).trans hFB
    filter_upwards [hgE t ht,hdE t ht] with x hg hd
    unfold a commonCutoffFisher
    dsimp only
    rw [hg,hd]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (mul_nonneg ((Q.weight_bounded B.hs.le).1 x) (sq_nonneg _)))
  have hRW (t:ℝ):commonRetainedWeight Q W t =ᵐ[τ] commonRetainedWeight Q Q.weight t := by
    filter_upwards [hWL] with x hx
    unfold commonRetainedWeight; rw [hx]
  have hRE (t:ℝ)(ht:t∈Ioc 0 T)(x:Amb n)(hx:‖x‖=Real.sqrt n):
      P (t,x)=stressHeatPrimitiveGradient τ (commonRetainedWeight Q W t) t (η*t) x := by
    unfold P
    rw [hUE t ht,hVE t ht,stressHeatPrimitiveGradient_congr (hRW t)]
    rw [common_retained_omitted_primitive_gradient hn Q B.hs ht.1 (B.time ht).1 (mul_pos hη.1 ht.1) hx]
    abel
  have hBB : (∫⁻t,∫⁻x,ENNReal.ofReal (b (t,x))∂τ∂μ) ≤ ENNReal.ofReal L := by
    refine (lintegral_congr_ae ((ae_time T).mono fun t ht => lintegral_congr_ae ?_)).trans_le hRB
    filter_upwards [hgE t ht,pair.2.2.1.2.1] with x hg hx
    unfold b
    rw [hg,hRE t ht x hx,(commonScaleFactor_sq Q hf (t:=t) x).1]
  obtain ⟨hInt,hMixed⟩ := actual_m13_product_cauchy μ τ ha hb hq ha₀ hb₀ hPair hK hL hAB hBB
  have he (t:ℝ)(ht:t∈Ioc 0 T): (∫x,q (t,x)∂τ) = ∫x,⟪commonScaleChargeJet Q (f^2) t x,A x
      (stressHeatPrimitiveGradient τ (commonRetainedWeight Q W t) t (η*t) x)⟫_ℝ ∂τ := by
    apply integral_congr_ae
    filter_upwards [hdE t ht,pair.2.2.1.2.1] with x hd hx
    unfold q commonScaleChargeJet
    rw [hd,hRE t ht x hx,(commonScaleFactor_sq Q hf (t:=t) x).1,(commonScaleFactor_sq Q hf (t:=t) x).2]
  rw [←integral_congr_ae ((ae_time T).mono he)]
  exact hMixed

end YauGap.Recovery
