module

public import Gap.Angular.CommonShortCurvature
public import Gap.Angular.ActualW20CurvatureReal
public import Gap.Geometry.CommonInitialRealW20

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery YauGap.Comparison YauGap.Heat

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1300000 in
/-- The actual curvature integral at a variable upper time is Borel
and has the absolute logarithmic-time budget. -/
theorem common_short_curvature_real (Q : CommonPhysicalSources hn p pair s ι)
    {c C T : ℝ} (B : Transport.Range Q c C T) {F : ℝ → Amb n → ℝ}
    (m : CommonMask Q c C T 1 F) {W : Amb n → ℝ} (hW : Charge W) (hLaw : raw (ρ*W) = Q.law)
    (L : ℝ → ℝ) (hLm : Measurable L) :
    let K t := ∫ l in Ioo 0 (L t),timeKernel t l*
      actualAngularCurvature (ρ := ρ) (A := A) hn l (W*F t) (commonRetainedWeight Q W t)
    Measurable K ∧ Integrable K (logTime T) ∧
      (∫ t,|K t| ∂logTime T) ≤ commonPositivePrimitiveConstant c C*s*(Q.law univ).toReal := by
  intro K
  let G t := W*F t
  let H := commonRetainedWeight Q W
  let M (z : ℝ×ℝ) := timeKernel z.1 z.2*actualAngularCurvature (ρ := ρ) (A := A) hn z.2 (G z.1) (H z.1)
  let S := {z : ℝ×ℝ | 0 < z.2 ∧ z.2 < L z.1}
  have hGm : Measurable (Function.uncurry G) := (hW.meas.comp measurable_snd).mul m.meas
  have hHm : Measurable (Function.uncurry H) := common_retained_charge_measurable Q B.hs hW
  have hk : Measurable (fun z : ℝ×ℝ ↦ timeKernel z.1 z.2) := by unfold timeKernel; fun_prop
  have hM : Measurable M := hk.mul (actualAngularCurvature_borel hn pair hGm hHm)
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (hLm.comp measurable_fst))
  have hMm := ((hM.indicator hS).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hMe (t : ℝ) : (∫ l,S.indicator M (t,l)) = K t := by
    change _ = ∫ l in Ioo 0 (L t),M (t,l)
    rw [← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    exact ae_of_all _ fun l ↦ by
      change S.indicator M (t,l) = _
      by_cases hl : l ∈ Ioo 0 (L t)
      · rw [indicator_of_mem (show (t,l) ∈ S from hl),indicator_of_mem hl]
      · rw [indicator_of_notMem (show (t,l) ∉ S from hl),indicator_of_notMem hl]
  have hKm : Measurable K := (funext hMe) ▸ hMm
  have hPt (t : ℝ) (ht : t ∈ Ioc 0 T) : ENNReal.ofReal |K t| ≤
      ∫⁻ l in Ioo 0 (L t),ENNReal.ofReal (timeKernel t l*|actualAngularCurvature (ρ := ρ) (A := A) hn l (G t) (H t)|) := by
    have he := norm_integral_le_lintegral_norm (μ := volume.restrict (Ioo 0 (L t))) (fun l ↦ M (t,l))
    change ‖K t‖ ≤ _ at he
    have hb := (ENNReal.ofReal_le_ofReal he).trans ENNReal.ofReal_toReal_le
    rw [Real.norm_eq_abs] at hb
    refine hb.trans_eq (lintegral_congr_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    have hK₀ : 0 ≤ timeKernel t l := le_min zero_le_one (pow_nonneg (div_nonneg ht.1.le hl.1.le) _)
    simp only [M,Real.norm_eq_abs,abs_mul,abs_of_nonneg hK₀]
  have hBound := (lintegral_mono_ae ((ae_time T).mono hPt)).trans
    (common_short_curvature_budget Q B m hW hLaw L)
  let R := commonPositivePrimitiveConstant c C*s
  have hR : 0 ≤ R := by
    have := B.hs
    have := B.hc.trans_le B.hcc
    have := commonGaussianOccupationConstant_nonneg B.hc B.hcc
    unfold R commonPositivePrimitiveConstant
    positivity
  have hfin : Q.law univ < ⊤ := (Q.law_mass_sq_budget B.hs.le).trans_lt ENNReal.ofReal_lt_top
  have hKi : Integrable K (logTime T) := by
    refine ⟨hKm.aestronglyMeasurable,?_⟩
    change (∫⁻ t,‖K t‖ₑ ∂logTime T) < ⊤
    simp only [Real.eNorm_eq_ofReal_abs]
    exact hBound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  have hE := ofReal_integral_eq_lintegral_ofReal hKi.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
  refine ⟨hKm,hKi,(ENNReal.ofReal_le_ofReal_iff (mul_nonneg hR ENNReal.toReal_nonneg)).mp ?_⟩
  rw [hE,ENNReal.ofReal_mul hR,ENNReal.ofReal_toReal hfin.ne]
  exact hBound

end YauGap.Geometry
