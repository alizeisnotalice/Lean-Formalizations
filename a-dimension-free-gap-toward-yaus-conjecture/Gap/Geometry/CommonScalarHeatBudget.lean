module

public import Gap.Geometry.CommonPrimitivePareto
public import Gap.Geometry.PhysicalAngularCurvature
public import Gap.Endpoint.CommonRestrictedBandHeat

/-! # The scalar bound for the real common truncated heat pairing -/

@[expose] public noncomputable section

open Filter MeasureTheory Set YauGap.Endpoint YauGap.Moving YauGap.Comparison YauGap.Transfer YauGap.Heat YauGap.Selection
open scoped ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem ofReal_integral_le_positive_lintegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : 0 ≤ᵐ[μ] f) : ENNReal.ofReal (∫ x,f x ∂μ) ≤ ∫⁻ x,ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · exact (ofReal_integral_eq_lintegral_ofReal hi hf).le
  · rw [integral_undef hi,ENNReal.ofReal_zero]
    exact zero_le

theorem actual_common_scalar_time_pair_le (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {F W : Amb n → ℝ} (hF : Charge F) (hW : Charge W) (hLaw : raw (ρ*W) ≤ S.law)
    {L : ℝ} (hL : 0 ≤ L) (hLU : L ≤ S.U) :
    ENNReal.ofReal (physicalRotationTimePair angularScalarAction hn 0 L (ρ*F) (ρ*W)) ≤
      ∫⁻ x, ENNReal.ofReal (F x)*(∫⁻ l in Ioo 0 L,ENNReal.ofReal (S.density l x)) ∂weighted ρ := by
  rw [physicalScalarTimePair_eq_heat hn p pair hL hF hW,intervalIntegral.integral_of_le hL,
    ← restrict_Ioo_eq_restrict_Ioc]
  let τ := weighted ρ
  let ν := volume.restrict (Ioo 0 L)
  let w := ρ*W
  let J l x := F x*heatApply (kernel n) l w x
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  have hSL : S.law ≪ τ := withDensity_absolutelyContinuous _ _
  have hSLs : ∀ᵐ y ∂S.law, ‖y‖ = Real.sqrt n := hSL.ae_le pair.2.2.1.2.1
  have hWLs : ∀ᵐ y ∂raw (ρ*W), ‖y‖ = Real.sqrt n :=
    (Measure.absolutelyContinuous_of_le hLaw).ae_le hSLs
  let : IsFiniteMeasure S.law := ⟨by
    apply ((S.law_bound hs.le) univ).trans_lt
    rw [smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  have hw := (rho_charge p pair).mul hW
  have hPos (l : ℝ) (hl : l ∈ Ioo 0 L) : 0 ≤ᵐ[τ] J l := by
    filter_upwards [pair.2.2.1.2.1] with x hx
    change 0 ≤ F x*heatApply (kernel n) l w x
    apply mul_nonneg (hF.pos x hx)
    rw [heat_raw hw hl.1]
    exact integral_nonneg_of_ae (hWLs.mono fun y hy => (kernel_positive hn hl.1 hx hy).le)
  have hPos' : ∀ᵐ l ∂ν, 0 ≤ ∫ x,J l x ∂τ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun l hl => integral_nonneg_of_ae (hPos l hl)
  refine (ofReal_integral_le_positive_lintegral hPos').trans ?_
  have hCmp : (∫⁻ l,ENNReal.ofReal (∫ x,J l x ∂τ) ∂ν) ≤
      ∫⁻ l,∫⁻ x, ENNReal.ofReal (F x)*ENNReal.ofReal (S.density l x) ∂τ ∂ν := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 L) measurableSet_Ioo] with l hl
    refine (ofReal_integral_le_positive_lintegral (hPos l hl)).trans ?_
    apply lintegral_mono_ae
    filter_upwards [pair.2.2.1.2.1] with x hx
    have hd := (measureHeat_mono hn hSLs hLaw hl.1 hx).trans
      (S.fixedHeat_le_density hs.le hx ⟨hl.1,hl.2.le.trans hLU⟩)
    rw [← heat_raw hw hl.1] at hd
    rw [← ENNReal.ofReal_mul (hF.pos x hx)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hd (hF.pos x hx))
  refine hCmp.trans_eq ?_
  have hm : Measurable (fun q : ℝ × Amb n => ENNReal.ofReal (F q.2)*ENNReal.ofReal (S.density q.1 q.2)) :=
    (hF.meas.ennreal_ofReal.comp measurable_snd).mul (S.density_joint_measurable hs.le).ennreal_ofReal
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro x
  have hxM : Measurable (fun l => ENNReal.ofReal (S.density l x)) :=
    ((S.density_joint_measurable hs.le).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  rw [lintegral_const_mul _ hxM]

end YauGap.Geometry
