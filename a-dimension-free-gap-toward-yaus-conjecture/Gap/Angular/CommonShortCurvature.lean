module

public import Gap.Angular.CommonShortScaleW20
public import Gap.Geometry.CommonPositivePrimitiveTime
public import Gap.Moving.ActualAngularCurvature

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery YauGap.Comparison YauGap.Heat

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem common_short_masked_source_le (Q : CommonPhysicalSources hn p pair s ι)
    {c C T t : ℝ} (B : Transport.Range Q c C T) {F W : Amb n → ℝ}
    (m : MaskAt (centralBand c C s Q.scale t) 1 F) (hW : Charge W) (hLaw : raw (ρ*W) = Q.law) :
    raw (ρ*(W*F)) ≤ Q.law.restrict (centralBand c C s Q.scale t) := by
  let S := centralBand c C s Q.scale t
  have hS : MeasurableSet S := Transport.band_measurable Q B.hs.le c C t
  have hR : ∀ᵐ x ∂Q.law, ‖x‖ = Real.sqrt n := hLaw ▸ raw_support (ρ*W)
  have he : Q.law.restrict S = Q.law.withDensity (S.indicator (fun _ ↦ (1:ℝ≥0∞))) := by
    rw [withDensity_indicator hS,withDensity_const,one_smul]
  change raw (ρ*(W*F)) ≤ Q.law.restrict S
  rw [← mul_assoc,raw_mul ((rho_charge p pair).mul hW) m.meas,hLaw,he]
  apply withDensity_mono
  filter_upwards [hR] with x hx
  by_cases hX : x ∈ S
  · rw [indicator_of_mem hX]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (m.sup x hx)
  · rw [indicator_of_notMem hX,m.van x hx hX,ENNReal.ofReal_zero]

set_option maxHeartbeats 1800000 in
/-- Curvature at every short fraction is bounded by the same absolutely
integrated positive physical primitive. -/
theorem common_short_curvature_budget (Q : CommonPhysicalSources hn p pair s ι)
    {c C T : ℝ} (B : Transport.Range Q c C T) {F : ℝ → Amb n → ℝ}
    (m : CommonMask Q c C T 1 F) {W : Amb n → ℝ} (hW : Charge W) (hLaw : raw (ρ*W) = Q.law)
    (L : ℝ → ℝ) :
    (∫⁻ t,(∫⁻ l in Ioo 0 (L t), ENNReal.ofReal (timeKernel t l*
      |actualAngularCurvature (ρ := ρ) (A := A) hn l (W*F t) (commonRetainedWeight Q W t)|)) ∂logTime T) ≤
    ENNReal.ofReal (commonPositivePrimitiveConstant c C*s)*Q.law univ := by
  let σ t := Q.law.restrict (centralBand c C s Q.scale t)
  let τ := logTime T
  let ν := Q.law
  let : IsFiniteMeasure ν := ⟨(Q.law_mass_sq_budget B.hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n := by
    change ∀ᵐ x ∂Q.law, _
    rw [← hLaw]
    exact raw_support _
  have hPt (t l : ℝ) (ht : t ∈ Ioc 0 T) (hl : 0 < l) :
      ENNReal.ofReal |actualAngularCurvature (ρ := ρ) (A := A) hn l (W*F t) (commonRetainedWeight Q W t)| ≤
        ∫⁻ x,positiveHeatSource ν l x ∂σ t := by
    let J := commonRetainedWeight Q W t
    let μ := raw (ρ*J)
    let ξ := raw (ρ*(W*F t))
    obtain ⟨_,hJ,_,_,hμ,_⟩ := common_cutoff_charges Q B.hs ht.1 hW hLaw
    have hM := (rho_charge p pair).mul hJ
    have hX := (rho_charge p pair).mul (hW.mul (m.mask t ht).charge)
    let : IsFiniteMeasure μ := hM.finite
    let : IsFiniteMeasure ξ := hX.finite
    have hξ : ξ ≤ σ t := common_short_masked_source_le Q B (m.mask t ht) hW hLaw
    refine (ENNReal.ofReal_le_ofReal (actual_angular_curvature_pointwise hn p pair hl
      (hW.mul (m.mask t ht).charge) hJ)).trans ?_
    change ENNReal.ofReal (∫ x,measureHeat μ l x ∂ξ) ≤ _
    rw [← positiveHeatSource_inner_exchange hn (raw_support (ρ*J)) (raw_support (ρ*(W*F t))) hl]
    exact (lintegral_mono (fun x ↦ lintegral_mono' hμ le_rfl)).trans (lintegral_mono' hξ le_rfl)
  have hAll (t : ℝ) (ht : t ∈ Ioc 0 T) :
      (∫⁻ l in Ioo 0 (L t),ENNReal.ofReal (timeKernel t l*
        |actualAngularCurvature (ρ := ρ) (A := A) hn l (W*F t) (commonRetainedWeight Q W t)|)) ≤
        ∫⁻ x,positiveStressPrimitive ν t x ∂σ t := by
    have hk : Measurable (fun l ↦ ENNReal.ofReal (timeKernel t l)) := by unfold timeKernel; fun_prop
    have hJ : Measurable (fun z : ℝ×Amb n ↦ ENNReal.ofReal (timeKernel t z.1)*positiveHeatSource ν z.1 z.2) :=
      (hk.comp measurable_fst).mul (positiveHeatSource_measurable hn ν)
    calc
      _ ≤ ∫⁻ l in Ioo 0 (L t),ENNReal.ofReal (timeKernel t l)*(∫⁻ x,positiveHeatSource ν l x ∂σ t) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
        have hK : 0 ≤ timeKernel t l := le_min zero_le_one (pow_nonneg (div_nonneg ht.1.le hl.1.le) _)
        rw [ENNReal.ofReal_mul hK]
        exact mul_le_mul_right (hPt t l ht hl.1) _
      _ ≤ ∫⁻ l in Ioi (0:ℝ),ENNReal.ofReal (timeKernel t l)*(∫⁻ x,positiveHeatSource ν l x ∂σ t) :=
        lintegral_mono_set Ioo_subset_Ioi_self
      _ = _ := by
        have hE (l : ℝ) : ENNReal.ofReal (timeKernel t l)*(∫⁻ x,positiveHeatSource ν l x ∂σ t) =
            ∫⁻ x,ENNReal.ofReal (timeKernel t l)*positiveHeatSource ν l x ∂σ t := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp_rw [hE]
        change (∫⁻ l in Ioi (0:ℝ),∫⁻ x,ENNReal.ofReal (timeKernel t l)*positiveHeatSource ν l x ∂σ t) =
          ∫⁻ x,(∫⁻ l in Ioi (0:ℝ),ENNReal.ofReal (timeKernel t l)*positiveHeatSource ν l x) ∂σ t
        exact lintegral_lintegral_swap hJ.aemeasurable
  exact (lintegral_mono_ae ((ae_time T).mono hAll)).trans
    (common_positive_primitive_pair_time Q B.hs B.hc B.hcc B.hT B.hU B.small hν)

end YauGap.Geometry
