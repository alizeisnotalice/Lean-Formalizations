module

public import Gap.Geometry.CommonBandHeatUniform
public import Gap.Geometry.CommonRawGradientCap
public import Gap.Moving.StressHeatSourceMoments

@[expose] public noncomputable section

open Filter MeasureTheory Set YauGap.Moving YauGap.Endpoint YauGap.Heat
open scoped ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonCorrectionMass (Q : CommonPhysicalSources hn p pair s ι) :=
  ∑ i ∈ Q.indices, Q.c i*(commonAuxiliaryCorrectionCoeff (Q.component i).ε*
    (Q.component i).M^2*‖weightedH2Value p (Q.component i).q‖^2)

theorem commonCorrectionMass_nonneg (Q : CommonPhysicalSources hn p pair s ι) :
    0 ≤ commonCorrectionMass Q := by
  unfold commonCorrectionMass
  apply Finset.sum_nonneg
  intro i hi
  have hC : 0 ≤ commonAuxiliaryCorrectionCoeff (Q.component i).ε := by
    unfold commonAuxiliaryCorrectionCoeff
    positivity
  exact mul_nonneg (Q.positive i hi).le (by positivity)

theorem common_restricted_source_bound (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {c C t l : ℝ} (hc : 0 < c) (hcc : c ≤ C) (ht : 0 < t)
    (hl : 0 < l) (htU : 2*t ≤ Q.U) (hsmall : C*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1)
    {f : Amb n → ℝ} (hi : Integrable f (weighted ρ)) (hf : 0 ≤ᵐ[weighted ρ] f) :
    let σ := Q.law.restrict (centralBand c C s Q.scale t)
    let K := (24*C*Real.exp 1935000)*(s/t)*max 1 ((t/l)^(3/4:ℝ))
    (∫ x,stressHeatApply (weighted ρ) f l x ∂σ) ≤ K*(∫ y,f y ∂weighted ρ) := by
  intro σ K
  let τ := weighted ρ
  let ν := τ.withDensity (fun y => ENNReal.ofReal (f y))
  have hνM : ν univ = ENNReal.ofReal (∫ y,f y ∂τ) := by
    unfold ν
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi hf]
  let : IsFiniteMeasure ν := ⟨by rw [hνM]; exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure Q.law := ⟨(Q.law_mass_sq_budget hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n := ae_restrict_of_ae
    ((withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1)
  have hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n :=
    (withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1
  have h := integral_measureHeat_le_of_density hn hσ hν hl
    (hν.mono fun y hy => common_band_heat_uniform Q hs hc hcc ht hl htU hsmall hy)
  rw [hνM,ENNReal.toReal_ofReal (integral_nonneg_of_ae hf)] at h
  simpa only [stressHeatApply_eq_measureHeat_of_density hi.aestronglyMeasurable hf] using h

theorem common_correction_band_mass (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {c C t l : ℝ} (hc : 0 < c) (hcc : c ≤ C) (ht : 0 < t)
    (hl : l ∈ Ioc 0 Q.U) (htU : 2*t ≤ Q.U) (hsmall : C*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1) :
    let σ := Q.law.restrict (centralBand c C s Q.scale t)
    let K := (24*C*Real.exp 1935000)*(s/t)*max 1 ((t/l)^(3/4:ℝ))
    (∫ x,commonHeatedCorrection Q l x ∂σ) ≤ K*(commonCorrectionMass Q*l^4) := by
  intro σ K
  obtain ⟨hi,h₀,h⟩ := Q.correction_integral_bound hl
  have hK : 0 ≤ K := by
    have hC := hc.trans_le hcc
    exact mul_nonneg (by positivity) (zero_le_one.trans (le_max_left _ _))
  exact (common_restricted_source_bound Q hs hc hcc ht hl.1 htU hsmall hi h₀).trans
    (mul_le_mul_of_nonneg_left h hK)

theorem common_raw_band_mass (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {c C t l : ℝ} (hc : 0 < c) (hcc : c ≤ C) (ht : 0 < t)
    (hl : l ∈ Ioc 0 Q.U) (htU : 2*t ≤ Q.U) (hsmall : C*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1) :
    let σ := Q.law.restrict (centralBand c C s Q.scale t)
    let K := (24*C*Real.exp 1935000)*(s/t)*max 1 ((t/l)^(3/4:ℝ))
    (∫ x,Q.raw l x ∂σ) ≤ K*((∫ x,Q.weight x ∂weighted ρ)+commonCorrectionMass Q*l^4) := by
  intro σ K
  obtain ⟨hi,h₀,h⟩ := Q.correction_integral_bound hl
  have hWi := commonWeight_integrable Q hs.le
  have hW₀ := (Q.weight_bounded hs.le).1
  have hK : 0 ≤ K := by
    have hC := hc.trans_le hcc
    exact mul_nonneg (by positivity) (zero_le_one.trans (le_max_left _ _))
  rw [Q.raw_eq_density hl]
  simp_rw [Q.density_eq_stressHeat hs.le hl]
  refine (common_restricted_source_bound Q hs hc hcc ht hl.1 htU hsmall (hWi.add hi)
    (h₀.mono fun y hy => add_nonneg (hW₀ y) hy)).trans ?_
  change K*(∫ x,Q.weight x+Q.correction l x ∂weighted ρ) ≤ _
  rw [integral_add hWi hi]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h) hK

end YauGap.Geometry
