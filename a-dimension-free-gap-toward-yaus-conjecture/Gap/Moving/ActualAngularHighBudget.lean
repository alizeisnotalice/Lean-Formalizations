module

public import Gap.Moving.ActualAngularMaskedBound
public import Gap.Moving.HighSourceMoment
public import Gap.Moving.ActualAngularTailBudget

@[expose] public noncomputable section

open MeasureTheory Set Filter Function Metric
open scoped ENNReal

namespace YauGap.Moving

open YauGap.Heat YauGap.Selection YauGap.Geometry YauGap.Comparison

private theorem measureHeat_integrable_pairing {n : ℕ} {μ ν : Measure (Amb n)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hn : 0 < n)
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n) (hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n)
    {l : ℝ} (hl : 0 < l) : Integrable (measureHeat μ l) ν := by
  let S := sphere (0 : Amb n) (Real.sqrt n)
  have hν' : ∀ᵐ x ∂ν, x ∈ S := hν.mono (fun x hx => by simpa only [S,mem_sphere,dist_zero_right] using hx)
  have he : measureHeat μ l = weightedHeatDensity (kernel n) μ (fun _ => 1) l := by
    funext y
    simp only [measureHeat,weightedHeatDensity,mul_one]
  have hC := (weightedHeatDensity_smooth hn hμ hl (contDiff_const (c := (1 : ℝ)))).continuous
  rw [he,← Measure.restrict_eq_self_of_ae_mem hν']
  exact hC.continuousOn.integrableOn_compact (isCompact_sphere _ _)

set_option maxHeartbeats 1100000 in
/-- Both genuine angular forms pair a masked central source with a
second source at cost at most the corresponding positive scalar pairing. -/
theorem actual_masked_angles_le_scalar_pairing {n : ℕ} {ρ F W H : Amb n → ℝ}
    {A : Amb n → End n} {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M c C T) {t l D : ℝ}
    (ht : t ∈ Ioc 0 T) (hl : 0 < l) (hW : Charge W) (hH : Charge H)
    (hLaw : raw (ρ*W) = B.law) (m : MaskAt (B.central t) D F) :
    let ν := raw (ρ*H)
    let C₁ := D*(∫ y, measureHeat ν l y ∂B.law.restrict (B.central t))
    RoundNormal.angularI n hn ρ A l ((W*F) ∘ radial n) (H ∘ radial n) ∈ Icc 0 C₁ ∧
    RoundNormal.angularIHat n hn ρ A l ((W*F) ∘ radial n) (H ∘ radial n) ∈ Icc 0 C₁ := by
  let ν := raw (ρ*H)
  let μ := raw (ρ*(W*F))
  let σ := B.law.restrict (B.central t)
  have hμ : Charge (ρ*(W*F)) := (rho_charge B.p pair).mul (hW.mul m.charge)
  have hν : Charge (ρ*H) := (rho_charge B.p pair).mul hH
  let : IsFiniteMeasure ν := hν.finite
  let : IsFiniteMeasure μ := hμ.finite
  let : IsFiniteMeasure B.law := B.finite
  let : IsFiniteMeasure σ := by dsimp only [σ]; infer_instance
  have hS : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n :=
    ae_restrict_of_ae (obstacleMeasure_support B.p pair B.u b)
  have hBound : (∫ y, measureHeat ν l y ∂μ) ≤ D*(∫ y, measureHeat ν l y ∂σ) := by
    rw [integral_measureHeat_swap hn (raw_support _) (raw_support _) hl,
      integral_measureHeat_swap hn hS (raw_support _) hl,← integral_const_mul]
    apply integral_mono_ae (measureHeat_integrable_pairing hn (raw_support _) (raw_support _) hl)
      ((measureHeat_integrable_pairing hn hS (raw_support _) hl).const_mul D)
    filter_upwards [raw_support (ρ*H)] with y hy
    have hh := B.mask_heat ht ((rho_charge B.p pair).mul hW) hLaw m hl hy
    rw [mul_assoc,heat_raw hμ hl] at hh
    exact hh
  obtain ⟨h₁,h₂⟩ := actual_angles_le_scalar hn B.p pair hl (hW.mul m.charge) hH
  have hE := actual_scalar_pairing_raw B.p pair hl (hW.mul m.charge) hH
  change _ = (∫ y, measureHeat ν l y ∂μ) at hE
  exact ⟨⟨h₁.1,h₁.2.trans (hE.trans_le hBound)⟩,⟨h₂.1,h₂.2.trans (hE.trans_le hBound)⟩⟩

set_option maxHeartbeats 1300000 in
/-- On the true high omitted source the short-time Pareto angular cost
has the same arbitrary time power as the positive scalar source moment. -/
theorem actual_high_angular_time_budget {n : ℕ} {ρ F W H : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M c C T) {t D : ℝ}
    (ht : t ∈ Ioc 0 T) (ht₁ : t ≤ 1) (hCut : 2*cutoffTime t ≤ ε^2/32)
    (N : ℕ) (hN : (10^9 : ℝ)*((N:ℝ)+1) ≤ -Real.log t) (hLog : Real.log C ≤ 3*(-Real.log t))
    (hW : Charge W) (hH : Charge H) (hLaw : raw (ρ*W) = B.law) (m : MaskAt (B.central t) D F)
    (hHigh : ∀ᵐ y ∂raw (ρ*H), (t^18)⁻¹ ≤ B.scale t y/s) :
    let I := fun l => RoundNormal.angularI n hn ρ A l ((W*F) ∘ radial n) (H ∘ radial n)
    let J := fun l => RoundNormal.angularIHat n hn ρ A l ((W*F) ∘ radial n) (H ∘ radial n)
    let C₁ := 192*C*Real.exp 1935000+bandHeatConstant C
    let P := ((raw (ρ*H)) univ).toReal
    (∫⁻ l in Ioc t (cutoffTime t), ENNReal.ofReal (movingHeatTimeDensity t l*(I l+J l))) ≤
      ENNReal.ofReal (192*D*(C₁*(s/t)*t^N*P*(1/(5/4)+1/96))) := by
  let ν := raw (ρ*H)
  let σ := B.law.restrict (B.central t)
  let S := fun l => ∫ y, measureHeat ν l y ∂σ
  let I := fun l => RoundNormal.angularI n hn ρ A l ((W*F) ∘ radial n) (H ∘ radial n)
  let J := fun l => RoundNormal.angularIHat n hn ρ A l ((W*F) ∘ radial n) (H ∘ radial n)
  have hν : Charge (ρ*H) := (rho_charge B.p pair).mul hH
  let : IsFiniteMeasure ν := hν.finite
  let : IsFiniteMeasure B.law := B.finite
  let : IsFiniteMeasure σ := by dsimp only [σ]; infer_instance
  have hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n :=
    ae_restrict_of_ae (obstacleMeasure_support B.p pair B.u b)
  have hSC (l : ℝ) (hl : 0 < l) : 0 ≤ S l := by
    apply integral_nonneg_of_ae
    filter_upwards [hσ] with y hy
    apply integral_nonneg_of_ae
    filter_upwards [raw_support (ρ*H)] with x hx
    exact (kernel_positive hn hl hy hx).le
  let Q := fun l => ENNReal.ofReal ((timeKernel t l/l)*S l)
  have hQ : Measurable Q := by
    have hK : Measurable (fun l : ℝ => timeKernel t l/l) := by unfold timeKernel; fun_prop
    have hS : Measurable S := by
      let K := fun z : ℝ × Amb n => measureHeat ν z.1 z.2
      have hK : Measurable K := by
        have hc : Measurable (fun z : (ℝ × Amb n) × Amb n => kernel n z.1.1 z.1.2 z.2) :=
          (YauGap.Endpoint.measurable_round_kernel n).comp (measurable_fst.fst.prodMk
            (measurable_fst.snd.prodMk measurable_snd))
        exact hc.stronglyMeasurable.integral_prod_right'.measurable
      exact hK.stronglyMeasurable.integral_prod_right'.measurable
    exact (hK.mul hS).ennreal_ofReal
  have hB (l : ℝ) (hl : l ∈ Ioc t (cutoffTime t)) :
      ENNReal.ofReal (movingHeatTimeDensity t l*(I l+J l)) ≤ ENNReal.ofReal (192*D)*Q l := by
    have hl₀ := ht.1.trans hl.1
    obtain ⟨hI,hJ⟩ := actual_masked_angles_le_scalar_pairing B ht hl₀ hW hH hLaw m
    have hD : 0 ≤ 192*D := mul_nonneg (by norm_num) m.hd
    have hK : 0 ≤ timeKernel t l/l := div_nonneg
      (le_min zero_le_one (pow_nonneg (div_nonneg ht.1.le hl₀.le) _)) hl₀.le
    have he : movingHeatTimeDensity t l = 96*(timeKernel t l/l) := by
      rw [movingHeatTimeDensity,timeKernel_eq_power ht.1.le hl₀ hl.1.le,div_pow,pow_succ l 96]
      ring
    change _ ≤ ENNReal.ofReal (192*D)*ENNReal.ofReal ((timeKernel t l/l)*S l)
    rw [he,← ENNReal.ofReal_mul hD]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (96*(timeKernel t l/l))*((D*S l)+(D*S l)) :=
        mul_le_mul_of_nonneg_left (add_le_add hI.2 hJ.2) (by positivity)
      _ = (192*D)*(timeKernel t l/l*S l) := by ring
  have hSub : Ioc t (cutoffTime t) ⊆ Ioc 0 (cutoffTime t) :=
    fun _ hl => ⟨ht.1.trans hl.1,hl.2⟩
  have hm := actual_high_band_heat_source_moment hn B.p pair B.hs B.hε B.hb B.hM B.u B.q B.hq
    B.hq₀ B.hu B.hc B.hcc ht.1 (B.small ht).1 (B.small ht).2 hCut N hN hLog
    (raw_support (ρ*H)) (a := 0) (by norm_num) (by norm_num) hHigh
  have hM : (∫⁻ l in Ioc 0 (cutoffTime t), Q l) ≤
      ENNReal.ofReal ((192*C*Real.exp 1935000+bandHeatConstant C)*(s/t)*t^N*(ν univ).toReal*(1/(5/4)+1/96)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    simpa only [Q,S,ν,σ,Band.law,Band.central,Band.scale,Real.rpow_zero,mul_one,zero_add,sub_zero] using hm
  refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono hB)).trans ?_
  refine (lintegral_mono_set hSub).trans ?_
  rw [lintegral_const_mul _ hQ,ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0:ℝ) ≤ 192) m.hd)]
  exact mul_le_mul_right hM _

end YauGap.Moving
