module

public import Gap.Moving.ActualOmittedPrimitiveGradient
public import Gap.Moving.HighSourceMoment

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace TensorProduct
open scoped ContDiff ENNReal NNReal InnerProductSpace TensorProduct

namespace YauGap.Moving

set_option maxHeartbeats 950000 in
/-- The genuinely omitted derivative has a dimension-free, integrable
square budget on the original central receiving band. -/
theorem actual_omitted_primitive_band_bound {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    (hqK : ‖weightedH2Value p q‖^2 ≤ K)
    (hE : (∫ y, ⟪A y (Selection.roundH2Gradient u y),Selection.roundH2Gradient u y⟫_ℝ
      ∂weighted ρ) ≤ 9*K)
    {t c₀ C₀ : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (htU : 2*t ≤ ε^2/32)
    (hCut : 4*cutoffTime t ≤ ε^2/32)
    (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1)
    (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    (hN : (4*10^9 : ℝ) ≤ -Real.log t) (hLog : Real.log C₀ ≤ 3*(-Real.log t))
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition) :
    let τ := weighted ρ
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := (obstacleMeasure τ b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
    let F := sharpHighObstacleWeight s t b p u (v t)
    let C := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
    let P := 68*(D:ℝ)/Real.log 2
    (∫⁻ x, ENNReal.ofReal (‖stressHeatPrimitiveGradient τ F t (cutoffTime t) x‖^2) ∂σ) ≤
      ENNReal.ofReal ((16*C₀*C*(289+2*P^2)*M^2)*s^2*K*t^2) := by
  let τ := weighted ρ
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let σ₀ := obstacleMeasure τ b (weightedH2Value p u)
  let σ := σ₀.restrict (centralBand c₀ C₀ s v t)
  let F := sharpHighObstacleWeight s t b p u (v t)
  let S := sharpHighObstacleStrain s t b p A u (v t)
  let μ := τ.withDensity fun y => ENNReal.ofReal (F y)
  let ν := τ.withDensity fun y => ENNReal.ofReal (S y)
  let C := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
  let P := 68*(D:ℝ)/Real.log 2
  let J := Ioo (0:ℝ) (cutoffTime t)
  let T₂ := fun x => ∫⁻ l in J, ENNReal.ofReal (timeKernel t l)*positiveHeatSource ν l x
  let N₂ := fun x => ∫⁻ l in J, ENNReal.ofReal (timeKernel t l/l)*positiveHeatSource μ l x
  have hC₀ := hc.trans_le hcc
  have hK : 0 ≤ K := (sq_nonneg ‖weightedH2Value p q‖).trans hqK
  have hC : 0 ≤ C := by unfold C bandHeatConstant; positivity
  have hμ := actual_sharp_high_obstacle_source hn p pair hs hε hb hM u q hq hq₀ hu hqK hE ht htU hD
  have hν := actual_sharp_high_obstacle_strain_source hn p pair hs hε hb hM hK u q hq hq₀ hu hqK hE ht htU hD
  have hμM : μ univ ≤ ENNReal.ofReal (M^2*K) := hμ.2.2.2.2.1
  have hνM : ν univ ≤ ENNReal.ofReal ((288+2*P^2/t)*M^2*K) := hν.1
  let : IsFiniteMeasure μ := ⟨hμM.trans_lt ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure ν := ⟨hνM.trans_lt ENNReal.ofReal_lt_top⟩
  have hμS := hμ.2.2.2.2.2.mono fun _ hy => hy.1
  have hμH := hμ.2.2.2.2.2.mono fun _ hy => hy.2
  have hνS := hν.2.mono fun _ hy => hy.1
  have hνH := hν.2.mono fun _ hy => hy.2
  have hdom := obstacleMeasure_bound hn p pair hs.le hε.le hb u q hq hu
  let : IsFiniteMeasure (ENNReal.ofReal (M^4*p.upper) • round n) := ⟨by
    rw [smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure σ₀ := isFiniteMeasure_of_le _ hdom
  let : IsFiniteMeasure σ := by dsimp only [σ]; infer_instance
  have hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n := ae_restrict_of_ae (obstacleMeasure_support p pair u b)
  have hV : Continuous (v t) := by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
    exact (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht
      (by linarith only [ht,htU]) (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).2.2.1.continuous
  have hBand : MeasurableSet (centralBand c₀ C₀ s v t) :=
    (measurableSet_le measurable_const hV.measurable).inter (measurableSet_le hV.measurable measurable_const)
  have hCut' : 2*cutoffTime t ≤ ε^2/32 := by
    have h := Real.rpow_pos_of_pos ht (11/12:ℝ)
    change 0 < cutoffTime t at h
    linarith only [h,hCut]
  have hPt : ∀ᵐ x ∂σ, ENNReal.ofReal (‖stressHeatPrimitiveGradient τ F t (cutoffTime t) x‖^2) ≤
      ENNReal.ofReal (16*C₀*s)*(T₂ x+N₂ x) := by
    filter_upwards [hσ,ae_restrict_mem hBand] with x hx hB
    exact actual_omitted_primitive_gradient_bound hn p pair hs hε hb hM u q hq hq₀ hu hqK hE
      ht ht₁ hC₀ htU hCut htSmall hSmall hD hx hB.2
  refine (lintegral_mono_ae hPt).trans ?_
  have hTm : Measurable T₂ := by
    have hk : Measurable (fun l : ℝ => ENNReal.ofReal (timeKernel t l)) := by unfold timeKernel; fun_prop
    have hJ : Measurable (fun r : Amb n × ℝ => positiveHeatSource ν r.2 r.1) :=
      (positiveHeatSource_measurable hn ν).comp measurable_swap
    exact ((hk.comp measurable_snd).mul hJ).lintegral_prod_right' (ν := volume.restrict J)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left hTm]
  have hN' : (10^9 : ℝ)*((3:ℕ)+1) ≤ -Real.log t := by norm_num at *; exact hN
  have hMem := actual_high_band_heat_source_moment hn p pair hs hε hb hM u q hq hq₀ hu
    hc hcc ht htU hsmall hCut' 3 hN' hLog hμS (a := 0) (by norm_num) (by norm_num) hμH
  have hStr := actual_high_band_heat_source_moment hn p pair hs hε hb hM u q hq hq₀ hu
    hc hcc ht htU hsmall hCut' 3 hN' hLog hνS (a := 1) (by norm_num) (by norm_num) hνH
  have hMemAlt : (∫⁻ x, N₂ x ∂σ) ≤ ENNReal.ofReal (C*(s/t)*t^3*(μ univ).toReal*(1/(0+5/4)+1/(96-0))) := by
    have he₀ (l : ℝ) : timeKernel t l/l = timeKernel t l*l^(0:ℝ)/l := by rw [Real.rpow_zero,mul_one]
    have he : (∫⁻ x, N₂ x ∂σ) = ∫⁻ l in J, ENNReal.ofReal
        ((timeKernel t l*l^(0:ℝ)/l)*(∫ x, measureHeat μ l x ∂σ)) := by
      unfold N₂
      simp_rw [he₀]
      exact positiveHeatSource_time_inner_exchange hn hμS hσ (a := 0) ht
    rw [he]
    simpa only [Real.rpow_zero] using hMem
  have hStrAlt : (∫⁻ x, T₂ x ∂σ) ≤ ENNReal.ofReal (C*(s/t)*t^3*(ν univ).toReal*(t/(1+5/4)+t/(96-1))) := by
    have he : (∫⁻ x, T₂ x ∂σ) = ∫⁻ l in J, ENNReal.ofReal
        ((timeKernel t l*l^(1:ℝ)/l)*(∫ x, measureHeat ν l x ∂σ)) := by
      unfold T₂
      calc
        _ = ∫⁻ x, (∫⁻ l in J, ENNReal.ofReal (timeKernel t l*l^(1:ℝ)/l)*positiveHeatSource ν l x) ∂σ := by
          apply lintegral_congr
          intro x
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo] with l hl
          rw [Real.rpow_one,mul_div_cancel_right₀ _ hl.1.ne']
        _ = _ := positiveHeatSource_time_inner_exchange hn hνS hσ (a := 1) ht
    rw [he]
    simpa only [Real.rpow_one] using hStr
  have hMu : (μ univ).toReal ≤ M^2*K := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμM
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hNu : (ν univ).toReal ≤ (288+2*P^2/t)*M^2*K := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hνM
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hNdom : (∫⁻ x, N₂ x ∂σ) ≤ ENNReal.ofReal (C*s*M^2*K*t^2) := by
    refine hMemAlt.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ C*(s/t)*t^3*(μ univ).toReal :=
        mul_le_of_le_one_right (by positivity) (by norm_num)
      _ ≤ C*(s/t)*t^3*(M^2*K) := mul_le_mul_of_nonneg_left hMu (by positivity)
      _ = _ := by field_simp
  have hTdom : (∫⁻ x, T₂ x ∂σ) ≤ ENNReal.ofReal ((288+2*P^2)*C*s*M^2*K*t^2) := by
    refine hStrAlt.trans (ENNReal.ofReal_le_ofReal ?_)
    have he : t/(1+5/4:ℝ)+t/(96-1) ≤ t := by
      rw [show t/(1+5/4:ℝ)+t/(96-1) = (389/855:ℝ)*t by ring]
      exact mul_le_of_le_one_left ht.le (by norm_num)
    have hTk := mul_le_mul_of_nonneg_right hNu ht.le
    have hTeq : ((288+2*P^2/t)*M^2*K)*t = (288*t+2*P^2)*M^2*K := by field_simp
    rw [hTeq] at hTk
    have hr : (288*t+2*P^2)*M^2*K ≤ (288+2*P^2)*M^2*K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [ht₁]) (sq_nonneg M)) hK
    calc
      _ ≤ C*(s/t)*t^3*(ν univ).toReal*t := mul_le_mul_of_nonneg_left he (by positivity)
      _ = C*(s/t)*t^3*((ν univ).toReal*t) := by ring
      _ ≤ C*(s/t)*t^3*((288+2*P^2)*M^2*K) := mul_le_mul_of_nonneg_left (hTk.trans hr) (by positivity)
      _ = _ := by field_simp
  have h := add_le_add hTdom hNdom
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end YauGap.Moving
