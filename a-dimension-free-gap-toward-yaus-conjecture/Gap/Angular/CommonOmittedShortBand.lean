module

public import Gap.Angular.CommonOmittedShortGradient
public import Gap.Geometry.CommonHighSourceMoment

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace TensorProduct YauGap.Selection YauGap.Moving
  YauGap.Endpoint YauGap.Heat YauGap.Transport
open scoped ContDiff Topology InnerProductSpace ENNReal NNReal TensorProduct

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1150000 in
/-- The high charge contributes the correct square of the common level,
with two powers of outer time for the logarithmic integral. -/
theorem common_omitted_short_primitive_band_bound (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t c₀ C₀ : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (htU : 2*t ≤ Q.U)
    (hCut : 4*cutoffTime t ≤ Q.U)
    (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1)
    (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    (hN : (4*10^9 : ℝ) ≤ -Real.log t) (hLog : Real.log C₀ ≤ 3*(-Real.log t))
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition) {L:ℝ} (hLp:0<L) (hL0:L≤cutoffTime t) :
    let τ := weighted ρ
    let σ := Q.law.restrict (centralBand c₀ C₀ s Q.scale t)
    let C := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
    let P := 68*(D:ℝ)/Real.log 2
    let K₀ := ∫ x,Q.weight x ∂τ
    let K₁ := ∫ x,commonFisherBase Q x ∂τ
    (∫⁻ x, ENNReal.ofReal
      (‖stressHeatPrimitiveGradient τ (commonOmittedWeight Q t) t L x‖^2) ∂σ) ≤
      ENNReal.ofReal ((16*C₀*C)*s^2*t^2*(2*K₁+(1+2*P^2)*K₀)) := by
  let τ := weighted ρ
  let v := Q.scale
  let σ₀ := Q.law
  let σ := σ₀.restrict (centralBand c₀ C₀ s v t)
  let F := commonOmittedWeight Q t
  let S := commonOmittedStrain Q t
  let μ := τ.withDensity fun y => ENNReal.ofReal (F y)
  let ν := τ.withDensity fun y => ENNReal.ofReal (S y)
  let C := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
  let P := 68*(D:ℝ)/Real.log 2
  let J := Ioo (0:ℝ) L
  let T₂ := fun x => ∫⁻ l in J, ENNReal.ofReal (timeKernel t l)*positiveHeatSource ν l x
  let N₂ := fun x => ∫⁻ l in J, ENNReal.ofReal (timeKernel t l/l)*positiveHeatSource μ l x
  have hC₀ := hc.trans_le hcc
  let K₀ := ∫ x,Q.weight x ∂τ
  let K₁ := ∫ x,commonFisherBase Q x ∂τ
  let : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  have hC : 0 ≤ C := by unfold C bandHeatConstant; positivity
  have hQ := Q.weight_bounded hs.le
  have hK₀ : 0 ≤ K₀ := integral_nonneg hQ.1
  have hK₁ : 0 ≤ K₁ := by
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.2.2.1] with y hy
    exact add_nonneg (hQ.1 y) (div_nonneg (hy.2.2.1 _) (hQ.1 y))
  have hJet := common_omitted_jet Q hs ht htU
  have hStr := common_omitted_strain_budget Q hs ht htU hD
  have hFi : Integrable F τ :=
    (hJet.1.1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le).integrable (by norm_num)
  have hF₀ : 0 ≤ᵐ[τ] F := ae_of_all _ fun x => (hJet.2.1 x).1
  have hμM : μ univ = ENNReal.ofReal (∫ x,F x ∂τ) := by
    unfold μ
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hFi hF₀]
  have hνM : ν univ = ENNReal.ofReal (∫ x,S x ∂τ) := by
    unfold ν
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hStr.1 hStr.2.1]
  let : IsFiniteMeasure μ := ⟨by rw [hμM]; exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure ν := ⟨by rw [hνM]; exact ENNReal.ofReal_lt_top⟩
  have hμS := (withDensity_absolutelyContinuous τ (fun x => ENNReal.ofReal (F x))).ae_le pair.2.2.1.2.1
  have hνS := (withDensity_absolutelyContinuous τ (fun x => ENNReal.ofReal (S x))).ae_le pair.2.2.1.2.1
  have hV : Continuous (v t) := by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
    rw [Metric.mem_sphere,dist_zero_right] at hx
    exact (Q.spatial hs ht (by linarith only [ht,htU]) hx).2.2.1.continuous
  let low := {y : Amb n | v t y/s < (t^18)⁻¹}
  have hLow : MeasurableSet low := measurableSet_lt (hV.measurable.div_const _) measurable_const
  have hZero (f : Amb n → ℝ) (hf : ∀ x, ‖x‖ = Real.sqrt n → x ∈ low → f x = 0) :
      ∀ᵐ x ∂(τ.withDensity (fun x => ENNReal.ofReal (f x))), (t^18)⁻¹ ≤ v t x/s := by
    have he : (τ.withDensity (fun x => ENNReal.ofReal (f x))) low = 0 := by
      rw [withDensity_apply _ hLow]
      have hz : (fun x => ENNReal.ofReal (f x)) =ᵐ[τ.restrict low] fun _ => 0 := by
        filter_upwards [ae_restrict_of_ae pair.2.2.1.2.1,ae_restrict_mem hLow] with x hx hxl
        rw [hf x hx hxl,ENNReal.ofReal_zero]
      rw [lintegral_congr_ae hz,lintegral_zero]
    exact ae_iff.mpr (by simpa only [compl_ofPred,not_le] using he)
  have hμH : ∀ᵐ x ∂μ, (t^18)⁻¹ ≤ v t x/s :=
    hZero F fun x hx hLow => (hJet.2.2 x hx hLow).1
  have hνH : ∀ᵐ x ∂ν, (t^18)⁻¹ ≤ v t x/s :=
    hZero S fun x hx hLow => (hJet.2.2 x hx hLow).2
  let : IsFiniteMeasure σ₀ := ⟨(Q.law_mass_sq_budget hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure σ := by dsimp only [σ]; infer_instance
  have hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n := ae_restrict_of_ae
    ((withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1)
  have hBand : MeasurableSet (centralBand c₀ C₀ s v t) :=
    (measurableSet_le measurable_const hV.measurable).inter (measurableSet_le hV.measurable measurable_const)
  have hCut' : 2*cutoffTime t ≤ Q.U := by
    have h := Real.rpow_pos_of_pos ht (11/12:ℝ)
    change 0 < cutoffTime t at h
    linarith only [h,hCut]
  have hPt : ∀ᵐ x ∂σ, ENNReal.ofReal (‖stressHeatPrimitiveGradient τ F t L x‖^2) ≤
      ENNReal.ofReal (16*C₀*s)*(T₂ x+N₂ x) := by
    filter_upwards [hσ,ae_restrict_mem hBand] with x hx hB
    exact common_omitted_short_primitive_gradient_bound Q hs
      ht ht₁ hC₀ htU hCut htSmall hSmall hD hLp hL0 hx hB.2
  refine (lintegral_mono_ae hPt).trans ?_
  have hTm : Measurable T₂ := by
    have hk : Measurable (fun l : ℝ => ENNReal.ofReal (timeKernel t l)) := by unfold timeKernel; fun_prop
    have hJ : Measurable (fun r : Amb n × ℝ => positiveHeatSource ν r.2 r.1) :=
      (positiveHeatSource_measurable hn ν).comp measurable_swap
    exact ((hk.comp measurable_snd).mul hJ).lintegral_prod_right' (ν := volume.restrict J)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left hTm]
  have hN' : (10^9 : ℝ)*((3:ℕ)+1) ≤ -Real.log t := by norm_num at *; exact hN
  have hMem := actual_common_high_band_heat_source_moment Q hs
    hc hcc ht htU hsmall hCut' 3 hN' hLog hμS (a := 0) (by norm_num) (by norm_num) hμH
  have hStrMoment := actual_common_high_band_heat_source_moment Q hs
    hc hcc ht htU hsmall hCut' 3 hN' hLog hνS (a := 1) (by norm_num) (by norm_num) hνH
  have hMemAlt : (∫⁻ x, N₂ x ∂σ) ≤ ENNReal.ofReal (C*(s/t)*t^3*(μ univ).toReal*(1/(0+5/4)+1/(96-0))) := by
    have he₀ (l : ℝ) : timeKernel t l/l = timeKernel t l*l^(0:ℝ)/l := by rw [Real.rpow_zero,mul_one]
    have he : (∫⁻ x, N₂ x ∂σ) = ∫⁻ l in J, ENNReal.ofReal
        ((timeKernel t l*l^(0:ℝ)/l)*(∫ x, measureHeat μ l x ∂σ)) := by
      unfold N₂
      simp_rw [he₀]
      exact positiveHeatSource_time_inner_exchange hn hμS hσ (a := 0) ht
    rw [he]
    refine (lintegral_mono_set (Ioo_subset_Ioo_right hL0)).trans ?_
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
    refine (lintegral_mono_set (Ioo_subset_Ioo_right hL0)).trans ?_
    simpa only [Real.rpow_one] using hStrMoment
  have hMu : (μ univ).toReal ≤ K₀ := by
    rw [hμM,ENNReal.toReal_ofReal (integral_nonneg_of_ae hF₀)]
    exact integral_mono hFi (commonWeight_integrable Q hs.le) fun x => (hJet.2.1 x).2
  have hNu : (ν univ).toReal*t ≤ 2*K₁+2*P^2*K₀ := by
    rw [hνM,ENNReal.toReal_ofReal (integral_nonneg_of_ae hStr.2.1)]
    let P₀ := P/Real.sqrt t
    have he : P₀^2*t = P^2 := by
      unfold P₀
      rw [div_pow,Real.sq_sqrt ht.le]
      field_simp
    have hh := mul_le_mul_of_nonneg_right hStr.2.2.2 ht.le
    change (∫ x,S x ∂τ)*t ≤ (2*K₁+2*P₀^2*K₀)*t at hh
    rw [show (2*K₁+2*P₀^2*K₀)*t = 2*K₁*t+2*(P₀^2*t)*K₀ by ring,he] at hh
    exact hh.trans (add_le_add (mul_le_of_le_one_right (show 0 ≤ 2*K₁ by positivity) ht₁) le_rfl)
  have hNdom : (∫⁻ x, N₂ x ∂σ) ≤ ENNReal.ofReal (C*s*t^2*K₀) := by
    refine hMemAlt.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ C*(s/t)*t^3*(μ univ).toReal :=
        mul_le_of_le_one_right (by positivity) (by norm_num)
      _ ≤ C*(s/t)*t^3*K₀ := mul_le_mul_of_nonneg_left hMu (by positivity)
      _ = _ := by field_simp
  have hTdom : (∫⁻ x, T₂ x ∂σ) ≤ ENNReal.ofReal (C*s*t^2*(2*K₁+2*P^2*K₀)) := by
    refine hStrAlt.trans (ENNReal.ofReal_le_ofReal ?_)
    have he : t/(1+5/4:ℝ)+t/(96-1) ≤ t := by
      rw [show t/(1+5/4:ℝ)+t/(96-1) = (389/855:ℝ)*t by ring]
      exact mul_le_of_le_one_left ht.le (by norm_num)
    calc
      _ ≤ C*(s/t)*t^3*(ν univ).toReal*t := mul_le_mul_of_nonneg_left he (by positivity)
      _ = C*(s/t)*t^3*((ν univ).toReal*t) := by ring
      _ ≤ C*(s/t)*t^3*(2*K₁+2*P^2*K₀) := mul_le_mul_of_nonneg_left hNu (by positivity)
      _ = _ := by field_simp
  refine (mul_le_mul_right (add_le_add hTdom hNdom) _).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end YauGap.Geometry
