module

public import Gap.Geometry.CommonOmittedHeatGradient
public import Gap.Geometry.CommonEarlyMassBudget
public import Gap.Moving.ActualOmittedPrimitiveGradient

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace TensorProduct YauGap.Selection YauGap.Moving
  YauGap.Endpoint YauGap.Heat YauGap.Transport
open scoped ContDiff Topology InnerProductSpace ENNReal NNReal TensorProduct

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1100000 in
/-- The full omitted common heat primitive has separate positive
strain and mass costs on the original central band. -/
theorem common_omitted_short_primitive_gradient_bound (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t C₀ : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hC : 0 < C₀)
    (htU : 2*t ≤ Q.U) (hCut : 4*cutoffTime t ≤ Q.U)
    (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1)
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition) {L:ℝ} (hLp:0<L) (hL0:L≤cutoffTime t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let τ := weighted ρ
    let v := Q.scale t
    let J := Ioo (0:ℝ) L
    let F := commonOmittedWeight Q t
    let S := commonOmittedStrain Q t
    let μ := τ.withDensity fun y => ENNReal.ofReal (F y)
    let ν := τ.withDensity fun y => ENNReal.ofReal (S y)
    v x ≤ C₀*s →
      ENNReal.ofReal (‖stressHeatPrimitiveGradient τ F t L x‖^2) ≤
        ENNReal.ofReal (16*C₀*s)*
          ((∫⁻ l in J, ENNReal.ofReal (timeKernel t l)*positiveHeatSource ν l x) +
           (∫⁻ l in J, ENNReal.ofReal (timeKernel t l/l)*positiveHeatSource μ l x)) := by
  let τ := weighted ρ
  let v := Q.scale t
  let W := Q.weight
  let F := commonOmittedWeight Q t
  let G := commonOmittedGradient Q t
  let S := commonOmittedStrain Q t
  let H := stressHeatApply τ
  let N := fun l => ∫ y, normalHeatScore A l x y*W y ∂τ
  let J := Ioo (0:ℝ) L
  let μ := τ.withDensity fun y => ENNReal.ofReal (F y)
  let ν := τ.withDensity fun y => ENNReal.ofReal (S y)
  let k := timeKernel t
  let P := fun l => ∫ y, kernel n l x y • sphereBivector n y (A y (G y)) ∂τ
  let R := fun l => normalScoreVector n τ A F l x
  let P₀ := fun l => k l • P l
  let R₀ := fun l => k l • R l
  let T₁ := fun l => ENNReal.ofReal (k l*H W l x)
  let T₂ := fun l => ENNReal.ofReal (k l)*positiveHeatSource ν l x
  let N₁ := fun l => ENNReal.ofReal (k l*l*N l)
  let N₂ := fun l => ENNReal.ofReal (k l/l)*positiveHeatSource μ l x
  change v x ≤ C₀*s → ENNReal.ofReal (‖stressHeatPrimitiveGradient τ F t L x‖^2) ≤
    ENNReal.ofReal (16*C₀*s)*((∫⁻ l in J, T₂ l)+(∫⁻ l in J, N₂ l))
  intro hv
  have hτ := pair.2.2.1.2.1
  let : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  let C₁ := ∑ i ∈ Q.indices,Q.c i*(Q.component i).M^4
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun i hi =>
    mul_nonneg (Q.positive i hi).le (pow_nonneg (Q.component i).M_nonneg 4)
  have hWi := commonWeight_integrable Q hs.le
  have hW₀ : 0 ≤ᵐ[τ] W := ae_of_all _ (Q.weight_bounded hs.le).1
  have hJet := common_omitted_jet Q hs ht htU
  have hF₂ : MemLp F 2 τ := hJet.1.1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hW₂ : MemLp W 2 τ :=
    (actual_common_weight_HOne Q hs.le).1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hFi := hF₂.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hF₀ : 0 ≤ᵐ[τ] F := ae_of_all _ fun y => (hJet.2.1 y).1
  have hF₁ : ∀ᵐ y ∂τ, F y ≤ C₁ :=
    (Q.weight_bounded hs.le).2.2.mono fun y hy => ((hJet.2.1 y).2).trans hy
  have hSc := common_omitted_strain_budget Q hs ht htU hD
  have hS₀ : 0 ≤ᵐ[τ] S := hSc.2.1
  have hSi : Integrable S τ := hSc.1
  have hCutPos:0<cutoffTime t:=Real.rpow_pos_of_pos ht _
  have hLt:t≤cutoffTime t:=(Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by norm_num : (11/12:ℝ) ≤ 1)).trans_eq'
    (Real.rpow_one _)
  have hL₂:cutoffTime t≤2*cutoffTime t:=by linarith only [hCutPos]
  let g := stressHeatPrimitiveGradient τ F t L x
  have hInt := stressHeatPrimitive_gradient_integrable hn p pair hFi hF₂
    hC₁ hF₀ hF₁ ht hLp hx
  have hTang : ⟪g,x⟫_ℝ = 0 := by
    rw [real_inner_comm]
    change innerSL ℝ x (∫ l in J, k l • gradS (H F l) x) = 0
    rw [← (innerSL ℝ x).integral_comp_comm hInt]
    apply integral_eq_zero_of_ae
    exact ae_of_all _ fun l => by
      change ⟪x,k l • gradS (H F l) x⟫_ℝ = 0
      have he : ⟪x,gradS (H F l) x⟫_ℝ = 0 :=
        (real_inner_comm _ _).trans (proj_tangent hn hx _)
      rw [real_inner_smul_right,he,mul_zero]
  let B := sphereBivectorCLM n x
  have hNorm : ‖B g‖^2 = ‖g‖^2 := sphereBivector_norm_sq_tangent hn hx hTang
  have hSplit (l : ℝ) (hl : 0 < l) := common_omitted_heat_gradient_split Q hs ht htU hl hD hx
  have hId : B g = ∫ l in J, (P₀ l+R₀ l) := by
    change B (∫ l in J, k l • gradS (H F l) x) = _
    rw [← B.integral_comp_comm hInt]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo] with l hl
    have he : B (gradS (H F l) x) = P l+R l := (hSplit l hl.1).1
    rw [map_smul,he,smul_add]
  have hHeatMeas (f : Amb n → ℝ) (hi : Integrable f τ) (h₀ : 0 ≤ᵐ[τ] f) :
      AEMeasurable (fun l => ENNReal.ofReal (H f l x)) (volume.restrict J) := by
    let γ := τ.withDensity (fun y => ENNReal.ofReal (f y))
    let : IsFiniteMeasure γ := ⟨by
      change (τ.withDensity (fun y => ENNReal.ofReal (f y))) univ < _
      rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal hi h₀]
      exact ENNReal.ofReal_lt_top⟩
    have hh := (positiveHeatSource_measurable hn γ).comp (measurable_id.prodMk (measurable_const (a := x)))
    exact hh.aemeasurable.congr ((ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo).mono
      fun l hl => positiveHeatSource_of_density hn hτ hi h₀ hl.1 hx)
  have hk₀ (l : ℝ) (hl : 0 < l) : 0 ≤ k l := by unfold k timeKernel; positivity
  have hkM : Measurable k := by unfold k timeKernel; fun_prop
  have hT₁ : AEMeasurable T₁ (volume.restrict J) :=
    ((ENNReal.measurable_ofReal.comp hkM).aemeasurable.mul (hHeatMeas W hWi hW₀)).congr
      ((ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo).mono
        fun l hl => (ENNReal.ofReal_mul (hk₀ l hl.1)).symm)
  have hT₂ : AEMeasurable T₂ (volume.restrict J) := by
    exact ((ENNReal.measurable_ofReal.comp hkM).aemeasurable.mul (hHeatMeas S hSi hS₀)).congr
      ((ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo).mono
        fun l hl => congrArg (ENNReal.ofReal (k l)*·) (positiveHeatSource_of_density hn hτ hSi hS₀ hl.1 hx).symm)
  have hN₂ : AEMeasurable N₂ (volume.restrict J) := by
    exact ((ENNReal.measurable_ofReal.comp (hkM.div measurable_id)).aemeasurable.mul
      (hHeatMeas F hFi hF₀)).congr ((ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo).mono
        fun l hl => congrArg (ENNReal.ofReal (k l/l)*·) (positiveHeatSource_of_density hn hτ hFi hF₀ hl.1 hx).symm)
  have hNc : ContinuousOn N J := by
    intro l hl
    have h := (weak_score_time_continuous hn pair (L := L) (half_pos hl.1) hx hW₂ (0:Amb n ⊗[ℝ] Amb n)).2.1
    exact (h l ⟨(half_lt_self hl.1).le,hl.2.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (half_lt_self hl.1) hl.2))
  have hN₁ : AEMeasurable N₁ (volume.restrict J) :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((hkM.mul measurable_id).aemeasurable.mul
      (hNc.aestronglyMeasurable measurableSet_Ioo).aemeasurable)
  have hTP : ∀ᵐ l ∂volume.restrict J, ENNReal.ofReal (‖P₀ l‖^2) ≤ T₁ l*T₂ l := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    have h := (hSplit l hl.1).2.1
    change ENNReal.ofReal (‖k l • P l‖^2) ≤ ENNReal.ofReal (k l*H W l x)*
      (ENNReal.ofReal (k l)*positiveHeatSource ν l x)
    rw [norm_smul,Real.norm_of_nonneg (hk₀ l hl.1),mul_pow,
      positiveHeatSource_of_density hn hτ hSi hS₀ hl.1 hx,
      ← ENNReal.ofReal_mul (hk₀ l hl.1),
      ← ENNReal.ofReal_mul (mul_nonneg (hk₀ l hl.1) (stressHeatApply_nonneg hn hl.1 hx hτ hW₀))]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by ring))
  have hNP : ∀ᵐ l ∂volume.restrict J, ENNReal.ofReal (‖R₀ l‖^2) ≤ N₁ l*N₂ l := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    have h := (hSplit l hl.1).2.2
    have hN : 0 ≤ N l := by
      apply integral_nonneg_of_ae
      filter_upwards [hτ,pair.2.2.1.2.2.2.1,hW₀] with y hy ha hw
      exact mul_nonneg (div_nonneg (complement_pos hn hy ha _) (kernel_positive hn hl.1 hx hy).le) hw
    change ENNReal.ofReal (‖k l • R l‖^2) ≤ ENNReal.ofReal (k l*l*N l)*
      (ENNReal.ofReal (k l/l)*positiveHeatSource μ l x)
    rw [norm_smul,Real.norm_of_nonneg (hk₀ l hl.1),mul_pow,
      positiveHeatSource_of_density hn hτ hFi hF₀ hl.1 hx,
      ← ENNReal.ofReal_mul (div_nonneg (hk₀ l hl.1) hl.1.le),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hk₀ l hl.1) hl.1.le) hN)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by field_simp [hl.1.ne']; ring))
  have hB₁ := common_early_obstacle_mass_budget Q hs ht hC ht₁ htU hCut htSmall hSmall hx hv
  have hB₂ := common_primitive_original_normal_budget Q hs ht hC hLt hL₂
    htU hCut htSmall hSmall hx hv
  have hCs := ofReal_norm_integral_sq_le_two_score_products hT₁ hT₂ hN₁ hN₂ hTP hNP
  rw [← hId,hNorm] at hCs
  refine hCs.trans ?_
  have hTbound : (∫⁻ l in J, T₁ l) ≤ ENNReal.ofReal (4*C₀*s) :=
    (lintegral_mono_set (Ioo_subset_Ioo_right hL0)).trans (hB₁.trans (ENNReal.ofReal_le_ofReal (by linarith only [hv])))
  have hNbound : (∫⁻ l in J, N₁ l) ≤ ENNReal.ofReal (4*C₀*s) :=
    (lintegral_mono_set (Ioo_subset_Ioo_right hL0)).trans (hB₂.trans (ENNReal.ofReal_le_ofReal (by nlinarith only [hv,mul_nonneg hC.le hs.le])))
  refine (mul_le_mul_right (add_le_add (mul_le_mul_left hTbound _) (mul_le_mul_left hNbound _)) _).trans_eq ?_
  rw [← mul_add,← mul_assoc,show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  congr 2
  ring

end YauGap.Geometry
