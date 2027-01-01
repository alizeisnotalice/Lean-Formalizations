module

public import Gap.Geometry.CommonOmittedStrain
public import Gap.Geometry.WeakVolumeKilling
public import Gap.Geometry.CommonPrimitiveNormalBudget
public import Gap.Endpoint.CommonScaleVolumeDensity
public import Gap.Moving.UnprojectedNormalScore
public import Gap.Moving.GeneralTangentialScore

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace TensorProduct YauGap.Selection YauGap.Moving
  YauGap.Endpoint YauGap.Heat YauGap.Transport
open scoped ContDiff Topology InnerProductSpace ENNReal NNReal TensorProduct

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- The positive-time omitted derivative is the actual Killing transport
of its weak tangential strain and its separate normal score. -/
theorem common_omitted_heat_gradient_split (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t l : ℝ} (ht : 0 < t) (htU : 2*t ≤ Q.U) (hl : 0 < l)
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let τ := weighted ρ
    let F := commonOmittedWeight Q t
    let G := commonOmittedGradient Q t
    let S := commonOmittedStrain Q t
    let H := stressHeatApply τ
    let N := ∫ y,normalHeatScore A l x y*Q.weight y ∂τ
    let P := ∫ y,kernel n l x y • sphereBivector n y (A y (G y)) ∂τ
    let R := normalScoreVector n τ A F l x
    sphereBivector n x (gradS (H F l) x) = P+R ∧
      ‖P‖^2 ≤ H Q.weight l x*H S l x ∧ ‖R‖^2 ≤ H F l x*N := by
  intro τ F G S H N P R
  have hJet := common_omitted_jet Q hs ht htU
  have hS := common_omitted_strain_budget Q hs ht htU hD
  let : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  have hFi : Integrable F τ :=
    (hJet.1.1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le).integrable (by norm_num)
  have hGi : Integrable G τ :=
    (hJet.1.2.1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le).integrable (by norm_num)
  have hWi := commonWeight_integrable Q hs.le
  have hF₀ : 0 ≤ᵐ[τ] F := ae_of_all _ fun y => (hJet.2.1 y).1
  have hN : (∫ y,normalHeatScore A l x y*F y ∂τ) ≤ N := by
    apply integral_mono_ae (normalHeatScore_integrable_mul hn pair hl hx hFi)
      (normalHeatScore_integrable_mul hn pair hl hx hWi)
    filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1] with y hy hAy
    exact mul_le_mul_of_nonneg_left (hJet.2.1 y).2
      (div_nonneg (complement_pos hn hy hAy _) (kernel_positive hn hl hx hy).le)
  refine ⟨stressHeatApply_weak_bivector hn pair hFi hGi hl x (fun a d _ hk =>
      weak_volume_Killing_IBP pair hJet.1 a d hk),
    weak_tangential_score_with_mass hn pair hl hx hWi hS.1 hGi
      (ae_of_all _ (Q.weight_bounded hs.le).1) hS.2.1 (ae_of_all _ hS.2.2.1),?_⟩
  exact (weak_unprojected_normal_score hn pair hl hx hFi hF₀).trans
    (mul_le_mul_of_nonneg_left hN (stressHeatApply_nonneg hn hl hx pair.2.2.1.2.1 hF₀))

theorem common_primitive_original_normal_budget (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t L C : ℝ} (ht : 0 < t) (hC : 0 < C) (htL : t ≤ L)
    (hL : L ≤ 2*cutoffTime t) (htU : 2*t ≤ Q.U) (hCut : 4*cutoffTime t ≤ Q.U)
    (htSmall : C*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C*(2^196 : ℝ)*t^36 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hv : Q.scale t x ≤ C*s) :
    let N l := ∫ y,normalHeatScore A l x y*Q.weight y ∂weighted ρ
    (∫⁻ l in Ioo 0 L,ENNReal.ofReal (timeKernel t l*l*N l)) ≤
      ENNReal.ofReal ((5/2)*Q.scale t x) := by
  intro N
  refine le_trans ?_ (common_primitive_normal_budget Q hs ht hC htL hL htU hCut htSmall hSmall hx hv)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 L) measurableSet_Ioo] with l hl
  obtain ⟨hi,h₀,_⟩ := Q.correction_integral_bound (show l ∈ Ioc 0 Q.U from ⟨hl.1,by
    linarith only [hl.2,hL,hCut,ht,htL]⟩)
  have hWi := commonWeight_integrable Q hs.le
  apply ENNReal.ofReal_le_ofReal
  have hl₀ : 0 < l := hl.1
  have hw : 0 ≤ timeKernel t l*l := by unfold timeKernel; positivity
  apply mul_le_mul_of_nonneg_left _ hw
  apply integral_mono_ae (normalHeatScore_integrable_mul hn pair hl.1 hx hWi)
    (normalHeatScore_integrable_mul hn pair hl.1 hx (hWi.add hi))
  filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1,h₀] with y hy hAy hR
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hR)
    (div_nonneg (complement_pos hn hy hAy _) (kernel_positive hn hl.1 hx hy).le)

end YauGap.Geometry
