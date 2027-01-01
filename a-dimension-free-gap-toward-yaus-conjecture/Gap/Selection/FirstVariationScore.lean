module

public import Gap.Selection.FirstVariationError
public import Gap.Angular.PositivePivot

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry YauGap.Heat

variable {n : ℕ} {σ : Measure (Amb n)} {A : Amb n → End n} {F : Amb n → Amb n}

def complementaryHeatScore (A : Amb n → End n) (t : ℝ) (x y : Amb n) :=
  ⟪complement A y (gradS (kernel n t x) y),gradS (kernel n t x) y⟫_ℝ / kernel n t x y

theorem complementaryHeatScore_integrable (hn : 0 < n) {budget : ℝ}
    (hσ : HasFirstVariationStress σ A F budget) {t : ℝ} (ht : 0 < t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    Integrable (complementaryHeatScore A t x) σ ∧
    (∀ᵐ y ∂σ, 0 ≤ complementaryHeatScore A t x y) := by
  letI := hσ.1
  let k := Heat.kernel n t x
  let score (y : Amb n) := ⟪complement A y (gradS k y),gradS k y⟫_ℝ / k y
  have hk := Heat.kernel_slice hn ht x
  have hL : Integrable (Lop A k) σ := by
    let f (p : Amb n × End n) :=
      -LinearMap.trace ℝ (Amb n) (p.2.comp (hessS k p.1)).toLinearMap
    have hF : Continuous f := by
      change Continuous (fun p : Amb n × End n =>
        -(Moving.traceFiber n (p.2.comp (hessS k p.1))))
      exact ((Moving.traceFiber n).continuous.comp (continuous_snd.clm_comp
        ((Moving.contDiff_roundHess hk).continuous.comp continuous_fst))).neg
    exact (firstVariation_stress_param hσ).integrable hF
  let p := finite_round_param hσ.2.1
  have hD : Integrable (lapS k) σ := p.integrable (Geometry.contDiff_lapS hk).continuous
  have hK : Integrable (fun y => k y / (2*t)) σ := p.integrable (hk.continuous.div_const (2*t))
  have hUpper : Integrable (fun y => lapS k y + Lop A k y + k y/(2*t)) σ := (hD.add hL).add hK
  have hDom : ∀ᵐ y ∂σ, 0 ≤ score y ∧ score y ≤ lapS k y + Lop A k y + k y/(2*t) := by
    filter_upwards [hσ.2.1,hσ.2.2.2.1] with y hy hA
    exact ⟨div_nonneg (Geometry.complement_pos hn hy hA _) (Heat.kernel_positive hn ht hx hy).le,
      Heat.complement_score_le hn ht hx hy hA⟩
  have hMeas : AEStronglyMeasurable score σ := by
    have hP := Geometry.contDiff_proj.continuous.aestronglyMeasurable (μ := σ)
    have hV := (Geometry.contDiff_gradS hk).continuous.aestronglyMeasurable (μ := σ)
    have he : Continuous (fun p : End n × Amb n => p.1 p.2) := continuous_fst.clm_apply continuous_snd
    have hp : AEStronglyMeasurable (fun y => complement A y (gradS k y)) σ :=
      he.comp_aestronglyMeasurable ((hP.sub hσ.2.2.1).prodMk hV)
    change AEStronglyMeasurable (fun y => ⟪complement A y (gradS k y),gradS k y⟫_ℝ / k y) σ
    simp only [div_eq_mul_inv]
    exact (hp.inner hV).mul (measurable_inv.comp hk.continuous.measurable).aestronglyMeasurable
  have hS : Integrable score σ := hUpper.mono' hMeas
    (hDom.mono fun y hy => by rw [Real.norm_of_nonneg hy.1]; exact hy.2)
  exact ⟨hS,hDom.mono fun y hy => hy.1⟩

def firstVariationCorrectedGradient (σ : Measure (Amb n)) (F : Amb n → Amb n)
    (t : ℝ) (x : Amb n) : Amb n :=
  gradS (firstVariationDensity σ t) x - firstVariationError σ F t x

theorem densityKilling_complementaryScore_bound (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {x y v : Amb n} (hx : ‖x‖ = Real.sqrt n) (hy : ‖y‖ = Real.sqrt n)
    (hv : ⟪v,x⟫_ℝ = 0) (hA : Admissible y (A y)) :
    |⟪gradS (kernel n t x) y,complement A y (densityKilling x v y)⟫_ℝ| ≤
      Real.sqrt (kernel n t x y)*Real.sqrt (complementaryHeatScore A t x y)*‖v‖ := by
  let u := gradS (kernel n t x) y
  let L := densityKilling x v y
  let B := complement A y
  let p := kernel n t x y
  let R := complementaryHeatScore A t x y
  have hp : 0 < p := kernel_positive hn ht hx hy
  have hPos : B.IsPositive :=
    (ContinuousLinearMap.isPositive_iff _).mpr
      ⟨fun x y => complement_symmetric hA x y,fun z => complement_pos hn hy hA z⟩
  have hL : ‖L‖ ≤ ‖v‖ := densityKilling_norm_le hn hx hy hv
  have hLP : proj y L = L := by
    simp only [proj_apply, (real_inner_comm L y).trans (densityKilling_tangent x v y),
      zero_smul,smul_zero,sub_zero]
  have hB : ⟪B L,L⟫_ℝ ≤ ‖L‖^2 := by
    change ⟪proj y L - A y L,L⟫_ℝ ≤ _
    rw [inner_sub_left,hLP,real_inner_self_eq_norm_sq]
    exact sub_le_self _ (hA.2.2.1 L)
  have hR : 0 ≤ R := div_nonneg (complement_pos hn hy hA _) hp.le
  have hScoreEq : p*R = ⟪B u,u⟫_ℝ := by
    change p*(⟪B u,u⟫_ℝ/p) = _
    field_simp [hp.ne']
  have hE := positive_cauchy_schwarz hPos u L
  change |⟪u,B L⟫_ℝ| ≤ Real.sqrt p*Real.sqrt R*‖v‖
  rw [← complement_symmetric hA u L]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt hR,hScoreEq]
  exact hE.trans (mul_le_mul_of_nonneg_left
    (hB.trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hL)) (complement_pos hn hy hA _))

/-- Square of the corrected gradient bounded by the integrated Hamilton
score. This uses the literal Killing decomposition on the original measure. -/
theorem firstVariation_correctedGradient_square_le (hn : 0 < n) {budget : ℝ}
    (hσ : HasFirstVariationStress σ A F budget) (hMass : 0 < σ.real univ)
    {t : ℝ} (ht : 0 < t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ‖firstVariationCorrectedGradient σ F t x‖^2 / firstVariationDensity σ t x ≤
      ∫ y, complementaryHeatScore A t x y ∂σ := by
  letI : IsFiniteMeasure σ := hσ.1
  let k := kernel n t x
  let R := complementaryHeatScore A t x
  let q := firstVariationCorrectedGradient σ F t x
  let e := firstVariationError σ F t x
  have hF : Integrable F σ := hσ.2.2.2.2.1.integrable (by norm_num)
  have hen : ⟪e,x⟫_ℝ = 0 := by
    rw [show ⟪e,x⟫_ℝ = ∫ y, k y*⟪F y,densityKilling x x y⟫_ℝ ∂σ from
      firstVariationError_pairing hn hσ.2.1 hF ht hx x]
    have hL (y : Amb n) : densityKilling x x y = 0 := by
      change (n:ℝ)⁻¹ • planeKilling x x y = 0
      rw [planeKilling_apply,sub_self,smul_zero]
    simp only [hL,inner_zero_right,mul_zero,integral_zero]
  have hqt : ⟪q,x⟫_ℝ = 0 := by
    change ⟪gradS (firstVariationDensity σ t) x-e,x⟫_ℝ = 0
    rw [inner_sub_left,gradS,proj_tangent hn hx,hen,sub_self]
  let u (y : Amb n) := ⟪gradS k y,complement A y (densityKilling x q y)⟫_ℝ
  let p := firstVariationDensity σ t x
  have hp : 0 < p := firstVariationDensity_positive hn hσ.2.1 hMass ht hx
  have hk : Integrable k σ := (finite_round_param hσ.2.1).integrable (kernel_slice hn ht x).continuous
  have hk₀ : ∀ᵐ y ∂σ, 0 ≤ k y := hσ.2.1.mono fun y hy => (kernel_positive hn ht hx hy).le
  obtain ⟨hRI,hR₀⟩ := complementaryHeatScore_integrable hn hσ ht hx
  obtain ⟨hSqI,hSq⟩ := integral_sqrt_mul_sqrt σ hk hRI hk₀ hR₀
  by_cases hq : q = 0
  · change ‖q‖^2/p ≤ _
    rw [hq,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_div]
    exact integral_nonneg_of_ae hR₀
  have hEq : ‖q‖^2 = -(∫ y,u y ∂σ) := by
    rw [← real_inner_self_eq_norm_sq]
    have he : ⟪e,q⟫_ℝ = ∫ y,k y*⟪F y,densityKilling x q y⟫_ℝ ∂σ :=
      firstVariationError_pairing hn hσ.2.1 hF ht hx q
    have hd := firstVariation_heat_gradient_decomposition hn hσ ht hx hqt
    change ⟪gradS (firstVariationDensity σ t) x,q⟫_ℝ =
      -(∫ y,u y ∂σ) + ∫ y,k y*⟪F y,densityKilling x q y⟫_ℝ ∂σ at hd
    change ⟪gradS (firstVariationDensity σ t) x-e,q⟫_ℝ = _
    rw [inner_sub_left,he,hd,add_sub_cancel_right]
  have hu : Integrable u σ := (firstVariation_killing_pairing_integrable hσ (kernel_slice hn ht x) x q).1
  have hBound : ‖q‖^2 ≤ Real.sqrt p*Real.sqrt (∫ y,R y ∂σ)*‖q‖ := by
    have hi := integral_mono_ae hu.neg (hSqI.mul_const ‖q‖) (by
      filter_upwards [hσ.2.1,hσ.2.2.2.1] with y hy hA
      exact (neg_le_abs (u y)).trans (densityKilling_complementaryScore_bound hn ht hx hy hqt hA))
    change (∫ y,-u y ∂σ) ≤ ∫ y, Real.sqrt (k y)*Real.sqrt (R y)*‖q‖ ∂σ at hi
    rw [integral_neg,integral_mul_const,← hEq] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right hSq (norm_nonneg _))
  have hqnorm : ‖q‖ ≤ Real.sqrt p*Real.sqrt (∫ y,R y ∂σ) := by
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hq)
    simpa only [pow_two] using hBound
  have hQ := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hqnorm
  rw [mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt (integral_nonneg_of_ae hR₀)] at hQ
  exact (div_le_iff₀ hp).mpr (hQ.trans_eq (mul_comm _ _))

end YauGap.Selection
