module

public import Gap.Recovery.PositiveTraceIntegrableField

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {n : ℕ}

/-- Closure of physical trace bounds along simultaneous strong L²
convergence of section values and their genuine Hilbert derivatives. -/
theorem round_positive_trace_closed_section
    {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {F : Amb n → ℝ} (hF : Integrable F (round n)) (hF₀ : 0 ≤ᵐ[round n] F)
    {Y : Amb n → H} {g : Amb n → G} {U : ℕ → Amb n → H} {D : ℕ → Amb n → G}
    (hY : MemLp Y 2 (round n)) (hg : MemLp g 2 (round n))
    (hU : ∀ j,MemLp (U j) 2 (round n)) (hD : ∀ j,MemLp (D j) 2 (round n))
    (hMass : Tendsto (fun j => ∫ x,‖U j x-Y x‖^2 ∂round n) atTop (𝓝 0))
    (hGrad : Tendsto (fun j => ∫ x,‖D j x-g x‖^2 ∂round n) atTop (𝓝 0))
    {l B : ℝ} (hl : 0 < l) (hB : 0 ≤ B)
    (hSmooth : ∀ j, Integrable (fun x => F x*‖U j x‖^2) (round n) ∧
      (∫ x,F x*‖U j x‖^2 ∂round n) ≤
        B/(1-Real.exp (-1))*(∫ x,l⁻¹*‖U j x‖^2+‖D j x‖^2 ∂round n)) :
    Integrable (fun x => F x*‖Y x‖^2) (round n) ∧
      (∫ x,F x*‖Y x‖^2 ∂round n) ≤
        B/(1-Real.exp (-1))*(∫ x,l⁻¹*‖Y x‖^2+‖g x‖^2 ∂round n) := by
  let μ := round n
  let K := B/(1-Real.exp (-1))
  let R := fun u : Amb n → H => ∫ x,‖u x‖^2 ∂μ
  let S := fun v : Amb n → G => ∫ x,‖v x‖^2 ∂μ
  let E := fun j => K*(l⁻¹*R (U j)+S (D j))
  let E₀ := K*(l⁻¹*R Y+S g)
  have hM := tendsto_toLp_of_norm_sq_difference hU hY hMass
  have hG := tendsto_toLp_of_norm_sq_difference hD hg hGrad
  have hRM : Tendsto (fun j => R (U j)) atTop (𝓝 (R Y)) := by
    simpa only [R,norm_sq_toLp] using hM.norm.pow 2
  have hSG : Tendsto (fun j => S (D j)) atTop (𝓝 (S g)) := by
    simpa only [S,norm_sq_toLp] using hG.norm.pow 2
  have hEL : Tendsto E atTop (𝓝 E₀) := ((hRM.const_mul l⁻¹).add hSG).const_mul K
  have hK : 0 ≤ K := div_nonneg hB (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))
  have hE₀ : 0 ≤ E₀ := mul_nonneg hK
    (add_nonneg (mul_nonneg (inv_nonneg.mpr hl.le) (integral_nonneg fun _ => sq_nonneg _))
      (integral_nonneg fun _ => sq_nonneg _))
  have hIn : TendstoInMeasure μ U atTop Y :=
    (tendstoInMeasure_of_tendsto_Lp hM).congr (fun j => (hU j).coeFn_toLp) hY.coeFn_toLp
  obtain ⟨j,hj,hPoint⟩ := hIn.exists_seq_tendsto_ae
  have hE (k : ℕ) : (∫ x,F x*‖U k x‖^2 ∂μ) ≤ E k := by
    have h := (hSmooth k).2
    rw [integral_add (((hU k).integrable_norm_pow (p := 2) (by norm_num)).const_mul l⁻¹)
      ((hD k).integrable_norm_pow (p := 2) (by norm_num)),integral_const_mul] at h
    exact h
  obtain ⟨hI,hBound⟩ := positive_trace_ae_limit hF.aestronglyMeasurable hF₀ hY.aestronglyMeasurable
    (fun k => (hU (j k)).aestronglyMeasurable) hPoint hE₀ (hEL.comp hj.tendsto_atTop)
    (fun k => (hSmooth (j k)).1) (fun k => hE (j k))
  rw [integral_add ((hY.integrable_norm_pow (p := 2) (by norm_num)).const_mul l⁻¹)
    (hg.integrable_norm_pow (p := 2) (by norm_num)),integral_const_mul]
  exact ⟨hI,hBound⟩

/-- Tangent vector fields in the closed physical volume H¹ graph,
with true covariant derivatives in Hilbert--Schmidt coordinates. -/
def VolumeTangentVectorHOne (Y : Amb n → Amb n) (g : Amb n → TensorCoordinates n) : Prop :=
  MemLp Y 2 (round n) ∧ MemLp g 2 (round n) ∧
  ∃ U : ℕ → Amb n → Amb n,
    (∀ j,ContDiff ℝ ∞ (U j)) ∧ (∀ j x,‖x‖ = Real.sqrt n → ⟪U j x,x⟫_ℝ = 0) ∧
    Tendsto (fun j => ∫ x,‖U j x-Y x‖^2 ∂round n) atTop (𝓝 0) ∧
    Tendsto (fun j => ∫ x,‖Geometry.tensorCoordinates (covD (U j) x)-g x‖^2 ∂round n) atTop (𝓝 0)

theorem round_positive_trace_weak_tangentVector (hn : 0 < n)
    {F : Amb n → ℝ} (hF : Integrable F (round n)) (hF₀ : 0 ≤ᵐ[round n] F)
    {Y : Amb n → Amb n} {g : Amb n → TensorCoordinates n} (h : VolumeTangentVectorHOne Y g)
    {l B : ℝ} (hl : 0 < l) (hB : 0 ≤ B)
    (hHeat : ∀ᵐ x ∂round n, positiveHeatPrimitive n l F x ≤ ENNReal.ofReal B) :
    Integrable (fun x => F x*‖Y x‖^2) (round n) ∧
      (∫ x,F x*‖Y x‖^2 ∂round n) ≤
        B/(1-Real.exp (-1))*(∫ x,l⁻¹*‖Y x‖^2+‖g x‖^2 ∂round n) := by
  obtain ⟨hY,hg,U,hU,hTan,hMass,hGrad⟩ := h
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  let D := fun j x => J (covD (U j) x)
  have hDc (j : ℕ) : Continuous (D j) := J.continuous.comp (contDiff_covD (hU j)).continuous
  refine round_positive_trace_closed_section hF hF₀ hY hg
    (fun j => memLp_roundSupport (round_support n) (hU j).continuous)
    (fun j => memLp_roundSupport (round_support n) (hDc j)) hMass hGrad hl hB ?_
  intro j
  apply round_positive_trace_integrable_field hn hF hF₀ (hU j) (fun x => ‖D j x‖^2)
    ((hDc j).norm.pow 2) _ hl hB hHeat
  intro ε hε x hx
  have hMetric (v : Amb n) : ⟪U j x,fderiv ℝ (U j) x (proj x v)⟫_ℝ = ⟪U j x,covD (U j) x v⟫_ℝ := by
    change ⟪U j x,fderiv ℝ (U j) x (proj x v)⟫_ℝ =
      ⟪U j x,proj x (fderiv ℝ (U j) x (proj x v))⟫_ℝ
    rw [← proj_inner_swap x,proj_eq_self_of_tangent (hTan j x hx)]
  have hG := regularizedLength_gradS_bound hε (hU j) (covD (U j) x) hMetric
  exact (pow_le_pow_left₀ (norm_nonneg _) hG 2).trans (round_opNorm_sq_le_hsSq (covD (U j) x))

end YauGap.Recovery
