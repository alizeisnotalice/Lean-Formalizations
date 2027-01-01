module

public import Gap.Endpoint.WeakPositiveTrace
public import Gap.Angular.SobolevClipping

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace ENNReal

/-- Closure of the positive trace under almost-everywhere convergence.
The integrability conclusion is obtained from the finite bound and
Fatou's lemma. -/
theorem positive_trace_ae_limit {X B : Type*} [MeasurableSpace X] [NormedAddCommGroup B]
    {μ : Measure X} {w : X → ℝ} (hw : AEStronglyMeasurable w μ) (hw₀ : 0 ≤ᵐ[μ] w)
    {f : X → B} {F : ℕ → X → B}
    (hf : AEStronglyMeasurable f μ) (hF : ∀ j, AEStronglyMeasurable (F j) μ)
    (hPoint : ∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (𝓝 (f x)))
    {C : ℕ → ℝ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hCL : Tendsto C atTop (𝓝 C₀))
    (hI : ∀ j, Integrable (fun x => w x*‖F j x‖^2) μ)
    (hB : ∀ j, (∫ x,w x*‖F j x‖^2 ∂μ) ≤ C j) :
    Integrable (fun x => w x*‖f x‖^2) μ ∧
      (∫ x,w x*‖f x‖^2 ∂μ) ≤ C₀ := by
  let g := fun j x => ENNReal.ofReal (w x*‖F j x‖^2)
  let z := fun x => ENNReal.ofReal (w x*‖f x‖^2)
  have hMeas (j : ℕ) : AEMeasurable (g j) μ :=
    (hw.mul ((hF j).norm.pow 2)).aemeasurable.ennreal_ofReal
  have hA : ∀ᵐ x ∂μ, z x = liminf (fun j => g j x) atTop := by
    filter_upwards [hPoint] with x hx
    have h := ENNReal.continuous_ofReal.tendsto (w x*‖f x‖^2) |>.comp ((hx.norm.pow 2).const_mul (w x))
    exact h.liminf_eq.symm
  have hI₀ : ∀ j, 0 ≤ᵐ[μ] fun x => w x*‖F j x‖^2 :=
    fun j => hw₀.mono fun x hx => mul_nonneg hx (sq_nonneg _)
  have hFb (j : ℕ) : (∫⁻ x,g j x ∂μ) ≤ ENNReal.ofReal (C j) := by
    have hh := ofReal_integral_eq_lintegral_ofReal (hI j) (hI₀ j)
    change ENNReal.ofReal (∫ x,w x*‖F j x‖^2 ∂μ) = ∫⁻ x,g j x ∂μ at hh
    rw [← hh]
    exact ENNReal.ofReal_le_ofReal (hB j)
  have hFin : (∫⁻ x,z x ∂μ) ≤ ENNReal.ofReal C₀ := by
    calc
      _ = ∫⁻ x,liminf (fun j => g j x) atTop ∂μ := lintegral_congr_ae hA
      _ ≤ liminf (fun j => ∫⁻ x,g j x ∂μ) atTop := lintegral_liminf_le' hMeas
      _ ≤ liminf (fun j => ENNReal.ofReal (C j)) atTop :=
        liminf_le_liminf (Eventually.of_forall hFb)
      _ = _ := (ENNReal.continuous_ofReal.tendsto C₀ |>.comp hCL).liminf_eq
  have hz₀ : 0 ≤ᵐ[μ] fun x => w x*‖f x‖^2 := hw₀.mono fun x hx => mul_nonneg hx (sq_nonneg _)
  have hz : Integrable (fun x => w x*‖f x‖^2) μ :=
    ⟨hw.mul (hf.norm.pow 2),(hasFiniteIntegral_iff_ofReal hz₀).2
      (hFin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hz,?_⟩
  exact (ENNReal.ofReal_le_ofReal_iff hC₀).1
    ((ofReal_integral_eq_lintegral_ofReal hz hz₀).le.trans hFin)

/-- The actual scalar positive trace (M:37) on the closed physical
volume H¹ graph, with a nonnegative integrable heat source. -/
theorem round_weak_single_time_trace {n : ℕ} (hn : 0 < n)
    {F y : Amb n → ℝ} {dy : Amb n → Amb n}
    (hF : Integrable F (round n)) (hF₀ : 0 ≤ᵐ[round n] F)
    (hY : VolumeHOne y dy) {l B : ℝ} (hl : 0 < l) (hB : 0 ≤ B)
    (hHeat : ∀ᵐ x ∂round n, positiveHeatPrimitive n l F x ≤ ENNReal.ofReal B) :
    Integrable (fun x => F x*y x^2) (round n) ∧
      (∫ x,F x*y x^2 ∂round n) ≤
        B/(1-Real.exp (-1))*(∫ x,l⁻¹*y x^2+‖dy x‖^2 ∂round n) := by
  obtain ⟨U,hU,hMass,hGrad,hPoint⟩ := volumeHOne_ae_approximation hY
  let μ := round n
  let K := B/(1-Real.exp (-1))
  let A := fun (y : Amb n → ℝ) => ∫ x,(y x)^2 ∂μ
  let D := fun (y : Amb n → Amb n) => ∫ x,‖y x‖^2 ∂μ
  let E := fun k => K*(l⁻¹*A (U k)+D (gradS (U k)))
  have hK : 0 ≤ K := div_nonneg hB (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))
  have hC₀ : 0 ≤ K*(l⁻¹*A y+D dy) :=
    mul_nonneg hK (add_nonneg (mul_nonneg (inv_nonneg.mpr hl.le) (integral_nonneg fun _ => sq_nonneg _))
      (integral_nonneg fun _ => sq_nonneg _))
  have hUL (j : ℕ) : MemLp (U j) 2 μ := memLp_roundSupport (round_support n) (hU j).continuous
  have hGL (j : ℕ) : MemLp (gradS (U j)) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hU j)).continuous
  have hML := ((tendsto_toLp_of_norm_sq_difference hUL hY.1
    (by simpa only [Real.norm_eq_abs,sq_abs] using hMass)).norm).pow 2
  have hDL := ((tendsto_toLp_of_norm_sq_difference hGL hY.2.1 hGrad).norm).pow 2
  simp only [norm_sq_toLp,Real.norm_eq_abs,sq_abs] at hML
  simp only [norm_sq_toLp] at hDL
  have hE : Tendsto E atTop (𝓝 (K*(l⁻¹*A y+D dy))) :=
    ((hML.const_mul l⁻¹).add hDL).const_mul K
  have hFin (j : ℕ) : Integrable (fun x => F x*‖U j x‖^2) μ := by
    obtain ⟨M,hM⟩ := norm_ae_bounded_round (round_support n) ((hU j).continuous.norm.pow 2).continuousOn
    apply (hF.norm.mul_const M).mono' (hF.aestronglyMeasurable.mul ((hU j).continuous.aestronglyMeasurable.norm.pow 2))
    filter_upwards [hM] with x hx
    change ‖F x*‖U j x‖^2‖ ≤ ‖F x‖*M
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  have hEst (j : ℕ) : (∫ x,F x*‖U j x‖^2 ∂μ) ≤ E j := by
    have he := round_positive_trace_integrable hn hF hF₀ (hU j) hl hB hHeat
    have hi : Integrable (fun x => l⁻¹*(U j x)^2) μ :=
      ((hUL j).integrable_sq).const_mul l⁻¹
    have hj : Integrable (fun x => ‖gradS (U j) x‖^2) μ := (hGL j).integrable_norm_pow (p := 2) (by norm_num)
    rw [integral_add hi hj,integral_const_mul] at he
    simpa only [E,A,D,K,Real.norm_eq_abs,sq_abs] using he
  obtain ⟨hi,hBound⟩ := positive_trace_ae_limit hF.aestronglyMeasurable hF₀ hY.1.aestronglyMeasurable
    (fun j => (hU j).continuous.aestronglyMeasurable) hPoint hC₀ hE hFin hEst
  have hI : Integrable (fun x => l⁻¹*y x^2) μ := hY.1.integrable_sq.const_mul _
  have hJ : Integrable (fun x => ‖dy x‖^2) μ := hY.2.1.integrable_norm_pow (p := 2) (by norm_num)
  rw [integral_add hI hJ,integral_const_mul]
  exact ⟨by simpa only [Real.norm_eq_abs,sq_abs] using hi,by simpa only [Real.norm_eq_abs,sq_abs] using hBound⟩

end YauGap.Recovery
