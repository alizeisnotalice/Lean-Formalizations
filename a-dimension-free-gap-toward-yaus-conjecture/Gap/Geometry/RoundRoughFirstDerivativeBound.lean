module

public import Gap.Geometry.RoughHeatEnergyInterpolation

/-! # Dimension-free variance and first derivative bounds for true rough heat -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
open YauGap.Selection YauGap.Recovery

namespace YauGap.Geometry

variable {n : ℕ}

private theorem tensorGradientSq_eqOn_round (hn : 0 < n) {V W : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (he : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → V y = W y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    tensorGradientSq V x = tensorGradientSq W x := by
  unfold tensorGradientSq
  dsimp only
  apply Finset.sum_congr rfl
  intro i _
  rw [covDTensor_eqOn_round hn hV hW he hx]

theorem tensorGradientSq_nonneg (V : Amb n → End n) (x : Amb n) :
    0 ≤ tensorGradientSq V x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The first tensor estimate of (T15) for the genuine geometric rough heat. -/
theorem roundRoughHeat_gradient_variance (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ a b, ⟪a,V y b⟫_ℝ = ⟪b,V y a⟫_ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    let U := roundRoughHeat (by omega : 0 < n) (Real.toNNReal t) V
    2*t*Real.exp (-12*t)*tensorGradientSq U x ≤
      heatApply (Heat.kernel n) t (fun y => hsSq (V y)) x - hsSq (U x) := by
  have hn0 : 0 < n := by omega
  let U := fun r => roundRoughHeat hn0 (Real.toNNReal r) V
  let E := fun r y => hsSq (U r y)
  let F := fun r => heatApply (Heat.kernel n) (t-r) (E r) x
  let R := fun r => -2 * heatApply (Heat.kernel n) (t-r) (tensorGradientSq (U r)) x
  let G := tensorGradientSq (U t) x
  let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  have hE (r : ℝ) (_hr : r ∈ Icc 0 t) : ContDiff ℝ ∞ (E r) :=
    (J.contDiff.comp (roundRoughHeat_contDiff hn0 _ hV)).norm_sq ℝ
  have hEC : ContinuousOn (Function.uncurry E) (Icc 0 t ×ˢ {y | ‖y‖ = Real.sqrt (n : ℝ)}) :=
    ((J.continuous.comp (roundRoughHeat_joint_continuous hn0 hV)).norm.pow 2).continuousOn
  let μ := Measure.dirac x
  have hμ : IsProbabilityMeasure μ := MeasureTheory.Measure.dirac.isProbabilityMeasure
  have hSup : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ) :=
    (ae_dirac_iff (isClosed_eq continuous_norm continuous_const).measurableSet).2 hx
  have hFc : ContinuousOn F (Icc 0 t) := by
    have h := heat_moving_supported_integral_continuous hn0 hμ hSup (Heat.actual_heat_kernel hn0) hE hEC
    simpa only [F,μ,integral_dirac] using h
  have hFD (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivAt F (R r) r :=
    roundRoughHeat_interpolation_derivative hn0 hV hTan hSym hx hr.1 hr.2
  have hR (r : ℝ) (hr : r ∈ Ioo 0 t) : R r ≤ -2*Real.exp (-12*t)*G := by
    have htr : 0 < t-r := sub_pos.mpr hr.2
    have hr' : 0 ≤ r := hr.1.le
    have hu : ContDiff ℝ ∞ (U r) := roundRoughHeat_contDiff hn0 _ hV
    have hU' : TangentRoundTensor (U r) := roundRoughHeat_tangent hn0 _ hV hTan hSym
    have hSem (y) (hy : ‖y‖ = Real.sqrt (n : ℝ)) :
        U t y = roundRoughHeat hn0 (Real.toNNReal (t-r)) (U r) y := by
      have h := roundRoughHeat_semigroup hn0 (Real.toNNReal r) (Real.toNNReal (t-r)) hV hy
      rw [← Real.toNNReal_add hr' htr.le, show r+(t-r)=t by ring] at h
      exact h
    have hG := tensorGradientSq_eqOn_round hn0 (roundRoughHeat_contDiff hn0 _ hV)
      (roundRoughHeat_contDiff hn0 _ hu) hSem hx
    have hProp := roundRoughHeat_gradient_propagation hn (Real.toNNReal (t-r)) hu hU' hx
    rw [← hG,Real.coe_toNNReal _ htr.le,
      scalarRotationHeat_eq_heatApply hn0 htr (tensorGradientSq_contDiff hu).continuous hx] at hProp
    let Q := heatApply (Heat.kernel n) (t-r) (tensorGradientSq (U r)) x
    have hQ : 0 ≤ Q := nonneg_of_mul_nonneg_right
      ((tensorGradientSq_nonneg (U t) x).trans hProp) (Real.exp_pos _)
    have hFactor : Real.exp (-12*t)*Real.exp (12*(t-r)) = Real.exp (-12*r) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hScaled : Real.exp (-12*t)*G ≤ Q := calc
      _ ≤ Real.exp (-12*t)*(Real.exp (12*(t-r))*Q) :=
        mul_le_mul_of_nonneg_left hProp (Real.exp_pos _).le
      _ = Real.exp (-12*r)*Q := by rw [← mul_assoc,hFactor]
      _ ≤ Q := mul_le_of_le_one_left hQ (Real.exp_le_one_iff.mpr (by linarith))
    change -2*Q ≤ -2*Real.exp (-12*t)*G
    linarith only [hScaled]
  obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_slope F R ht hFc hFD
  have h := hR c hc
  rw [hc',sub_zero] at h
  have h' := (div_le_iff₀ ht).mp h
  have hf0 : F 0 = heatApply (Heat.kernel n) t (fun y => hsSq (V y)) x := by
    simp only [F,E,U,sub_zero,Real.toNNReal_zero,roundRoughHeat_zero]
  have hft : F t = hsSq (U t x) := by
    simp only [F,E,sub_self,heatApply,ite_true]
  rw [hf0,hft] at h'
  change 2*t*Real.exp (-12*t)*G ≤ heatApply (Heat.kernel n) t (fun y => hsSq (V y)) x - hsSq (U t x)
  linarith only [h']

theorem roundRoughHeat_gradient_sup (hn : 2 ≤ n) {t M : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hM : 0 ≤ M) {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ a b, ⟪a,V y b⟫_ℝ = ⟪b,V y a⟫_ℝ)
    (hB : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ‖tensorCoordinates (V y)‖ ≤ M)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    Real.sqrt (tensorGradientSq (roundRoughHeat (by omega : 0 < n) (Real.toNNReal t) V) x)
      ≤ Real.exp 6 * M / Real.sqrt t := by
  have hn0 : 0 < n := by omega
  let U := roundRoughHeat hn0 (Real.toNNReal t) V
  let G := tensorGradientSq U x
  let f := fun y => hsSq (V y)
  let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  have hf : Continuous f := (J.continuous.comp hV.continuous).norm.pow 2
  have hUpper := round_heatKernel_apply_abs_le (Heat.actual_heat_kernel hn0)
    hf (M^2) (fun y hy => by
      change |‖J (V y)‖^2| ≤ M^2
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB y hy) 2) ht.le hx
  have hVar := roundRoughHeat_gradient_variance hn ht hV hTan hSym hx
  have hQ : 0 ≤ hsSq (U x) := sq_nonneg _
  have h0 : 2*t*Real.exp (-12*t)*G ≤ M^2 :=
    hVar.trans (by linarith only [hQ,hUpper,le_abs_self (heatApply (Heat.kernel n) t f x)])
  have h1 : 2*t*G ≤ Real.exp (12*t)*M^2 := by
    have h := mul_le_mul_of_nonneg_left h0 (Real.exp_pos (12*t)).le
    have he : Real.exp (12*t)*Real.exp (-12*t) = 1 := by
      rw [← Real.exp_add,show 12*t + -12*t=0 by ring,Real.exp_zero]
    calc
      _ = Real.exp (12*t)*(2*t*Real.exp (-12*t)*G) := by
        calc
          _ = (Real.exp (12*t)*Real.exp (-12*t))*(2*t*G) := by rw [he,one_mul]
          _ = _ := by ring
      _ ≤ _ := h
  have h2 : t*G ≤ (Real.exp 6 * M)^2 := by
    have h := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (show 12*t ≤ 12 by linarith)) (sq_nonneg M)
    have hSq : (Real.exp 6)^2 = Real.exp 12 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [mul_pow,hSq]
    nlinarith only [h1,h,tensorGradientSq_nonneg U x,ht]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (div_nonneg (mul_nonneg (Real.exp_pos _).le hM) (Real.sqrt_nonneg _))).mp
  rw [Real.sq_sqrt (tensorGradientSq_nonneg U x),div_pow,Real.sq_sqrt ht.le,le_div_iff₀ ht,mul_comm]
  exact h2

end YauGap.Geometry
