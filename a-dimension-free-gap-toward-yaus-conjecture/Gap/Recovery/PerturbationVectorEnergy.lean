module

public import Gap.Recovery.PositiveRankThreeTrace
public import Gap.Recovery.PositiveTraceVector
public import Gap.Angular.TensorColumnEnergy

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

private theorem vector_length_gradSq_le_covD {Y : Amb n → Amb n}
    (hY : ContDiff ℝ ∞ Y) {x : Amb n} (hTan : ⟪Y x,x⟫_ℝ = 0) {ε : ℝ} (hε : 0 < ε) :
    ‖gradS (regularizedLength ε Y) x‖^2 ≤ hsSq (covD Y x) := by
  have hMetric (v : Amb n) : ⟪Y x, fderiv ℝ Y x (proj x v)⟫_ℝ = ⟪Y x, covD Y x v⟫_ℝ := by
    change ⟪Y x, fderiv ℝ Y x (proj x v)⟫_ℝ = ⟪Y x, proj x (fderiv ℝ Y x (proj x v))⟫_ℝ
    rw [← proj_inner_swap x,proj_eq_self_of_tangent hTan]
  exact (pow_le_pow_left₀ (norm_nonneg _) (regularizedLength_gradS_bound hε hY (covD Y x) hMetric) 2).trans
    (round_opNorm_sq_le_hsSq _)

/-- Weighted one-form trace for the actual positive heat potential (M:37). -/
theorem actual_round_weighted_positive_trace_vector (hn : 0 < n)
    {ρ V : Amb n → ℝ} (hρ : Continuous ρ) (hV : Continuous V)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0)
    {l B : ℝ} (hl : 0 < l) (hB : 0 ≤ B)
    (hρPos : ∀ᵐ x ∂round n, 0 ≤ ρ x) (hVPos : ∀ᵐ x ∂round n, 0 ≤ V x)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t (fun y => ρ y*V y) x) ≤ B) :
    (∫ x, ‖Y x‖^2*V x ∂weighted ρ) ≤ B/(1-Real.exp (-1))*
      (∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n) :=
  actual_round_weighted_positive_trace_length_majorant hn hρ hV hY (fun x => hsSq (covD Y x))
    (continuous_hsSq.comp (contDiff_covD hY).continuous)
    (fun _ he x hx => vector_length_gradSq_le_covD hY (hTan x hx) he) hl hB hρPos hVPos hFirst

/-- The smooth one-form multiplier needed by the divergence dual in (M:39). -/
theorem actual_vector_perturbation_gradient_multiplier (hn : 0 < n)
    {ρ V K U : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (hV : Continuous V) (hK : Continuous K) (hU : ContDiff ℝ ∞ U)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0)
    {s l q : ℝ} (hs : 0 < s) (hl : 0 < l) (hq : 0 ≤ q)
    (hVpos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x)
    (hKU : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ K x ∧ K x ≤ 2*V x ∧ 0 ≤ U x ∧ U x ≤ 2*q)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t (fun y => ρ y*V y) x) ≤ s*q)
    (hP : ∀ x, ‖x‖ = Real.sqrt n →
      -s*lapS U x = ρ x*K x - heatApply (kernel n) l (fun y => ρ y*K y) x) :
    (∫ x, ‖Y x‖^2*‖gradS U x‖^2 ∂round n) ≤
      (16+8/(1-Real.exp (-1)))*q^2*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n) :=
  round_perturbation_length_gradient_multiplier hn h hV hK hU hY (fun x => hsSq (covD Y x))
    (continuous_hsSq.comp (contDiff_covD hY).continuous)
    (fun _ he x hx => vector_length_gradSq_le_covD hY (hTan x hx) he) hs hl hq hVpos hKU hFirst hP

private theorem hsSq_add_bound (A B : End n) : hsSq (A+B) ≤ 2*hsSq A+2*hsSq B := by
  let a := Geometry.tensorCoordinates A
  let b := Geometry.tensorCoordinates B
  have he : hsSq (A+B) = ‖a+b‖^2 := by unfold hsSq a b; rw [map_add]
  rw [he]
  change ‖a+b‖^2 ≤ 2*‖a‖^2+2*‖b‖^2
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (by nlinarith only [sq_nonneg (‖a‖-‖b‖)])

private theorem hsSq_inner_smulRight (u v : Amb n) :
    hsSq ((innerSL ℝ u).smulRight v) = ‖u‖^2*‖v‖^2 := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  rw [hsSq_eq_sum_columns]
  change (∑ i, ‖⟪u,e i⟫_ℝ • v‖^2) = _
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← Finset.sum_mul]
  have h := e.sum_sq_norm_inner_left u
  simp only [Real.norm_eq_abs,sq_abs] at h
  rw [h]

/-- The covariant vector product estimate includes the actual Hilbert--Schmidt
cost of the rank-one derivative of the scalar factor. -/
theorem covD_product_hsSq_le {a : Amb n → ℝ} {Y : Amb n → Amb n}
    (ha : ContDiff ℝ ∞ a) (hY : ContDiff ℝ ∞ Y) {x : Amb n}
    (hTan : ⟪Y x,x⟫_ℝ = 0) :
    hsSq (covD (fun y => a y • Y y) x) ≤
      2*(a x)^2*hsSq (covD Y x)+2*‖gradS a x‖^2*‖Y x‖^2 := by
  rw [covD_scalar_mul_tangent ha hY hTan]
  exact (hsSq_add_bound _ _).trans_eq (by rw [hsSq_smul,hsSq_inner_smulRight]; ring)

/-- Actual tangent-vector rough (H^1) control for multiplication by the
positive perturbation factor (1+\kappa U), as used in (M:39). -/
theorem actual_vector_perturbation_factor_energy (hn : 0 < n)
    {ρ V K U : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (hV : Continuous V) (hK : Continuous K) (hU : ContDiff ℝ ∞ U)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0)
    {s l q κ : ℝ} (hs : 0 < s) (hl : 0 < l) (hq : 0 ≤ q)
    (hκ : 0 ≤ κ) (hκq : κ*q ≤ 1/2)
    (hVpos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x)
    (hKU : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ K x ∧ K x ≤ 2*V x ∧ 0 ≤ U x ∧ U x ≤ 2*q)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t (fun y => ρ y*V y) x) ≤ s*q)
    (hP : ∀ x, ‖x‖ = Real.sqrt n →
      -s*lapS U x = ρ x*K x - heatApply (kernel n) l (fun y => ρ y*K y) x) :
    let Z := fun x => (1+κ*U x) • Y x
    (∫ x,l⁻¹*‖Z x‖^2+hsSq (covD Z x) ∂round n) ≤
      (8+(16+8/(1-Real.exp (-1)))/2)*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n) := by
  let a := fun x => 1+κ*U x
  let Z := fun x => a x • Y x
  let D := fun x => l⁻¹*‖Y x‖^2+hsSq (covD Y x)
  let E := fun x => ‖Y x‖^2*‖gradS U x‖^2
  let c := 16+8/(1-Real.exp (-1))
  have hExp : 0 < 1-Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have ha : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_const.mul hU)
  have hZ : ContDiff ℝ ∞ Z := ha.smul hY
  have hD : Continuous D := ((hY.continuous.norm.pow 2).const_mul l⁻¹).add (continuous_hsSq.comp (contDiff_covD hY).continuous)
  have hE : Continuous E := (hY.continuous.norm.pow 2).mul ((contDiff_gradS hU).continuous.norm.pow 2)
  have hI (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ D x :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr hl.le) (sq_nonneg _)) (sq_nonneg _)
  have hMain : (∫ x,l⁻¹*‖Z x‖^2+hsSq (covD Z x) ∂round n) ≤
      8*(∫ x,D x ∂round n)+2*κ^2*(∫ x,E x ∂round n) := by
    have hDI : Integrable D (round n) := (Smoothing.round_param n).integrable hD
    have hEI : Integrable E (round n) := (Smoothing.round_param n).integrable hE
    have hZC : Continuous (fun x => l⁻¹*‖Z x‖^2+hsSq (covD Z x)) :=
      ((hZ.continuous.norm.pow 2).const_mul l⁻¹).add (continuous_hsSq.comp (contDiff_covD hZ).continuous)
    rw [← integral_const_mul,← integral_const_mul,← integral_add (hDI.const_mul 8) (hEI.const_mul (2*κ^2))]
    refine integral_mono_ae ((Smoothing.round_param n).integrable hZC)
      ((hDI.const_mul _).add (hEI.const_mul _)) ?_
    filter_upwards [round_support n] with x hx
    have ha₀ : 0 ≤ a x := by unfold a; have := (hKU x hx).2.2.1; positivity
    have ha₁ : a x ≤ 2 := by
      have h := mul_le_mul_of_nonneg_left (hKU x hx).2.2.2 hκ
      change 1+κ*U x ≤ 2
      nlinarith only [h,hκq]
    have hA : a x^2 ≤ 4 := (pow_le_pow_left₀ ha₀ ha₁ 2).trans_eq (by norm_num)
    have hGrad : gradS a x = κ • gradS U x := by
      let b : Amb n → ℝ := fun _ => 1
      have hb : ContDiff ℝ ∞ b := contDiff_const
      have hκU : ContDiff ℝ ∞ (κ • U) := hU.const_smul κ
      change gradS (b+κ • U) x = _
      rw [Moving.gradS_add hb hκU,Pi.add_apply,gradS_const_smul κ U x]
      simp [b,gradS,gradient]
    have h₁ := covD_product_hsSq_le ha hY (hTan x hx)
    have h₂ : ‖Z x‖^2 = a x^2*‖Y x‖^2 := by change ‖a x • Y x‖^2 = _; rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    change l⁻¹*‖Z x‖^2+hsSq (covD Z x) ≤ 8*D x+(2*κ^2)*E x
    rw [h₂]
    change hsSq (covD Z x) ≤ _ at h₁
    rw [hGrad,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h₁
    have h₃ := mul_le_mul_of_nonneg_right hA (show 0 ≤ l⁻¹*‖Y x‖^2 by positivity)
    have h₄ := mul_le_mul_of_nonneg_right hA
      (show 0 ≤ hsSq (covD Y x) from sq_nonneg _)
    unfold D E
    have h₅ := mul_nonneg (inv_nonneg.mpr hl.le) (sq_nonneg ‖Y x‖)
    linarith only [h₁,h₃,h₄,h₅]
  have hMul := actual_vector_perturbation_gradient_multiplier hn h hV hK hU hY hTan hs hl hq hVpos hKU hFirst hP
  have hD₀ : 0 ≤ ∫ x,D x ∂round n := integral_nonneg_of_ae ((round_support n).mono hI)
  have hE₁ : (∫ x,E x ∂round n) ≤ c*q^2*(∫ x,D x ∂round n) := hMul
  have hAbs : (κ*q)^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ (mul_nonneg hκ hq) hκq 2
  have hP' := mul_le_mul_of_nonneg_left hAbs (show 0 ≤ 2*c*(∫ x,D x ∂round n) by positivity)
  have hScaled := mul_le_mul_of_nonneg_left hE₁ (show 0 ≤ 2*κ^2 by positivity)
  change _ ≤ (8+c/2)*(∫ x,D x ∂round n)
  linarith only [hMain,hScaled,hP']

end YauGap.Recovery
