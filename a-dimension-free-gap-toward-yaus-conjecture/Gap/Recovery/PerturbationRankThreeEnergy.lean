module

public import Gap.Recovery.PositiveRankThreeTrace
public import Gap.Geometry.RankThreeStabilizer
public import Gap.Geometry.RankThreeTimeDual

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

/-- The covariant derivative of a scalar multiple of a true tangent
three-tensor, retaining the full product term. -/
theorem covDRankThree_scalar_product {a : Amb n → ℝ} {Y : Amb n → RankThree n}
    (ha : ContDiff ℝ ∞ a) (hY : ContDiff ℝ ∞ Y) (hTan : TangentRankThree Y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (v : Amb n) :
    covDRankThree (fun z => a z • Y z) x v = a x • covDRankThree Y x v + ⟪gradS a x,v⟫_ℝ • Y x := by
  obtain ⟨h₁,h₂,h₃⟩ := hTan x hx
  have hp : rankThreePullback (proj x) (Y x) = Y x := by
    apply rankThree_ext
    intro u w z
    rw [rankThreePair_pullback,rankThreePair_proj_slots x h₁ h₂ h₃]
  have hDer := ((ha.differentiable (by simp) x).hasFDerivAt.smul
    (hY.differentiable (by simp) x).hasFDerivAt).fderiv
  have hGrad : fderiv ℝ a x (proj x v) = ⟪gradS a x,v⟫_ℝ := by
    rw [gradS,proj_inner_swap,inner_gradient_left]
  unfold covDRankThree
  change rankThreePullback (proj x) (fderiv ℝ (a • Y) x (proj x v)) = _
  rw [hDer]
  change rankThreePullback (proj x) (a x • fderiv ℝ Y x (proj x v) +
    fderiv ℝ a x (proj x v) • Y x) = _
  rw [map_add,map_smul,map_smul,hp,hGrad]

theorem rankThreeGradientSq_scalar_product_le {a : Amb n → ℝ} {Y : Amb n → RankThree n}
    (ha : ContDiff ℝ ∞ a) (hY : ContDiff ℝ ∞ Y) (hTan : TangentRankThree Y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    rankThreeGradientSq (fun z => a z • Y z) x ≤
      2*(a x)^2*rankThreeGradientSq Y x+2*‖gradS a x‖^2*‖Y x‖^2 := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hP (v : Amb n) : ‖covDRankThree (fun z => a z • Y z) x v‖^2 ≤
      2*(a x)^2*‖covDRankThree Y x v‖^2 +
        (2*‖Y x‖^2)*⟪gradS a x,v⟫_ℝ^2 := by
    rw [covDRankThree_scalar_product ha hY hTan hx v]
    let p := a x • covDRankThree Y x v
    let q := ⟪gradS a x,v⟫_ℝ • Y x
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le p q) 2
    have he₁ : ‖p‖^2 = (a x)^2*‖covDRankThree Y x v‖^2 := by
      simp only [p,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    have he₂ : ‖q‖^2 = ⟪gradS a x,v⟫_ℝ^2*‖Y x‖^2 := by
      simp only [q,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    change ‖p+q‖^2 ≤ _
    nlinarith only [h,he₁,he₂,sq_nonneg (‖p‖-‖q‖)]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin (n+2)) _ => hP (e i))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
  have he : (∑ i, ⟪gradS a x,e i⟫_ℝ^2) = ‖gradS a x‖^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using e.sum_sq_norm_inner_left (gradS a x)
  rw [he] at h
  unfold rankThreeGradientSq
  exact h.trans_eq (by ring)

/-- Actual rank-three rough (H^1) control for multiplication by the
positive perturbation factor (1+\kappa U), as used in (M:39). -/
theorem actual_rankThree_perturbation_factor_energy (hn : 0 < n)
    {ρ V K U : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (hV : Continuous V) (hK : Continuous K) (hU : ContDiff ℝ ∞ U)
    {Y : Amb n → RankThree n} (hY : ContDiff ℝ ∞ Y) (hTan : TangentRankThree Y)
    {s l q κ : ℝ} (hs : 0 < s) (hl : 0 < l) (hl₁ : l ≤ 1) (hq : 0 ≤ q)
    (hκ : 0 ≤ κ) (hκq : κ*q ≤ 1/2)
    (hVpos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x)
    (hKU : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ K x ∧ K x ≤ 2*V x ∧ 0 ≤ U x ∧ U x ≤ 2*q)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t (fun y => ρ y*V y) x) ≤ s*q)
    (hP : ∀ x, ‖x‖ = Real.sqrt n →
      -s*lapS U x = ρ x*K x - heatApply (kernel n) l (fun y => ρ y*K y) x) :
    let Z := fun x => (1+κ*U x) • Y x
    (∫ x,l⁻¹*‖Z x‖^2+rankThreeGradientSq Z x ∂round n) ≤
      (8+5*(16+8/(1-Real.exp (-1))))*(∫ x,l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n) := by
  let a := fun x => 1+κ*U x
  let Z := fun x => a x • Y x
  let D := fun x => l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x
  let E := fun x => ‖Y x‖^2*‖gradS U x‖^2
  let c := 16+8/(1-Real.exp (-1))
  have hExp : 0 < 1-Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have ha : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_const.mul hU)
  have hZ : ContDiff ℝ ∞ Z := ha.smul hY
  have hD : Continuous D := ((hY.continuous.norm.pow 2).const_mul l⁻¹).add (rankThreeGradientSq_continuous hY)
  have hE : Continuous E := (hY.continuous.norm.pow 2).mul ((contDiff_gradS hU).continuous.norm.pow 2)
  have hI (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ D x :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr hl.le) (sq_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hMain : (∫ x,l⁻¹*‖Z x‖^2+rankThreeGradientSq Z x ∂round n) ≤
      8*(∫ x,D x ∂round n)+2*κ^2*(∫ x,E x ∂round n) := by
    have hDI : Integrable D (round n) := (Smoothing.round_param n).integrable hD
    have hEI : Integrable E (round n) := (Smoothing.round_param n).integrable hE
    have hZC : Continuous (fun x => l⁻¹*‖Z x‖^2+rankThreeGradientSq Z x) :=
      ((hZ.continuous.norm.pow 2).const_mul l⁻¹).add (rankThreeGradientSq_continuous hZ)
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
    have h₁ := rankThreeGradientSq_scalar_product_le ha hY hTan hx
    have h₂ : ‖Z x‖^2 = a x^2*‖Y x‖^2 := by change ‖a x • Y x‖^2 = _; rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    change l⁻¹*‖Z x‖^2+rankThreeGradientSq Z x ≤ 8*D x+(2*κ^2)*E x
    rw [h₂]
    change rankThreeGradientSq Z x ≤ _ at h₁
    rw [hGrad,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h₁
    have h₃ := mul_le_mul_of_nonneg_right hA (show 0 ≤ l⁻¹*‖Y x‖^2 by positivity)
    have h₄ := mul_le_mul_of_nonneg_right hA
      (show 0 ≤ rankThreeGradientSq Y x from Finset.sum_nonneg fun _ _ => sq_nonneg _)
    unfold D E
    have h₅ := mul_nonneg (inv_nonneg.mpr hl.le) (sq_nonneg ‖Y x‖)
    linarith only [h₁,h₃,h₄,h₅]
  have hMul := actual_rankThree_perturbation_gradient_multiplier hn h hV hK hU hY hs hl hq hVpos hKU hFirst hP
  have hCmp : (∫ x,l⁻¹*‖Y x‖^2+rankThreeLieEnergy Y x ∂round n) ≤ 10*(∫ x,D x ∂round n) := by
    rw [← integral_const_mul]
    refine integral_mono_ae ((Smoothing.round_param n).integrable
      (((hY.continuous.norm.pow 2).const_mul l⁻¹).add (rankThreeLieEnergy_continuous hY)))
      (((Smoothing.round_param n).integrable hD).const_mul 10) ?_
    filter_upwards [round_support n] with x hx
    have hA := rankThreeLieEnergy_upper hn hY hTan hx
    have hInv : 1 ≤ l⁻¹ := (one_le_inv₀ hl).2 hl₁
    have hMass := mul_le_mul_of_nonneg_right hInv (sq_nonneg ‖Y x‖)
    have hR : 0 ≤ rankThreeGradientSq Y x := Finset.sum_nonneg fun _ _ => sq_nonneg _
    change l⁻¹*‖Y x‖^2+rankThreeLieEnergy Y x ≤ 10*D x
    unfold D
    linarith only [hA,hMass,hR]
  have hD₀ : 0 ≤ ∫ x,D x ∂round n := integral_nonneg_of_ae ((round_support n).mono hI)
  have hE₁ : (∫ x,E x ∂round n) ≤ c*q^2*(10*(∫ x,D x ∂round n)) :=
    hMul.trans (mul_le_mul_of_nonneg_left hCmp (mul_nonneg hc (sq_nonneg _)))
  have hAbs : (κ*q)^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ (mul_nonneg hκ hq) hκq 2
  have hP' := mul_le_mul_of_nonneg_left hAbs (show 0 ≤ 20*c*(∫ x,D x ∂round n) by positivity)
  have hScaled := mul_le_mul_of_nonneg_left hE₁ (show 0 ≤ 2*κ^2 by positivity)
  change _ ≤ (8+5*c)*(∫ x,D x ∂round n)
  linarith only [hMain,hScaled,hP']

end YauGap.Recovery
