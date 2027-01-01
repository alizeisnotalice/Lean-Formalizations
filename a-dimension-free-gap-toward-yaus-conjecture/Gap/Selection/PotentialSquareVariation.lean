module

public import Gap.Selection.PotentialVariation
public import Gap.Recovery.DisplacementHeatChain

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem potential_norm_division {m G : ℝ} (hm : 0 ≤ m) (hG : 0 ≤ G)
    {H : Amb n} (h : ‖H‖^2 ≤ m*G) : m*‖m⁻¹ • H‖^2 ≤ G := by
  rcases hm.eq_or_lt with hZ | hP
  · simpa [← hZ] using hG
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hm),mul_pow]
  have hh : m*(m⁻¹^2*‖H‖^2) = ‖H‖^2/m := by field_simp
  rw [hh]
  exact (div_le_iff₀ hP).mpr (h.trans_eq (mul_comm m G))

theorem gradS_add_potential {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : Amb n) : gradS (f+g) x = gradS f x + gradS g x := by
  unfold gradS
  rw [← map_add]
  congr 1
  apply ext_inner_right ℝ
  intro v
  rw [inner_add_left,inner_gradient_left, inner_gradient_left,inner_gradient_left,
    fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

theorem potential_grad_sq {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (x : Amb n) :
    gradS (fun y => f y^2) x = (2*f x) • gradS f x := by
  have hsq : ContDiff ℝ ∞ (fun r : ℝ => r^2) := contDiff_id.pow _
  have h := gradS_comp_real hsq hf x
  rw [deriv_pow_field] at h
  norm_num at h
  exact h

theorem potential_weak_charge (hn : 0 < n) (hPair : SmoothPair ρ A)
    {q : Amb n → ℝ} (hq : ContDiff ℝ ∞ q)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hYT : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) :
    -(∫ x, stressDivTest (fun y => (ρ y*q y) • A y) Y x ∂round n) =
      ∫ x, ⟪ρ x • A x (gradS q x),Y x⟫_ℝ ∂round n := by
  let T := fun y => (ρ y*q y) • A y
  have hT := (smoothPair_roundTensor hPair).smul (hPair.1.mul hq)
  have h := divTensor_green hn hT.smooth hY hYT hT.tangent hT.radial hT.symmetric
  have hE : (fun x => ⟪Geometry.tensorCoordinates (T x),
      Geometry.tensorCoordinates (covD Y x)⟫_ℝ) =ᵐ[round n] stressDivTest T Y := by
    filter_upwards [round_support n] with x hx
    change ⟪Geometry.tensorCoordinates ((ρ x*q x) • A x),_⟫_ℝ = _
    rw [map_smul,real_inner_smul_left,tensorPair_round_stressDiv (hPair.2.2.2 x hx).2.1]
    unfold stressDivTest T
    rw [ContinuousLinearMap.smul_comp,ContinuousLinearMap.toLinearMap_smul,map_smul]
    rfl
  have hD : (fun x => ⟪divTensor T x,Y x⟫_ℝ) =ᵐ[round n]
      fun x => ⟪ρ x • A x (gradS q x),Y x⟫_ℝ :=
    (round_support n).mono fun x hx => by
      change ⟪divTensor (fun y => (ρ y*q y) • A y) x,Y x⟫_ℝ = _
      rw [round_div_weighted_chargeStress hn hPair hq hx]
  rw [integral_congr_ae hE,integral_congr_ae hD] at h
  linarith only [h]

theorem potential_square_charge (hn : 0 < n) (hPair : SmoothPair ρ A)
    {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    let q (x : Amb n) := f x^2 + g x^2
    let m (x : Amb n) := ρ x*q x
    let T (x : Amb n) := m x • A x
    let H (x : Amb n) := ρ x • A x (gradS q x)
    let G (x : Amb n) := 8*ρ x*(‖A x (gradS f x)‖^2 + ‖A x (gradS g x)‖^2)
    HasFirstVariationStress (weighted m) (fun x => (m x)⁻¹ • T x) (fun x => (m x)⁻¹ • H x)
      ((∫ x, m x ∂round n)+∫ x, G x ∂round n) := by
  let q (x : Amb n) := f x^2 + g x^2
  let m (x : Amb n) := ρ x*q x
  let T (x : Amb n) := m x • A x
  let H (x : Amb n) := ρ x • A x (gradS q x)
  let F₁ (x : Amb n) := A x (gradS f x)
  let F₂ (x : Amb n) := A x (gradS g x)
  let G (x : Amb n) := 8*ρ x*(‖F₁ x‖^2+‖F₂ x‖^2)
  have hq : ContDiff ℝ ∞ q := (hf.pow 2).add (hg.pow 2)
  have hm : ContDiff ℝ ∞ m := hPair.1.mul hq
  have hT : ContDiff ℝ ∞ T := hm.smul hPair.2.1
  have hH : ContDiff ℝ ∞ H := hPair.1.smul (hPair.2.1.clm_apply (contDiff_gradS hq))
  have hG : Continuous G := (hPair.1.continuous.const_mul (8:ℝ)).mul
    ((hPair.2.1.continuous.clm_apply (contDiff_gradS hf).continuous).norm.pow 2 |>.add
      ((hPair.2.1.continuous.clm_apply (contDiff_gradS hg).continuous).norm.pow 2))
  have hm₀ (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ m x :=
    mul_nonneg (hPair.2.2.2 x hx).1.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hSource (x : Amb n) : H x = (2*ρ x) • (f x • F₁ x + g x • F₂ x) := by
    change ρ x • A x (gradS q x) = _
    rw [show q = (fun x => f x^2)+(fun x => g x^2) from rfl,
      gradS_add_potential (hf.pow 2) (hg.pow 2), potential_grad_sq hf, potential_grad_sq hg,
      map_add, map_smul, map_smul, smul_add, smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
    change (ρ x*(2*f x)) • F₁ x + (ρ x*(2*g x)) • F₂ x =
      ((2*ρ x)*f x) • F₁ x + ((2*ρ x)*g x) • F₂ x
    ring_nf
  refine cone_firstVariation hn hm.continuous hG hT.continuous hH.continuous hm₀
    (fun x hx => Smoothing.Cone.of_admissible (hPair.2.2.2 x hx).2.1 (hm₀ x hx)) ?_ ?_ ?_
    (fun Y hY hYT => potential_weak_charge hn hPair hq hY hYT)
  · intro x hx hmZ
    have hρ := (hPair.2.2.2 x hx).1.ne'
    have hEq : ρ x*(f x^2+g x^2) = 0 := hmZ
    have hfg := (mul_eq_zero.mp hEq).resolve_left hρ
    have hfz : f x = 0 := by nlinarith only [hfg,sq_nonneg (g x),sq_nonneg (f x)]
    have hgz : g x = 0 := by nlinarith only [hfg,sq_nonneg (g x),sq_nonneg (f x)]
    change m x • A x = 0 ∧ H x = 0
    rw [show m x = 0 from hmZ,hSource,hfz,hgz]
    constructor
    · exact zero_smul ℝ (A x)
    · simp
  · intro x hx
    have hA := (hPair.2.2.2 x hx).2.1
    change ⟪ρ x • A x (gradS q x),x⟫_ℝ = 0
    rw [real_inner_smul_left,hA.2.1,hA.1,inner_zero_right,mul_zero]
  · intro x hx
    have hR := (hPair.2.2.2 x hx).1.le
    change m x*‖(m x)⁻¹ • H x‖^2 ≤ G x
    apply potential_norm_division (hm₀ x hx) (by unfold G; positivity)
    rw [hSource,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    have hA₁ : ‖f x • F₁ x + g x • F₂ x‖^2 ≤
        2*(f x^2*‖F₁ x‖^2+g x^2*‖F₂ x‖^2) := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f x • F₁ x) (g x • F₂ x)) 2
      have h₁ := sq_nonneg (‖f x • F₁ x‖-‖g x • F₂ x‖)
      have h₂ : ‖f x • F₁ x‖^2 = f x^2*‖F₁ x‖^2 := by
        rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      have h₃ : ‖g x • F₂ x‖^2 = g x^2*‖F₂ x‖^2 := by
        rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      nlinarith only [h,h₁,h₂,h₃]
    have hA₂ : 2*(f x^2*‖F₁ x‖^2+g x^2*‖F₂ x‖^2) ≤
        2*q x*(‖F₁ x‖^2+‖F₂ x‖^2) := by
      unfold q
      nlinarith only [mul_nonneg (sq_nonneg (f x)) (sq_nonneg ‖F₂ x‖),
        mul_nonneg (sq_nonneg (g x)) (sq_nonneg ‖F₁ x‖)]
    apply (mul_le_mul_of_nonneg_left (hA₁.trans hA₂) (sq_nonneg (2*ρ x))).trans_eq
    unfold m G
    ring

end YauGap.Selection
