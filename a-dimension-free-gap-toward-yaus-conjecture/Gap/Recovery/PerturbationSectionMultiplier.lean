module

public import Gap.Recovery.PerturbationMultiplier
public import Gap.Recovery.PositiveTraceLength

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The multiplier estimate of (M:39) for a metric section. The constant
is independent of the dimension and the rank of the target Hilbert space. -/
theorem round_perturbation_length_gradient_multiplier (hn : 0 < n)
    {ρ V K U : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (hV : Continuous V) (hK : Continuous K) (hU : ContDiff ℝ ∞ U)
    {Y : Amb n → F} (hY : ContDiff ℝ ∞ Y)
    (E : Amb n → ℝ) (hE : Continuous E)
    (hMajor : ∀ ε > 0, ∀ x, ‖x‖ = Real.sqrt n → ‖gradS (regularizedLength ε Y) x‖^2 ≤ E x)
    {s l q : ℝ} (hs : 0 < s) (hl : 0 < l) (hq : 0 ≤ q)
    (hVpos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x)
    (hKU : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ K x ∧ K x ≤ 2*V x ∧ 0 ≤ U x ∧ U x ≤ 2*q)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t (fun y => ρ y*V y) x) ≤ s*q)
    (hP : ∀ x, ‖x‖ = Real.sqrt n →
      -s*lapS U x = ρ x*K x - heatApply (kernel n) l (fun y => ρ y*K y) x) :
    (∫ x, ‖Y x‖^2*‖gradS U x‖^2 ∂round n) ≤
      (16+8/(1-Real.exp (-1)))*q^2*(∫ x,l⁻¹*‖Y x‖^2+E x ∂round n) := by
  let c := (16+8/(1-Real.exp (-1)))*q^2
  let a := l⁻¹
  have hExp : 0 < 1-Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have ha : 0 ≤ a := inv_nonneg.mpr hl.le
  have hBase : Integrable (fun x => a * ‖Y x‖^2 + E x) (round n) := (Smoothing.round_param n).integrable
    (((hY.continuous.norm.pow 2).const_mul a).add hE)
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := δ/(c*a+1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  let Z := regularizedLength ε Y
  have hZ := regularizedLength_smooth hε hY
  have hUY := (contDiff_gradS hU).continuous.norm.pow 2
  have hLo : (∫ x, ‖Y x‖^2*‖gradS U x‖^2 ∂round n) ≤ ∫ x,Z x^2*‖gradS U x‖^2 ∂round n := by
    refine integral_mono ((Smoothing.round_param n).integrable ((hY.continuous.norm.pow 2).mul hUY))
      ((Smoothing.round_param n).integrable ((hZ.continuous.pow 2).mul hUY)) fun x => ?_
    change ‖Y x‖^2*‖gradS U x‖^2 ≤ Z x^2*‖gradS U x‖^2
    rw [show Z x^2 = ‖Y x‖^2+ε from regularizedLength_sq hε.le Y x]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) (sq_nonneg _)
  have hUp : (∫ x,a*Z x^2+‖gradS Z x‖^2 ∂round n) ≤
      (∫ x,a*‖Y x‖^2+E x ∂round n)+a*ε := by
    have hConst : (∫ _ : Amb n,a*ε ∂round n) = a*ε := by simp
    rw [← hConst,← integral_add hBase (integrable_const _)]
    refine integral_mono_ae ((Smoothing.round_param n).integrable
      (((hZ.continuous.pow 2).const_mul a).add ((contDiff_gradS hZ).continuous.norm.pow 2)))
      (hBase.add (integrable_const _)) ?_
    exact (round_support n).mono fun x hx => by
      have hGrad' := hMajor ε hε x hx
      change a*Z x^2+‖gradS Z x‖^2 ≤ a*‖Y x‖^2+E x+a*ε
      rw [show Z x^2 = ‖Y x‖^2+ε from regularizedLength_sq hε.le Y x]
      linarith only [hGrad']
  have hS := round_perturbation_gradient_multiplier hn h hV hK hU hZ hs hl hq hVpos hKU hFirst hP
  have hR := hLo.trans (hS.trans (mul_le_mul_of_nonneg_left hUp hc))
  have hErr : c*a*ε ≤ δ := by
    unfold ε
    rw [← mul_div_assoc,div_le_iff₀ (show 0 < c*a+1 by positivity)]
    nlinarith only [hδ]
  change _ ≤ c*(∫ x,a*‖Y x‖^2+E x ∂round n)+δ
  change _ ≤ c*((∫ x,a*‖Y x‖^2+E x ∂round n)+a*ε) at hR
  linarith only [hR,hErr]

/-- The multiplier estimate of (M:39) for a metric section. The constant
is independent of the dimension and the rank of the target Hilbert space. -/
theorem round_perturbation_section_gradient_multiplier (hn : 0 < n)
    {ρ V K U : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (hV : Continuous V) (hK : Continuous K) (hU : ContDiff ℝ ∞ U)
    {Y : Amb n → F} (hY : ContDiff ℝ ∞ Y)
    (C : Amb n → Amb n →L[ℝ] F) (hC : Continuous C)
    (hMetric : ∀ x, ‖x‖ = Real.sqrt n → ∀ v : Amb n,
      ⟪Y x,fderiv ℝ Y x (proj x v)⟫_ℝ = ⟪Y x,C x v⟫_ℝ)
    {s l q : ℝ} (hs : 0 < s) (hl : 0 < l) (hq : 0 ≤ q)
    (hVpos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x)
    (hKU : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ K x ∧ K x ≤ 2*V x ∧ 0 ≤ U x ∧ U x ≤ 2*q)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t (fun y => ρ y*V y) x) ≤ s*q)
    (hP : ∀ x, ‖x‖ = Real.sqrt n →
      -s*lapS U x = ρ x*K x - heatApply (kernel n) l (fun y => ρ y*K y) x) :
    (∫ x, ‖Y x‖^2*‖gradS U x‖^2 ∂round n) ≤
      (16+8/(1-Real.exp (-1)))*q^2*(∫ x,l⁻¹*‖Y x‖^2+‖C x‖^2 ∂round n) := by
  refine round_perturbation_length_gradient_multiplier hn h hV hK hU hY
    (fun x => ‖C x‖^2) (hC.norm.pow 2) ?_ hs hl hq hVpos hKU hFirst hP
  intro ε hε x hx
  exact pow_le_pow_left₀ (norm_nonneg _) (regularizedLength_gradS_bound hε hY (C x) (hMetric x hx)) 2

end YauGap.Recovery
