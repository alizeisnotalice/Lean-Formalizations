module

public import Gap.Recovery.RankThreeLength

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

theorem rankThreeLieEnergy_continuous {Y : Amb n → RankThree n} (hY : ContDiff ℝ ∞ Y) :
    Continuous (rankThreeLieEnergy Y) := by
  unfold rankThreeLieEnergy
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (rankThreeLieDerivative_contDiff (planeKilling (e i) (e j)) hY).continuous.norm.pow 2)

/-- The one-time positive trace inequality for a section, given a
pointwise majorant of its regularized length's gradient square. -/
theorem actual_round_weighted_positive_trace_length_majorant (hn : 0 < n)
    {ρ V : Amb n → ℝ} (hρ : Continuous ρ) (hV : Continuous V)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Y : Amb n → F} (hY : ContDiff ℝ ∞ Y)
    (E : Amb n → ℝ) (hE : Continuous E)
    (hMajor : ∀ ε > 0, ∀ x, ‖x‖ = Real.sqrt n → ‖gradS (regularizedLength ε Y) x‖^2 ≤ E x)
    {l B : ℝ} (hl : 0 < l) (hB : 0 ≤ B)
    (hρPos : ∀ᵐ x ∂round n, 0 ≤ ρ x) (hVPos : ∀ᵐ x ∂round n, 0 ≤ V x)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t (fun y => ρ y*V y) x) ≤ B) :
    (∫ x, ‖Y x‖^2*V x ∂weighted ρ) ≤ B/(1-Real.exp (-1))*
      (∫ x, l⁻¹*‖Y x‖^2+E x ∂round n) := by
  let a := l⁻¹
  let q := B/(1-Real.exp (-1))
  have ha := inv_nonneg.mpr hl.le
  have hq : 0 ≤ q := div_nonneg hB (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))
  have hBase : Integrable (fun x => a*‖Y x‖^2+E x) (round n) :=
    (Smoothing.round_param n).integrable (((hY.continuous.norm.pow 2).const_mul a).add hE)
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := δ/(q*a+1)
  have hε := div_pos hδ (show 0 < q*a+1 by positivity)
  let y := regularizedLength ε Y
  have hy := regularizedLength_smooth hε hY
  have hVpos : ∀ᵐ x ∂weighted ρ, 0 ≤ V x :=
    (withDensity_absolutelyContinuous _ _).ae_le hVPos
  let _ : IsFiniteMeasure (weighted ρ) :=
    isFiniteMeasure_withDensity_ofReal ((Smoothing.round_param n).integrable hρ).2
  have hSupp : ∀ᵐ x ∂weighted ρ, ‖x‖ = Real.sqrt n :=
    (withDensity_absolutelyContinuous _ _).ae_le (round_support n)
  have hLo : (∫ x, ‖Y x‖^2*V x ∂weighted ρ) ≤ ∫ x, y x^2*V x ∂weighted ρ := by
    refine integral_mono_ae
      ((Moving.memLp_roundSupport hSupp ((hY.continuous.norm.pow 2).mul hV)).integrable (by norm_num))
      ((Moving.memLp_roundSupport hSupp ((hy.continuous.pow 2).mul hV)).integrable (by norm_num)) ?_
    exact hVpos.mono fun x hx => by
      change ‖Y x‖^2*V x ≤ y x^2*V x
      rw [show y x^2 = ‖Y x‖^2+ε from regularizedLength_sq hε.le Y x]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) hx
  have hUp : (∫ x,a*y x^2+‖gradS y x‖^2 ∂round n) ≤
      (∫ x,a*‖Y x‖^2+E x ∂round n)+a*ε := by
    have hConst : (∫ _ : Amb n,a*ε ∂round n) = a*ε := by simp
    rw [← hConst,← integral_add hBase (integrable_const _)]
    refine integral_mono_ae ((Smoothing.round_param n).integrable
      (((hy.continuous.pow 2).const_mul a).add ((contDiff_gradS hy).continuous.norm.pow 2)))
      (hBase.add (integrable_const _)) ?_
    exact (round_support n).mono fun x hx => by
      have hG := hMajor ε hε x hx
      change a*y x^2+‖gradS y x‖^2 ≤ a*‖Y x‖^2+E x+a*ε
      rw [show y x^2 = ‖Y x‖^2+ε from regularizedLength_sq hε.le Y x]
      linarith only [hG]
  have hR := hLo.trans ((actual_round_weighted_positive_trace hn hρ hV hy hl hB hρPos hVPos hFirst).trans
    (mul_le_mul_of_nonneg_left hUp hq))
  have hErr : q*a*ε ≤ δ := by
    unfold ε
    rw [← mul_div_assoc,div_le_iff₀ (show 0 < q*a+1 by positivity)]
    nlinarith only [hδ]
  change _ ≤ q*((∫ x,a*‖Y x‖^2+E x ∂round n)+a*ε) at hR
  change _ ≤ q*(∫ x,a*‖Y x‖^2+E x ∂round n)+δ
  linarith only [hR,hErr]

/-- The one-time positive trace estimate (M:37) for rank-three testing
fields and the actual rotation Dirichlet energy used by the curl dual. -/
theorem actual_round_weighted_positive_trace_rankThree (hn : 0 < n)
    {ρ V : Amb n → ℝ} (hρ : Continuous ρ) (hV : Continuous V)
    {Y : Amb n → RankThree n} (hY : ContDiff ℝ ∞ Y)
    {l B : ℝ} (hl : 0 < l) (hB : 0 ≤ B)
    (hρPos : ∀ᵐ x ∂round n, 0 ≤ ρ x) (hVPos : ∀ᵐ x ∂round n, 0 ≤ V x)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t (fun y => ρ y*V y) x) ≤ B) :
    (∫ x, ‖Y x‖^2*V x ∂weighted ρ) ≤ B/(1-Real.exp (-1))*
      (∫ x, l⁻¹*‖Y x‖^2+rankThreeLieEnergy Y x ∂round n) := by
  exact actual_round_weighted_positive_trace_length_majorant hn hρ hV hY (rankThreeLieEnergy Y)
    (rankThreeLieEnergy_continuous hY) (fun _ hε _ hx => round_rankThree_length_gradSq_le hn hY hε hx)
    hl hB hρPos hVPos hFirst

/-- The smoothed curl dual can use the same multiplier cost as the scalar
and vector tests in (M:39). -/
theorem actual_rankThree_perturbation_gradient_multiplier (hn : 0 < n)
    {ρ V K U : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (hV : Continuous V) (hK : Continuous K) (hU : ContDiff ℝ ∞ U)
    {Y : Amb n → RankThree n} (hY : ContDiff ℝ ∞ Y)
    {s l q : ℝ} (hs : 0 < s) (hl : 0 < l) (hq : 0 ≤ q)
    (hVpos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x)
    (hKU : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ K x ∧ K x ≤ 2*V x ∧ 0 ≤ U x ∧ U x ≤ 2*q)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t (fun y => ρ y*V y) x) ≤ s*q)
    (hP : ∀ x, ‖x‖ = Real.sqrt n →
      -s*lapS U x = ρ x*K x - heatApply (kernel n) l (fun y => ρ y*K y) x) :
    (∫ x, ‖Y x‖^2*‖gradS U x‖^2 ∂round n) ≤
      (16+8/(1-Real.exp (-1)))*q^2*(∫ x,l⁻¹*‖Y x‖^2+rankThreeLieEnergy Y x ∂round n) := by
  exact round_perturbation_length_gradient_multiplier hn h hV hK hU hY (rankThreeLieEnergy Y)
    (rankThreeLieEnergy_continuous hY) (fun _ hε _ hx => round_rankThree_length_gradSq_le hn hY hε hx)
    hs hl hq hVpos hKU hFirst hP

end YauGap.Recovery
