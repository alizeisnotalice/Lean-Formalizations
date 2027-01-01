module

public import Gap.Endpoint.SelectedMaskError
public import Gap.Endpoint.DyadicTailBudget

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection
open scoped ContDiff Topology

/-- Both obstacle error constraints can be imposed before the input is
chosen. The same parameters apply to every weak obstacle at this order. -/
theorem choose_coefficient_obstacle_parameters {U KX E₀ e : ℝ}
    (hU : 0 ≤ U) (hKX : 0 ≤ KX) (hE : 0 < E₀) (he : 0 < e) (j : ℕ) :
    ∃ ε > 0, ε ≤ 1 ∧ ∃ θ > 0, θ ≤ 1/(128*((j:ℝ)+1)) ∧
      2*θ+(ε/2)*KX ≤ E₀ ∧ 34*Real.sqrt ε*U ≤ e := by
  let r := min 1 (min (E₀/(1+KX)) (e/(34*(1+U))))
  let θ := min (E₀/4) (1/(128*((j:ℝ)+1)))
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : r ≤ 1 := min_le_left _ _
  have hr₂ : r ≤ E₀/(1+KX) := (min_le_right _ _).trans (min_le_left _ _)
  have hr₃ : r ≤ e/(34*(1+U)) := (min_le_right _ _).trans (min_le_right _ _)
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ₁ : θ ≤ E₀/4 := min_le_left _ _
  have hθ₂ : θ ≤ 1/(128*((j:ℝ)+1)) := min_le_right _ _
  have hε : r^2 ≤ r := by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hr₁)]
  refine ⟨r^2,sq_pos_of_pos hr,hε.trans hr₁,θ,hθ,hθ₂,?_,?_⟩
  · have hR := (le_div_iff₀ (by positivity : 0 < 1+KX)).mp hr₂
    have h' := mul_le_mul_of_nonneg_right hε hKX
    nlinarith only [hR,h',hθ₁,hr.le]
  · rw [Real.sqrt_sq hr.le]
    have hR := (le_div_iff₀ (by positivity : 0 < 34*(1+U))).mp hr₃
    nlinarith only [hR,hr.le]

/-- The normalized central selected response has uniformly bounded
three-term form budget on the literal weighted law and sphere. -/
theorem selected_mask_input_form_eventually (I : ℕ → Input) {B : ℝ}
    (r : CommonTestResponses I B) (p : ∀ i, RoundDensityBounds (I i).ρ) :
    ∀ᶠ i in atTop, (graphClipNorm (p i) (I i).pair (r.s i)
      (smoothGraphMap (I i).dim ⟨r.a i,(r.smooth i).2.1⟩))^2 ≤ 4 := by
  have hDef := (selected_response_defects_tendsto I r).2.1.eventually_lt_const
    (by norm_num : (0:ℝ) < 1/4)
  have hGrad := (selected_central_gradient_tendsto I r).eventually_lt_const
    (by norm_num : (1:ℝ) < 2)
  filter_upwards [hDef,hGrad] with k hD hG
  let n := (I k).dim
  let h := (I k).pair
  let hn : 0 < n := by have := (I k).dim_ge; omega
  let sa := (r.smooth k).2.1
  let s := r.s k
  let τ := weighted (I k).ρ
  have hVar : variance τ (r.a k) = 1 := by
    rw [h.2.2.1.variance_eq sa.continuous,(r.centered k).2.1,r.unit_mass k]
    norm_num
  have hEn : energy τ (I k).A (r.a k) ≤ 3/4 := by
    unfold defectFormValue at hD
    change energy τ (I k).A (r.a k)-(1/2)*variance τ (r.a k) < 1/4 at hD
    rw [hVar] at hD
    linarith only [hD]
  change (graphClipNorm (p k) h s
    (smoothRoundH2 (round n) (round_support n) (r.a k) sa))^2 ≤ 4
  rw [graphClipNorm_smooth hn (p k) h s sa]
  unfold smoothFormNorm
  have hG₀ : 0 ≤ roundGradSq n (r.a k) := integral_nonneg fun _ => sq_nonneg _
  rw [Real.sq_sqrt (add_nonneg (add_nonneg (massSq_nonneg _ _) (h.2.2.1.energy_nonneg _))
    (mul_nonneg (r.scale_pos k).le hG₀))]
  have hG' : s*roundGradSq n (r.a k) < 2 := hG
  change massSq τ (r.a k)+energy τ (I k).A (r.a k)+s*roundGradSq n (r.a k) ≤ 4
  rw [r.unit_mass k]
  linarith only [hEn,hG']

theorem dyadic_tail_linear_decay :
    Tendsto (fun j : ℕ => (j:ℝ)*(1/2:ℝ)^j) atTop (𝓝 0) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1:ℝ) < 2 by norm_num)
  apply h.congr
  intro j
  rw [pow_one,one_div,inv_pow,div_eq_mul_inv]

end YauGap.Endpoint
