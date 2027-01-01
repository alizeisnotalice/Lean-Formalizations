module

public import Gap.Moving.SmoothPositiveLog

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Moving

/-- Uniform smooth log approximants retaining a numerical spatial bound.
The lower bound on the positive scale is only used to choose the
approximation accuracy at the fixed input. -/
theorem exists_smooth_log_approx {n : ℕ} (hn : 0 < n) {v : Amb n → ℝ}
    {t m : ℝ} (ht : 0 < t) (hm : 0 < m)
    (hv : ∀ x, ‖x‖ = Real.sqrt n → m ≤ v x)
    (hG : ∀ x, ‖x‖ = Real.sqrt n → t*‖gradS v x‖^2 ≤ 4608*(v x)^2)
    (hL : ∀ x, ‖x‖ = Real.sqrt n → t*|lapS v x| ≤ 4752*v x)
    (happrox : ∀ δ > 0, ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧
      ∀ x, ‖x‖ = Real.sqrt n →
        |v x-f x| ≤ δ ∧ ‖gradS v x-gradS f x‖ ≤ δ ∧ |lapS v x-lapS f x| ≤ δ)
    {e : ℝ} (he : 0 < e) :
    ∃ g : Amb n → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, ‖x‖ = Real.sqrt n →
      |Real.log (v x)-g x| ≤ e ∧ ‖gradS g x‖^2 ≤ 30000/t ∧ |lapS g x| ≤ 30000/t := by
  let δ := min (m/4) (min (m/Real.sqrt t) (min (m/t) (e*m/2)))
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hδm : δ ≤ m/4 := min_le_left _ _
  have hδg : δ ≤ m/Real.sqrt t := (min_le_right _ _).trans (min_le_left _ _)
  have hδl : δ ≤ m/t := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδe : δ ≤ e*m/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨f,hf,hF⟩ := happrox δ hδ
  let a := m/4
  have ha : 0 < a := by dsimp [a]; positivity
  let φ := smoothPositiveLog a
  let g := φ ∘ f
  have hφ : ContDiff ℝ ∞ φ := smoothPositiveLog_smooth ha
  refine ⟨g,hφ.comp hf,?_⟩
  intro x hx
  obtain ⟨hF₀,hF₁,hF₂⟩ := hF x hx
  have hv₀ := hv x hx
  have hvp := hm.trans_le hv₀
  have hFp : 0 < f x := by
    have hp := (le_abs_self (v x-f x)).trans hF₀
    linarith only [hp,hv₀,hδm,hm]
  have hFmin : m/2 ≤ f x := by
    have hp := (le_abs_self (v x-f x)).trans hF₀
    linarith only [hp,hv₀,hδm,hm]
  have hFa : 2*a < f x := by
    dsimp only [a]
    have hp := (le_abs_self (v x-f x)).trans hF₀
    linarith only [hp,hv₀,hδm,hm]
  have hvf : v x ≤ 2*f x := by
    have hp := (le_abs_self (v x-f x)).trans hF₀
    linarith only [hp,hFmin,hδm,hm]
  have hgm : ‖gradS v x‖ ≤ 68*v x/Real.sqrt t := by
    have h := hG x hx
    rw [le_div_iff₀ hs]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt ht.le,mul_pow]
    nlinarith only [h,sq_nonneg (v x)]
  have hfm : ‖gradS f x‖ ≤ 138*f x/Real.sqrt t := by
    have hTri := norm_add_le (gradS v x) (gradS f x-gradS v x)
    rw [show gradS v x+(gradS f x-gradS v x) = gradS f x by abel, norm_sub_rev] at hTri
    have hA := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvf (by norm_num : (0 : ℝ) ≤ 68)) hs.le
    have hB := div_le_div_of_nonneg_right (show m ≤ 2*f x by linarith only [hFmin]) hs.le
    have heq : (68*(2*f x))/Real.sqrt t+2*f x/Real.sqrt t = 138*f x/Real.sqrt t := by ring
    rw [← heq]
    exact hTri.trans (add_le_add (hgm.trans hA) (hF₁.trans (hδg.trans hB)))
  have hfl : |lapS f x| ≤ 9506*f x/t := by
    have hTri := abs_add_le (lapS v x) (lapS f x-lapS v x)
    rw [show lapS v x+(lapS f x-lapS v x) = lapS f x by ring,abs_sub_comm] at hTri
    have hL' : |lapS v x| ≤ 4752*v x/t := (le_div_iff₀ ht).mpr
      (by linarith only [hL x hx])
    have hA := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvf (by norm_num : (0 : ℝ) ≤ 4752)) ht.le
    have hB := div_le_div_of_nonneg_right (show m ≤ 2*f x by linarith only [hFmin]) ht.le
    have heq : (4752*(2*f x))/t+2*f x/t = 9506*f x/t := by ring
    rw [← heq]
    exact hTri.trans (add_le_add (hL'.trans hA) (hF₂.trans (hδl.trans hB)))
  have hd := smoothPositiveLog_derivs ha hFa
  have hg₀ : g x = Real.log (f x) := smoothPositiveLog_eq ha hFa.le
  have hg₁ : ‖gradS g x‖^2 = ‖gradS f x‖^2/(f x)^2 := by
    change ‖gradS (φ ∘ f) x‖^2 = _
    rw [round_gradient_chain (hf.differentiable (by simp)) (hφ.differentiable (by simp))]
    change ‖deriv φ (f x) • gradS f x‖^2 = _
    rw [show deriv φ (f x) = _ from hd.1,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hFp),mul_pow,inv_pow]
    ring
  have hg₂ : lapS g x = (f x)⁻¹*lapS f x - ‖gradS g x‖^2 := by
    change lapS (φ ∘ f) x = _
    rw [round_lap_chain hn hf hφ hx,show deriv φ (f x) = _ from hd.1,
      show deriv (deriv φ) (f x) = _ from hd.2,hg₁]
    ring
  have hgB : ‖gradS g x‖^2 ≤ 19044/t := by
    rw [hg₁,div_le_iff₀ (pow_pos hFp 2)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hfm 2
    rw [div_pow,mul_pow,Real.sq_sqrt ht.le] at hsq
    exact hsq.trans_eq (by ring)
  refine ⟨?_,hgB.trans (div_le_div_of_nonneg_right (by norm_num) ht.le),?_⟩
  · rw [hg₀]
    have hh := positive_log_difference (by positivity : 0 < m/2)
      (show m/2 ≤ v x by linarith only [hv₀,hm]) hFmin
    exact hh.trans ((div_le_div_of_nonneg_right hF₀ (by positivity)).trans
      ((div_le_iff₀ (by positivity : 0 < m/2)).mpr (by nlinarith only [hδe])))
  · rw [hg₂]
    have hh := abs_sub ((f x)⁻¹*lapS f x) (‖gradS g x‖^2)
    rw [abs_mul (f x)⁻¹,abs_of_pos (inv_pos.mpr hFp),abs_of_nonneg (sq_nonneg (‖gradS g x‖))] at hh
    have hB := mul_le_mul_of_nonneg_left hfl (inv_nonneg.mpr hFp.le)
    have hE : (f x)⁻¹*(9506*f x/t) = 9506/t := by field_simp [hFp.ne',ht.ne']
    rw [hE] at hB
    exact hh.trans ((add_le_add hB hgB).trans (by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) ht.le))

end YauGap.Moving
