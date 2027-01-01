module

public import Gap.Moving.RoundChain

@[expose] public noncomputable section

open Filter Set MeasureTheory Metric
open scoped ContDiff

namespace YauGap.Moving

open YauGap.Geometry

theorem gradS_mul_differentiable {n : ℕ} {f g : Amb n → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    gradS (f*g) = fun x => f x • gradS g x+g x • gradS f x := by
  funext x
  unfold gradS
  rw [ambient_gradient_mul hf hg,map_add,map_smul,map_smul,add_comm]

private theorem abs_le_add_abs_sub (x y : ℝ) : |x| ≤ |y|+|x-y| := by
  simpa only [Real.norm_eq_abs,add_comm] using norm_le_norm_sub_add x y

theorem uniform_jet_bounded {n : ℕ} {F : Amb n → ℝ} {D : Amb n → Amb n}
    (hA : ∀ δ > 0, ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧
      ∀ x, ‖x‖ = Real.sqrt n → |F x-f x| ≤ δ ∧ ‖D x-gradS f x‖ ≤ δ) :
    ∃ C > 1, ∀ x, ‖x‖ = Real.sqrt n → |F x| ≤ C ∧ ‖D x‖ ≤ C := by
  obtain ⟨f,hf,hfA⟩ := hA 1 zero_lt_one
  let S := sphere (0:Amb n) (Real.sqrt n)
  obtain ⟨B,hB⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨B₁,hB₁⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    (contDiff_gradS hf).continuous.continuousOn
  let C := max 0 (max B B₁)+2
  have hC : 1 < C := by unfold C; have := le_max_left 0 (max B B₁); linarith only [this]
  refine ⟨C,hC,fun x hx => ?_⟩
  have hx' : x ∈ S := by rwa [Metric.mem_sphere,dist_zero_right]
  have h₀ := abs_le_add_abs_sub (F x) (f x)
  have h₁ := norm_le_norm_sub_add (D x) (gradS f x)
  have hBx : |f x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x hx'
  have hC₀ : B ≤ max 0 (max B B₁) := (le_max_left _ _).trans (le_max_right _ _)
  have hC₁ : B₁ ≤ max 0 (max B B₁) := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨by unfold C; linarith only [h₀,hBx,hC₀,(hfA x hx).1],
    by unfold C; linarith only [h₁,hC₁,hB₁ x hx',(hfA x hx).2]⟩

/-- Products of uniform first-jet limits are again uniform first-jet
limits with the correct product derivative on the physical sphere. -/
theorem uniform_first_jet_approx_mul {n : ℕ} {F G : Amb n → ℝ} {D E : Amb n → Amb n}
    (hF : ∀ δ > 0, ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧
      ∀ x, ‖x‖ = Real.sqrt n → |F x-f x| ≤ δ ∧ ‖D x-gradS f x‖ ≤ δ)
    (hG : ∀ δ > 0, ∃ g : Amb n → ℝ, ContDiff ℝ ∞ g ∧
      ∀ x, ‖x‖ = Real.sqrt n → |G x-g x| ≤ δ ∧ ‖E x-gradS g x‖ ≤ δ)
    {e : ℝ} (he : 0 < e) :
    ∃ h : Amb n → ℝ, ContDiff ℝ ∞ h ∧ ∀ x, ‖x‖ = Real.sqrt n →
      |F x*G x-h x| ≤ e ∧ ‖F x • E x+G x • D x-gradS h x‖ ≤ e := by
  obtain ⟨B,hB,hFB⟩ := uniform_jet_bounded hF
  obtain ⟨A,hA,hGB⟩ := uniform_jet_bounded hG
  let C := max A B+1
  have hAB : 1 < max A B := hA.trans_le (le_max_left _ _)
  have hC : 0 < C := by unfold C; linarith only [hAB]
  let δ := min 1 (e/(4*C))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos he (by positivity))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδ₂ : δ ≤ e/(4*C) := min_le_right _ _
  obtain ⟨f,hf,hfA⟩ := hF δ hδ
  obtain ⟨g,hg,hgA⟩ := hG δ hδ
  refine ⟨f*g,hf.mul hg,fun x hx => ?_⟩
  have hF₀ := (hFB x hx).1
  have hD₀ := (hFB x hx).2
  have hG₀ := (hGB x hx).1
  have hE₀ := (hGB x hx).2
  have hC₀ : B ≤ C := (le_max_right _ _).trans (by unfold C; linarith)
  have hC₁ : A ≤ C := (le_max_left _ _).trans (by unfold C; linarith)
  have hf₀ : |f x| ≤ C := by
    have h := abs_le_add_abs_sub (f x) (F x)
    rw [abs_sub_comm (f x) (F x)] at h
    unfold C
    linarith only [h,(hfA x hx).1,hF₀,hδ₁,le_max_right A B]
  have hg₀ : |g x| ≤ C := by
    have h := abs_le_add_abs_sub (g x) (G x)
    rw [abs_sub_comm (g x) (G x)] at h
    unfold C
    linarith only [h,(hgA x hx).1,hG₀,hδ₁,le_max_left A B]
  have hValue : |F x*G x - (f*g) x| ≤ 2*C*δ := by
    change |F x*G x-f x*g x| ≤ _
    rw [show F x*G x-f x*g x = (F x-f x)*G x+f x*(G x-g x) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add
      (mul_le_mul (hfA x hx).1 (hG₀.trans hC₁) (abs_nonneg _) hδ.le)
      (mul_le_mul hf₀ (hgA x hx).1 (abs_nonneg _) hC.le)).trans_eq (by ring)
  have hGrad : ‖F x • E x+G x • D x-gradS (f*g) x‖ ≤ 4*C*δ := by
    rw [gradS_mul_differentiable (hf.differentiable (by simp)) (hg.differentiable (by simp))]
    change ‖F x • E x+G x • D x-(f x • gradS g x+g x • gradS f x)‖ ≤ _
    rw [show F x • E x+G x • D x-(f x • gradS g x+g x • gradS f x) =
      ((F x-f x) • E x+f x • (E x-gradS g x))+((G x-g x) • D x+g x • (D x-gradS f x))
      by simp only [sub_smul,smul_sub]; abel]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
    simp only [norm_smul,Real.norm_eq_abs]
    exact (add_le_add
      (add_le_add (mul_le_mul (hfA x hx).1 (hE₀.trans hC₁) (norm_nonneg _) hδ.le)
        (mul_le_mul hf₀ (hgA x hx).2 (norm_nonneg _) hC.le))
      (add_le_add (mul_le_mul (hgA x hx).1 (hD₀.trans hC₀) (norm_nonneg _) hδ.le)
        (mul_le_mul hg₀ (hfA x hx).2 (norm_nonneg _) hC.le))).trans_eq (by ring)
  have hδE : 4*C*δ ≤ e := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*C)).mp hδ₂
    rwa [mul_comm] at h
  exact ⟨hValue.trans ((by nlinarith only [mul_nonneg hC.le hδ.le] : 2*C*δ ≤ 4*C*δ).trans hδE),
    hGrad.trans hδE⟩

end YauGap.Moving
