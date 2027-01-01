module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace YauGap.Selection

/-- One weighted energy controls both the value and the first-order norm. -/
theorem heat_value_gradient_bound {E₀ E₁ F₀ F₁ : ℝ → ℝ} {a L : ℝ} (hL : 0 ≤ L)
    (hC₀ : ContinuousOn E₀ (Icc 0 L)) (hC₁ : ContinuousOn E₁ (Icc 0 L))
    (hD₀ : ∀ t ∈ Ioo 0 L, HasDerivAt E₀ (F₀ t) t)
    (hD₁ : ∀ t ∈ Ioo 0 L, HasDerivAt E₁ (F₁ t) t)
    (hF₀ : ∀ t ∈ Ioo 0 L, F₀ t ≤ a*E₀ t-E₁ t)
    (hF₁ : ∀ t ∈ Ioo 0 L, F₁ t ≤ a*E₁ t) :
    E₀ L+L*E₁ L ≤ Real.exp (a*L)*E₀ 0 := by
  let E (t : ℝ) := E₀ t+t*E₁ t
  let G (t : ℝ) := Real.exp (-a*t)*E t
  have hE : ContinuousOn E (Icc 0 L) := hC₀.add (continuous_id.continuousOn.mul hC₁)
  have hG : ContinuousOn G (Icc 0 L) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hE
  have hDeriv (t : ℝ) (ht : t ∈ Ioo 0 L) :
      HasDerivAt G (-a*Real.exp (-a*t)*E t + Real.exp (-a*t)*(F₀ t+(E₁ t+t*F₁ t))) t := by
    have h1 : HasDerivAt E (F₀ t+(E₁ t+t*F₁ t)) t := by
      simpa only [E,id_eq,one_mul] using (hD₀ t ht).fun_add ((hasDerivAt_id t).fun_mul (hD₁ t ht))
    have h2 : HasDerivAt (fun u => Real.exp (-a*u)) (-a*Real.exp (-a*t)) t := by
      simpa only [Function.comp_def,id_eq,mul_one,mul_comm] using
        (Real.hasDerivAt_exp (-a*t)).comp t ((hasDerivAt_id t).const_mul (-a))
    exact h2.fun_mul h1
  have hM : AntitoneOn G (Icc 0 L) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 L) hG
    · intro t ht
      have ht' : t ∈ Ioo 0 L := by simpa only [interior_Icc] using ht
      exact (hDeriv t ht').differentiableAt.differentiableWithinAt
    intro t ht
    rw [interior_Icc] at ht
    have h3 := (hDeriv t ht).deriv
    rw [h3,show -a*Real.exp (-a*t)*E t + Real.exp (-a*t)*(F₀ t+(E₁ t+t*F₁ t)) =
      Real.exp (-a*t)*(F₀ t+E₁ t+t*F₁ t-a*E t) by ring]
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
    have h := mul_le_mul_of_nonneg_left (hF₁ t ht) ht.1.le
    dsimp only [E]
    linarith only [hF₀ t ht,h]
  have hb := hM (show (0:ℝ) ∈ Icc 0 L from ⟨le_rfl,hL⟩)
    (show L ∈ Icc 0 L from ⟨hL,le_rfl⟩) hL
  change Real.exp (-a*L)*(E₀ L+L*E₁ L) ≤ Real.exp (-a*0)*(E₀ 0+0*E₁ 0) at hb
  simp only [mul_zero,zero_mul,add_zero,Real.exp_zero,one_mul] at hb
  have he := mul_le_mul_of_nonneg_left hb (Real.exp_nonneg (a*L))
  rwa [← mul_assoc,← Real.exp_add,show a*L+-a*L = 0 by ring,Real.exp_zero,one_mul] at he

theorem heat_value_gradient_F0_bound {E₀ E₁ B Λ : ℝ}
    (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁)
    (hB : |B| ≤ Λ*Real.sqrt E₀*Real.sqrt E₁) :
    -2*E₁-4*B ≤ 4*Λ^2*E₀-E₁ := by
  have h := sq_nonneg (2*Λ*Real.sqrt E₀-Real.sqrt E₁)
  rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt hE₀,Real.sq_sqrt hE₁] at h
  linarith only [h,hB,neg_le_abs B]

theorem heat_value_gradient_F1_bound {E₁ F B Λ : ℝ}
    (hE₁ : 0 ≤ E₁) (hF : 0 ≤ F)
    (hB : |B| ≤ Λ*Real.sqrt E₁*Real.sqrt F) :
    -2*F-4*B ≤ 4*Λ^2*E₁ := by
  have h := heat_value_gradient_F0_bound hE₁ hF hB
  linarith only [h,hF]

end YauGap.Selection
