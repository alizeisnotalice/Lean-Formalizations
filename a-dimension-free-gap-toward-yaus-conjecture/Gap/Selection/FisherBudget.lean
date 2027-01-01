module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public noncomputable section

open Filter MeasureTheory InnerProductSpace
open scoped InnerProductSpace

namespace YauGap.Selection

variable {S V : Type*} [MeasurableSpace S] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The pointwise algebra that keeps the full coefficient of the squared
gradient after subtracting the first variation error. -/
theorem fisher_sub_lower {p : ℝ} (hp : 0 < p) (d e : V) :
    ‖d‖^2/p - 2*‖d‖*‖e‖/p ≤ ‖d-e‖^2/p := by
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [norm_sub_sq_real]
  nlinarith only [real_inner_le_norm d e,sq_nonneg ‖e‖]

theorem fisher_sub_upper {p : ℝ} (hp : 0 < p) (d e : V) :
    ‖d‖^2/p ≤ 2*(‖d-e‖^2/p) + 2*(‖e‖^2/p) := by
  have h : ‖d‖ ≤ ‖d-e‖+‖e‖ := by simpa only [sub_add_cancel] using norm_add_le (d-e) e
  have hSq := (sq_le_sq₀ (norm_nonneg d) (by positivity)).mpr h
  rw [← mul_div_assoc,← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ hp.le
  nlinarith only [hSq, sq_nonneg (‖d-e‖-‖e‖)]

theorem fisher_error_young {p a : ℝ} (hp : 0 < p) (ha : 0 < a) (d e : V) :
    2*‖d‖*‖e‖/p ≤ a*(‖d‖^2/p) + (‖e‖^2/p)/a := by
  rw [← mul_div_assoc,div_div, mul_comm p a,← div_div,← add_div]
  apply div_le_div_of_nonneg_right _ hp.le
  have he : a*‖d‖^2 + ‖e‖^2/a = (a^2*‖d‖^2+‖e‖^2)/a := by
    field_simp [ha.ne']
  rw [he,le_div_iff₀ ha]
  nlinarith only [sq_nonneg (a*‖d‖-‖e‖)]

/-- Integrating the scalar density and first variation inequalities gives the
dimension-independent Fisher estimate and the integrated source in (3.4). -/
theorem fisher_firstVariation_budget (μ : Measure S)
    (p dpdt g : S → ℝ) (d e : S → V) {t K : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hK₀ : 0 ≤ K)
    (hp : ∀ᵐ x ∂μ, 0 < p x)
    (hpI : Integrable p μ) (hT : Integrable dpdt μ) (hg : Integrable g μ)
    (hQ : Integrable (fun x => ‖d x-e x‖^2/p x) μ)
    (hD : Integrable (fun x => ‖d x‖^2/p x) μ)
    (hE : Integrable (fun x => ‖e x‖^2/p x) μ)
    (hMix : Integrable (fun x => 2*‖d x‖*‖e x‖/p x) μ)
    (hMass : (∫ x, p x ∂μ) ≤ K) (hConst : (∫ x, dpdt x ∂μ) = 0)
    (hg₁ : (∫ x, |g x| ∂μ) ≤ K/Real.sqrt t) (hE₁ : (∫ x, ‖e x‖^2/p x ∂μ) ≤ K)
    (hPoint : ∀ᵐ x ∂μ, ‖d x-e x‖^2/p x - p x/(2*t) - g x ≤ dpdt x) :
    let G := fun x => |g x|+2*‖d x‖*‖e x‖/p x
    (∫ x, ‖d x‖^2/p x ∂μ) ≤ 5*K/t ∧
    (∫ x, G x ∂μ) ≤ 7*K/Real.sqrt t ∧
    ∀ᵐ x ∂μ, ‖d x‖^2/p x - p x/(2*t) - G x ≤ dpdt x := by
  let Q := fun x => ‖d x-e x‖^2/p x
  let D := fun x => ‖d x‖^2/p x
  let E := fun x => ‖e x‖^2/p x
  let M := fun x => 2*‖d x‖*‖e x‖/p x
  let m := Real.sqrt t
  have hm : 0 < m := Real.sqrt_pos.mpr ht
  have hm₁ : m ≤ 1 := by simpa only [m,Real.sqrt_one] using Real.sqrt_le_sqrt ht₁
  have hm₂ : m*m = t := by rw [← pow_two,Real.sq_sqrt ht.le]
  have hM₁ : K/m ≤ K/t := by
    have htM : t ≤ m := by rw [← hm₂]; exact mul_le_of_le_one_right hm.le hm₁
    exact div_le_div_of_nonneg_left hK₀ ht htM
  have hM₂ : K ≤ K/t := by
    apply (le_div_iff₀ ht).mpr
    exact mul_le_of_le_one_right hK₀ ht₁
  have hBudget : (∫ x, Q x ∂μ) ≤ (∫ x, p x ∂μ)/(2*t) + (∫ x, g x ∂μ) := by
    have hi := integral_mono_ae hQ ((hT.add (hpI.div_const (2*t))).add hg) (hPoint.mono fun x hx => by
      change Q x ≤ dpdt x + p x/(2*t) + g x
      linarith only [hx])
    change (∫ x, Q x ∂μ) ≤ ∫ x, dpdt x+p x/(2*t)+g x ∂μ at hi
    have hAdd : (∫ x, dpdt x + p x/(2*t) + g x ∂μ) =
        (∫ x, dpdt x+p x/(2*t) ∂μ) + ∫ x,g x ∂μ :=
      integral_add (hT.add (hpI.div_const (2*t))) hg
    have hAdd' : (∫ x, dpdt x+p x/(2*t) ∂μ) =
        (∫ x,dpdt x ∂μ) + ∫ x,p x/(2*t) ∂μ := integral_add hT (hpI.div_const (2*t))
    rw [hAdd,hAdd',integral_div,hConst,zero_add] at hi
    exact hi
  have hgB : (∫ x, g x ∂μ) ≤ K/m := (integral_mono hg hg.abs (fun x => le_abs_self (g x))).trans hg₁
  have hQB : (∫ x, Q x ∂μ) ≤ K/(2*t) + K/m :=
    hBudget.trans (add_le_add (div_le_div_of_nonneg_right hMass (by positivity)) hgB)
  have hF : (∫ x, D x ∂μ) ≤ 5*K/t := by
    have hUp := integral_mono_ae hD ((hQ.const_mul 2).add (hE.const_mul 2))
      (hp.mono fun x hx => fisher_sub_upper hx (d x) (e x))
    change (∫ x, D x ∂μ) ≤ ∫ x, 2*Q x+2*E x ∂μ at hUp
    rw [integral_add (hQ.const_mul 2) (hE.const_mul 2),integral_const_mul,integral_const_mul] at hUp
    have hKhalf : K/(2*t) = (K/t)/2 := by ring
    rw [hKhalf] at hQB
    change (∫ x,D x ∂μ) ≤ 2*(∫ x,Q x ∂μ)+2*(∫ x,E x ∂μ) at hUp
    change (∫ x,E x ∂μ) ≤ K at hE₁
    rw [mul_div_assoc]
    linarith only [hUp,hQB,hE₁,hM₁,hM₂]
  have hGB : (∫ x, |g x|+M x ∂μ) ≤ 7*K/m := by
    have hMixB := integral_mono_ae hMix ((hD.const_mul m).add (hE.div_const m))
      (hp.mono fun x hx => fisher_error_young hx hm (d x) (e x))
    change (∫ x, M x ∂μ) ≤ ∫ x, m*D x+E x/m ∂μ at hMixB
    rw [integral_add (hD.const_mul m) (hE.div_const m),integral_const_mul,integral_div] at hMixB
    rw [integral_add hg.abs hMix]
    have hMM : m*(5*K/t) = 5*K/m := by rw [← hm₂]; field_simp
    have hT := mul_le_mul_of_nonneg_left hF hm.le
    rw [hMM] at hT
    have hT' := div_le_div_of_nonneg_right hE₁ hm.le
    change (∫ x, M x ∂μ) ≤ m*(∫ x, D x ∂μ)+(∫ x, E x ∂μ)/m at hMixB
    change (∫ x, E x ∂μ)/m ≤ K/m at hT'
    change (∫ x, |g x| ∂μ) + (∫ x, M x ∂μ) ≤ 7*K/m
    rw [mul_div_assoc] at hT ⊢
    linarith only [hg₁,hMixB,hT,hT']
  refine ⟨hF,hGB,?_⟩
  filter_upwards [hp,hPoint] with x hx he
  have hD := fisher_sub_lower hx (d x) (e x)
  have hg' := le_abs_self (g x)
  change D x - p x/(2*t) - (|g x|+M x) ≤ dpdt x
  change D x - M x ≤ Q x at hD
  linarith only [hD,hg',he]

end YauGap.Selection
