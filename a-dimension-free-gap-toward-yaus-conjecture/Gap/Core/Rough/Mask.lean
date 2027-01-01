module
public import Mathlib.MeasureTheory.Function.Floor
public import Gap.Core.Rough.Floor

/-! # A single Borel family of smooth spatial cutoffs for an entire approximation sequence -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Rough
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Components
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open YauGap.Moving YauGap.Endpoint YauGap.Recovery
variable {B T r t : ℝ} {V : MovingHeatLevel n}

structure Mask (V : MovingHeatLevel n) (T B : ℝ) (χ : ℝ → Amb n → ℝ) : Prop where
  meas : Measurable (Function.uncurry χ)
  smooth : ∀ a, ContDiff ℝ ∞ (χ a)
  range : ∀ a x, χ a x ∈ Icc 0 1
  one : ∀ a, Real.exp a ≤ T → ∀ x, ‖x‖ = Real.sqrt n →
    |V.level (Real.exp a) x| ≤ B → χ a x = 1
  zero : ∀ a, Real.exp a ≤ T → ∀ x, ‖x‖ = Real.sqrt n →
    B+195 < |V.level (Real.exp a) x| → χ a x = 0

theorem mask_exists (V : MovingHeatLevel n) (hT : 2*T ≤ V.limit) (hB : 0 ≤ B) :
    ∃ χ, Mask V T B χ := by
  have h (j : ℤ) : ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (Real.exp j ≤ T → ∀ x, ‖x‖ = Real.sqrt n →
        (|V.level (Real.exp j) x| ≤ B+96 → f x = 1) ∧
        (B+99 < |V.level (Real.exp j) x| → f x = 0)) := by
    by_cases hj : Real.exp j ≤ T
    · obtain ⟨f,hf,hf₁,ho,hz⟩ := V.smooth_mask (Real.exp_pos j)
        ((mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 2)).trans hT)
        (show 0 ≤ B+96 by positivity) 0
      refine ⟨f,hf,hf₁,fun _ x hx => ⟨?_,?_⟩⟩
      · simpa only [sub_zero] using ho x hx
      · intro hh
        apply Filter.EventuallyEq.eq_of_nhds (hz x hx ?_)
        rw [sub_zero]
        linarith only [hh]
    · exact ⟨fun _ => 0,contDiff_const,fun _ => ⟨le_rfl,zero_le_one⟩,fun hh => (hj hh).elim⟩
  choose f hf hp hq using h
  let χ (a : ℝ) := f ⌊a⌋
  have hm : Measurable (Function.uncurry f) :=
    measurable_from_prod_countable_right fun j => (hf j).continuous.measurable
  refine ⟨χ,hm.comp ((Measurable.floor (measurable_fst (α := ℝ))).prodMk measurable_snd),fun _ => hf _,
    fun _ _ => hp _ _,?_,?_⟩
  · intro a ha x hx hb
    apply (hq ⌊a⌋ ((step_le a).trans ha) x hx).1
    have hd := drift V hT ha hx
    have h₁ := abs_sub_le (V.level (step a) x) (V.level (Real.exp a) x) 0
    rw [sub_zero,sub_zero,abs_sub_comm] at h₁
    exact h₁.trans (by linarith only [hd,hb])
  · intro a ha x hx hb
    apply (hq ⌊a⌋ ((step_le a).trans ha) x hx).2
    have hd := drift V hT ha hx
    have h₁ := abs_sub_le (V.level (Real.exp a) x) (V.level (step a) x) 0
    rw [sub_zero,sub_zero] at h₁
    change B+99 < |V.level (step a) x|
    linarith only [hd,h₁,hb]

end YauGap.Rough
