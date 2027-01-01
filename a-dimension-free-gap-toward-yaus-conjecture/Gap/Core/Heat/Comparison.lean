module
public import Gap.Core.Heat.Evolution
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Elementary comparison for the finite evolution -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace YauGap.Heat
variable {n : ℕ} {a t : ℝ} {F : ℕ → ℝ}

theorem decrease_left {f : ℝ → ℝ} {d : ℝ} (ha : a < t)
    (hd : HasDerivAt f d t) (hp : 0 < d) : ∃ x ∈ Ioo a t, f x < f t := by
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1.eventually (lt_mem_nhds hp)
  have ha' : ∀ᶠ x in 𝓝[<] t, a < x := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)
  obtain ⟨x,hx,h1,h2⟩ := (h.and (ha'.and eventually_mem_nhdsWithin)).exists
  have hx' : x < t := h2
  rw [slope_def_field, div_pos_iff] at hx
  exact ⟨x, ⟨h1,hx'⟩, sub_neg.mp ((hx.resolve_left fun p =>
    (sub_neg.mpr hx').not_gt p.2).1)⟩

theorem lower_barrier {f : ℝ → ℝ} (hat : a ≤ t) (hf : ContinuousOn f (Icc a t))
    (ha : 0 ≤ f a) (hd : ∀ x ∈ Ioc a t, f x < 0 → ∃ d, HasDerivAt f d x ∧ 0 < d) :
    0 ≤ f t := by
  by_contra! ht
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hat) hf
  have hn : f x < 0 := lt_of_le_of_lt (hm (right_mem_Icc.mpr hat)) ht
  have hax : a < x := hx.1.lt_of_ne (fun he => hn.not_ge (he ▸ ha))
  obtain ⟨d,hd,hp⟩ := hd x ⟨hax,hx.2⟩ hn
  obtain ⟨y,hy,hyx⟩ := decrease_left hax hd hp
  exact hyx.not_ge (hm ⟨hy.1.le, hy.2.le.trans hx.2⟩)

theorem evolve_nonneg (hn : 0 < n) (hf : ∀ j, 0 ≤ F j) (N : ℕ) (ht : 0 ≤ t) :
    0 ≤ evolve n N F t := by
  induction N generalizing t with
  | zero => simpa using hf 0
  | succ j ih =>
    apply lower_barrier ht (evolve_continuous hn _ _).continuousOn
      (by rw [evolve_initial hn]; exact hf _)
    intro x hx hneg
    exact ⟨_,evolve_forward hn j F x,
      mul_pos (rate_pos hn (Nat.succ_pos _)) (sub_pos.mpr (hneg.trans_le (ih hx.1.le)))⟩

theorem evolve_positive (hn : 0 < n) (hf : ∀ j, 0 ≤ F j) (hf0 : 0 < F 0)
    (N : ℕ) (ht : 0 < t) : 0 < evolve n N F t := by
  induction N with
  | zero => simpa using hf0
  | succ j ih =>
    by_contra! he
    have hp := mul_pos (rate_pos hn (Nat.succ_pos j)) (sub_pos.mpr (he.trans_lt ih))
    obtain ⟨y,hy,hyx⟩ := decrease_left ht (evolve_forward hn j F t) hp
    exact (hyx.trans_le he).not_ge (evolve_nonneg hn hf _ hy.1.le)

end YauGap.Heat
