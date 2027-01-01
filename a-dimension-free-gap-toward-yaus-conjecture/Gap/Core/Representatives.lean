module

public import Gap.Core.Completion

/-! # Independence of the representative in the energy completion -/

@[expose] public noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace YauGap

variable {n : ℕ} {τ : Measure (Amb n)} {A : Amb n → End n} {v w : ℕ → Amb n → ℝ}

/-- Vanishing distance between two representatives in the joint seminorm. -/
def SameTest (τ : Measure (Amb n)) (A : Amb n → End n) (v w : ℕ → Amb n → ℝ) : Prop :=
  Tendsto (fun i => massSq τ (v i - w i) + energy τ A (v i - w i)) atTop (𝓝 0)

private theorem quadratic_limit_unique {a b d : ℕ → ℝ} {l r : ℝ}
    (ha : Tendsto a atTop (𝓝 l)) (hb : Tendsto b atTop (𝓝 r))
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (hd : Tendsto d atTop (𝓝 0))
    (hle : ∀ i, (Real.sqrt (a i) - Real.sqrt (b i))^2 ≤ d i) : l = r := by
  have he : (Real.sqrt l - Real.sqrt r)^2 ≤ 0 :=
    le_of_tendsto_of_tendsto' ((ha.sqrt.sub hb.sqrt).pow 2) hd hle
  have hs : Real.sqrt l = Real.sqrt r := sub_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _)))
  exact (Real.sq_sqrt (ge_of_tendsto' ha ha0)).symm.trans
    ((congrArg (fun x : ℝ => x ^ 2) hs).trans (Real.sq_sqrt (ge_of_tendsto' hb hb0)))

theorem SameTest.limits (he : SameTest τ A v w) (h : IsStress τ A)
    (hv : TestCauchy τ A v) (hw : TestCauchy τ A w)
    {V V' Q Q' : ℝ}
    (hV : Tendsto (fun i => variance τ (v i)) atTop (𝓝 V))
    (hV' : Tendsto (fun i => variance τ (w i)) atTop (𝓝 V'))
    (hQ : Tendsto (fun i => energy τ A (v i)) atTop (𝓝 Q))
    (hQ' : Tendsto (fun i => energy τ A (w i)) atTop (𝓝 Q')) :
    V = V' ∧ Q = Q' := by
  constructor
  · refine quadratic_limit_unique hV hV' (fun _ => variance_nonneg _ _)
      (fun _ => variance_nonneg _ _) he fun i => ?_
    have hf : Continuous (v i - w i) := (hv.1 i).continuous.sub (hw.1 i).continuous
    exact (h.variance_sqrt_sub_sq (hv.1 i).continuous (hw.1 i).continuous).trans
      ((h.variance_le hf).trans (le_add_of_nonneg_right (h.energy_nonneg _)))
  · refine quadratic_limit_unique hQ hQ' (fun _ => h.energy_nonneg _)
      (fun _ => h.energy_nonneg _) he fun i => ?_
    exact (h.energy_sqrt_sub_sq (hv.1 i) (hw.1 i)).trans
      (le_add_of_nonneg_left (massSq_nonneg _ _))

end YauGap
