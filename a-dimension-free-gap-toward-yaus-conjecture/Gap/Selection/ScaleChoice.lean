module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

/-!
# Selection by a common positive scale measure

The measure in §4 of the paper is the positive-scale measure `ds/s`.
The central squared mass serves as the density for the averaging argument.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace YauGap.Selection

/-- Select a common scale at which the cost is smaller than the central mass.
Pointwise nonnegativity of the cost makes the selected central mass positive. -/
theorem exists_cost_lt_mass {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {mass cost : S → ℝ} (hmass : Integrable mass μ) (hcost : Integrable cost μ)
    (hcost_nonneg : ∀ s, 0 ≤ cost s) (haverage : (∫ s, cost s ∂μ) < ∫ s, mass s ∂μ) :
    ∃ s, 0 < mass s ∧ cost s < mass s := by
  by_contra! h
  have hpoint (s : S) : mass s ≤ cost s := by
    by_cases hs : 0 < mass s
    · exact h s hs
    · exact (le_of_not_gt hs).trans (hcost_nonneg s)
  exact (not_lt_of_ge (integral_mono hmass hcost hpoint)) haverage

/-- Comparison of the integrated response masses and integrated errors gives a
single scale for both estimates. The thresholds must leave room in the integral
budget for the sum of the two costs. -/
theorem exists_scale_with_mass_and_error {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {central responses discrepancy : S → ℝ} {B ε : ℝ}
    (hc : Integrable central μ) (hr : Integrable responses μ) (hd : Integrable discrepancy μ)
    (hr_nonneg : ∀ s, 0 ≤ responses s) (hd_nonneg : ∀ s, 0 ≤ discrepancy s)
    (hB : 0 < B) (hε : 0 < ε)
    (hbudget : (∫ s, responses s ∂μ) / B + (∫ s, discrepancy s ∂μ) / ε <
      ∫ s, central s ∂μ) :
    ∃ s, 0 < central s ∧ responses s / central s < B ∧
      discrepancy s / central s < ε := by
  have hcost : Integrable (fun s => responses s / B + discrepancy s / ε) μ :=
    (hr.div_const B).add (hd.div_const ε)
  obtain ⟨s, hs, hcost_lt⟩ := exists_cost_lt_mass hc hcost
    (fun s => add_nonneg (div_nonneg (hr_nonneg s) hB.le)
      (div_nonneg (hd_nonneg s) hε.le))
    (by simpa only [integral_add (hr.div_const B) (hd.div_const ε), integral_div] using hbudget)
  refine ⟨s, hs, (div_lt_iff₀ hs).2 ?_, (div_lt_iff₀ hs).2 ?_⟩
  · rw [mul_comm]
    apply (div_lt_iff₀ hB).1
    exact lt_of_le_of_lt (le_add_of_nonneg_right (div_nonneg (hd_nonneg s) hε.le)) hcost_lt
  · rw [mul_comm]
    apply (div_lt_iff₀ hε).1
    exact lt_of_le_of_lt (le_add_of_nonneg_left (div_nonneg (hr_nonneg s) hB.le)) hcost_lt

/-- An eventual sequence of arbitrarily small errors yields one choice for each
index whose errors tend to zero. Feasibility at the finitely many early inputs
is required, and no rate of convergence is assumed. -/
theorem choose_sequence_with_vanishing_error {S : ℕ → Type*}
    (good : (i : ℕ) → S i → Prop) (error : (i : ℕ) → S i → ℝ)
    (hnonneg : ∀ i s, good i s → 0 ≤ error i s)
    (hfeasible : ∀ i, ∃ s, good i s)
    (hsmall : ∀ ε > 0, ∀ᶠ i in atTop, ∃ s, good i s ∧ error i s < ε) :
    ∃ select : (i : ℕ) → S i, (∀ i, good i (select i)) ∧
      Tendsto (fun i => error i (select i)) atTop (𝓝 0) := by
  classical
  let attainable (i : ℕ) : Set ℝ := {r | ∃ s, good i s ∧ error i s = r}
  have hne (i : ℕ) : (attainable i).Nonempty := by
    obtain ⟨s, hs⟩ := hfeasible i
    exact ⟨error i s, s, hs, rfl⟩
  have hbdd (i : ℕ) : BddBelow (attainable i) := by
    refine ⟨0, ?_⟩
    rintro r ⟨s, hs, rfl⟩
    exact hnonneg i s hs
  have happ (i : ℕ) :
      ∃ s, good i s ∧ error i s < sInf (attainable i) + 1 / ((i : ℝ) + 1) := by
    have hstep : 0 < 1 / ((i : ℝ) + 1) := by positivity
    obtain ⟨r, ⟨s, hs, rfl⟩, hr⟩ :=
      exists_lt_of_csInf_lt (hne i) (lt_add_of_pos_right _ hstep)
    exact ⟨s, hs, hr⟩
  choose select hgood happrox using happ
  refine ⟨select, hgood, Metric.tendsto_atTop.2 ?_⟩
  intro ε hε
  have hevent := hsmall (ε / 2) (half_pos hε)
  have hvanish : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hstep : ∀ᶠ i : ℕ in atTop, 1 / ((i : ℝ) + 1) < ε / 2 :=
    hvanish.eventually (gt_mem_nhds (half_pos hε))
  apply eventually_atTop.1
  filter_upwards [hevent, hstep] with i hi hi_step
  obtain ⟨s, hs, herr⟩ := hi
  have hinf : sInf (attainable i) ≤ error i s := csInf_le (hbdd i) ⟨s, hs, rfl⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg i (select i) (hgood i))]
  linarith [happrox i]

end YauGap.Selection
