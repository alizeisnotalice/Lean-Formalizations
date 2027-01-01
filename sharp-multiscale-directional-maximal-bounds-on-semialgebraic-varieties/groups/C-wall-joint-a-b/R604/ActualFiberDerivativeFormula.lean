module
public import R604.ActualBranchCountPowerForm
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

/-- Fixed-variable first-order derivative predicate on a true open
scalar domain. Quantification only over the local epsilon/delta and
one graph point, and all inequalities are real polynomial inequalities. -/
theorem actual_fiber_derivative_iff_polynomial {g:ℝ→ℝ}{a c t h:ℝ}(ht:t∈Ioo a c):
    HasDerivAt g h t↔∀ε:ℝ,0<ε→∃δ:ℝ,0<δ∧∀s∈Ioo a c,
      0<(s-t)^2→(s-t)^2<δ^2→(g s-g t-h*(s-t))^2<ε^2*(s-t)^2:=by
  rw [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhdsWithin_nhds]
  simp only [Real.dist_eq,mem_compl_iff,mem_singleton_iff]
  have hEq:∀s ε:ℝ,s≠t→0<ε→(|slope g t s-h|<ε↔(g s-g t-h*(s-t))^2<ε^2*(s-t)^2):=by
    intro s ε hs hε
    have hst:s-t≠0:=sub_ne_zero.mpr hs
    have he:(g s-g t)/(s-t)-h=(g s-g t-h*(s-t))/(s-t):=by field_simp
    rw [slope_def_field,he,abs_div,div_lt_iff₀ (abs_pos.mpr hst)]
    rw [←abs_of_pos hε,←abs_mul,←sq_lt_sq]
    rw [mul_pow,sq_abs]
  constructor
  · intro H ε hε
    obtain ⟨δ,hδ,Hδ⟩:=H ε hε
    refine ⟨δ,hδ,?_⟩
    intro s hs hne hds
    have hst:s≠t:=by intro h;subst s;norm_num at hne
    have hAbs:|s-t|<δ:=by
      rw [←abs_of_pos hδ,←sq_lt_sq]
      simpa using hds
    exact (hEq s ε hst hε).mp (Hδ hst hAbs)
  · intro H ε hε
    obtain ⟨δ,hδ,Hδ⟩:=H ε hε
    let Δ:=min δ (min (t-a) (c-t))
    have hΔ:0<Δ:=lt_min hδ (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
    refine ⟨Δ,hΔ,?_⟩
    intro s hs hds
    have hdδ:|s-t|<δ:=hds.trans_le (min_le_left _ _)
    have hsI:s∈Ioo a c:=by
      have ha:Δ≤t-a:=(min_le_right _ _).trans (min_le_left _ _)
      have hc:Δ≤c-t:=(min_le_right _ _).trans (min_le_right _ _)
      have H:=abs_lt.mp hds
      constructor <;> linarith [H.1,H.2]
    have hsq:(s-t)^2<δ^2:=by
      rw [sq_lt_sq,abs_of_pos hδ]
      exact hdδ
    exact (hEq s ε hs hε).mpr (Hδ s hsI (sq_pos_of_ne_zero (sub_ne_zero.mpr hs)) hsq)
end
end R604
