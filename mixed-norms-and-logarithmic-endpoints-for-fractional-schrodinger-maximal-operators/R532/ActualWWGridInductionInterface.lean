module
public import R532.ActualWWAnisotropicQuantity

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section

/-- The literal finite-grid WW induction claim at one scale.
The separate absolute Katz--Tao count, absolute shade gamma,
and coarse two-ends interval condition are actual hypotheses.
A reverse induction may only use this predicate at smaller
dyadic indices. No instance of it is assumed as a final theorem. -/
def WWGridIncidenceAt (n:ℕ)(t η β₀ e L c:ℝ):Prop:=
  ∀ C K B Γ ρ:ℝ,1 ≤ C → 1 ≤ K → 1 ≤ B → 1 ≤ Γ →
    delta n ≤ ρ → ρ ≤ (delta n)^η →
    ∀ M:ℕ,0 < M → ∀ D:NiceConfig n 0 1 C M,
    wwPointKT (delta n) t K D.P →
    (∀p∈D.P,wwRowKT (delta n) (min t (2-t)) Γ (D.rows p)) →
    (∀p∈D.P,wwRowCoarse ρ (delta n) β₀ B (D.rows p)) →
    c*(delta n)^e*(C*K*B)^(-L)*wwIncidenceQuantity (delta n) t Γ M D.P.card ≤ (D.U.card:ℝ)

end
end R532.OS29
