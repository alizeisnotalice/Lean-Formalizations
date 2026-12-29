module
public import R532.ActualABCWeakTheorem
public import R532.ActualOSWUnconditional
@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Pointwise Topology
noncomputable section
theorem abc_weak_asymmetric {α β γ:ℝ}
    (hβ:0<β)(hβα:β≤α)(hα:α<1)(hγ:0<γ)(hγ1:γ≤1)
    (hSum:α<β+γ):
    ∃χ:ℝ,0<χ ∧ χ≤1/2 ∧ ∃n₀:ℕ,∀n≥n₀,
      ∀A:Finset ℝ,A.Nonempty→(A.card:ℝ)≤(delta n)^(-α)→
      (∀a∈A,∀b∈A,a≠b→delta n≤|a-b|)→
      ∀X Y:Finset ℤ,X.Nonempty→Y.Nonempty→
      (∀x∈X,delta n*(x:ℝ)∈Icc (0:ℝ) 1)→
      (∀y∈Y,delta n*(y:ℝ)∈Icc (1:ℝ) 2)→
      abcSlopeNC (delta n) β ((delta n)^(-χ)) X (fun x:ℤ=>delta n*(x:ℝ))→
      abcSlopeNC (delta n) γ ((delta n)^(-χ)) Y (fun y:ℤ=>delta n*(y:ℝ))→
      ∃c∈abcPhysical (delta n) Y,(delta n)^(-χ)*A.card<spN (delta n) (A+abcDil c (abcPhysical (delta n) X)):=by
  have hmin : α < min 1 (β+γ):=lt_min hα hSum
  obtain ⟨σ,hασ,hσ⟩:=exists_between hmin
  have hσ1:σ<1:=hσ.trans_le (min_le_left _ _)
  have hσsum:σ<β+γ:=hσ.trans_le (min_le_right _ _)
  exact abc_weak_asymmetric_of_pointwise hβ hβα hα hγ hγ1 hασ hσ1 hσsum
    (fun v hv=>actual_OSW_weak ((lt_min hβ hγ).trans_le hv.1)
      (hv.2.trans_lt hσ1) (hv.2.trans_lt hσsum) (by linarith))
end
end R532.OS29
