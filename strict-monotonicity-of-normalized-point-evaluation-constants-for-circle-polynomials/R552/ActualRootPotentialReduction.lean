module
public import R552.ActualRootPotentialSymmetry
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_rootPotential_sum_upper {n : ℕ} (hn : 0<n) (p : StrictExponent) :
    (∑ w∈(extremalPolynomial n p).roots.toFinset,extremalLogRootPotential n p w)≤
      (n:ℝ)*actualBoundaryPotential n p (toothNode n p (actual_middle_node n)) := by
  let S := (extremalPolynomial n p).roots.toFinset
  have hcard : S.card=n := by
    rw [show S=(extremalPolynomial n p).roots.toFinset from rfl,Multiset.toFinset_card_of_nodup (actual_extremal_roots_nodup n p)]
    exact actual_extremal_roots_card n p
  calc
    _≤ ∑ _w∈S,actualBoundaryPotential n p (toothNode n p (actual_middle_node n)) :=
      Finset.sum_le_sum fun w hw => actual_rootPotential_middle_upper hn p (by simpa [S] using hw)
    _=_ := by simp [hcard,nsmul_eq_mul]

theorem actual_rootPotential_log_derivative_lower {n : ℕ} (hn : 0<n) (p : StrictExponent) :
    (n:ℝ)*(1/(2*toothSlope n p)-actualBoundaryPotential n p (toothNode n p (actual_middle_node n)))≤
      deriv (fun q => Real.log (denominator (n:ℝ) (circleMinimum n) q)) p := by
  rw [(actual_root_log_derivative n p.2).deriv]
  have h := actual_rootPotential_sum_upper hn p
  change (n:ℝ)*(1/(2*toothSlope n p)-actualBoundaryPotential n p (toothNode n p (actual_middle_node n)))≤
    (n:ℝ)/(2*toothSlope n p)-(∑ w∈(extremalPolynomial n p).roots.toFinset,extremalLogRootPotential n p w)
  rw [show (n:ℝ)*(1/(2*toothSlope n p)-actualBoundaryPotential n p (toothNode n p (actual_middle_node n)))=
    (n:ℝ)/(2*toothSlope n p)-(n:ℝ)*actualBoundaryPotential n p (toothNode n p (actual_middle_node n)) by ring]
  linarith
end R552
