module

public import R274

@[expose] public section
open R274 MeasureTheory Filter Topology
open scoped BigOperators
example (n d:ℕ) :
    actualN n d = sSup {a:ℝ|∃ f:(Fin n→Bool)→ℂ,
      (∃ P:MvPolynomial (Fin n) ℂ,P.totalDegree≤d ∧
        ∀ x,f x=MvPolynomial.eval (fun i=>if x i then 1 else 0) P) ∧
      f≠0 ∧ a=‖f‖/∫ x,‖f x‖ ∂cubeProbability n} := by
  unfold actualN cubeL1
  congr 1
  ext a
  constructor
  · rintro ⟨f,hf,hne,hq⟩
    exact ⟨f,(degree_iff_polynomial_restriction f).mp hf,hne,hq⟩
  · rintro ⟨f,hf,hne,hq⟩
    exact ⟨f,(degree_iff_polynomial_restriction f).mpr hf,hne,hq⟩
example (n:ℕ) : IsProbabilityMeasure (cubeProbability n) := inferInstance
#check actual_equation_1
#check actual_entropy_log_bound
#check actual_PS_limit
#check actual_PS_fixed_delta
#check actual_equation_2
#check actual_equation_3
#check actual_equation_4
#check actual_equation_5
#check actual_equation_6
#check endpoint_dist_le_two_bound
#check actual_equation_8
#check weighted_sq_le_L1
#check actualN_eq_mvPolynomialSup
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
