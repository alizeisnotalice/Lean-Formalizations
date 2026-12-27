module

public import R256

@[expose] public section
open R256 R256.Actual MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal

-- Expanded exact model identities for the public v3 theorem statements.
example (r:ℝ) : growthA r = Real.sqrt (Real.log (2+1/(r-2))) := rfl
example (p:ℝ) : gammaP p = max 1 (1/(p-1)) := rfl
example (u α:ℝ) : orliczPsiAlpha α u = ∫ t in (0:ℝ)..u, 2*t/(Real.log (Real.log (Real.exp (Real.exp 1)+1/t)))^α := rfl
example {H:Type*} [NormedAddCommGroup H] (m:ℕ→H) (r:ℝ) :
    variationR r m =
      ⨆ n:ℕ, ⨆ π:Fin (n+1)→ℕ,
        if StrictMono π then ENNReal.ofReal ((∑ i:Fin n, ‖m (π i.succ)-m (π i.castSucc)‖^r)^(1/r)) else 0 := by
  classical
  rfl
example {H:Type*} [NormedAddCommGroup H] (m:ℕ→H) (Φ:ℝ→ℝ) :
    variationLux Φ m =
      ⨆ n:ℕ, ⨆ π:Fin (n+1)→ℕ,
        if StrictMono π then sInf {v:ℝ≥0∞|∃ b:ℝ,0<b ∧
          (∑ i:Fin n,Φ (‖m (π i.succ)-m (π i.castSucc)‖/b))≤1 ∧ v=ENNReal.ofReal b} else 0 := by
  classical
  rfl
#check actual_R256_growth_weighted
#check actual_R256_growth_weak
#check actual_R256_complex_growth_weighted
#check actual_R256_complex_growth_weak
#check actual_R256_endpoint_weighted
#check actual_R256_endpoint_weak
#check actual_R256_complex_endpoint_weighted
#check actual_R256_complex_endpoint_weak
#check actual_public_growth_lower
#check actual_gaussian_orlicz_norm_failure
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
