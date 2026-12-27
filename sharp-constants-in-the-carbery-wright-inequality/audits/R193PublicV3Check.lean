module

public import R193

@[expose] public section

open R193 R193.Actual MeasureTheory Set Real
open scoped ENNReal

-- Independent explicit public-v3 interpretation. The displayed density is
-- a genuine positive-support density on Lebesgue measure for every theta.
example (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    modelMeasure θ = ((volume.restrict (if θ=0 then Ioi 0 else Ioo 0 (1/θ))).withDensity
      (fun w => ENNReal.ofReal (if θ=0 then Real.exp (-w) else (max 0 (1-θ*w))^(1/θ-1)))) :=
  modelMeasure_eq_density hθ hθ'

example (θ r : ℝ) (hθ : 0≤θ) (hθ' : θ≤1) (hr : 0<r) :
    (⨆ t:{t:ℝ // 0<t ∧ (θ=0 ∨ t<1/θ)},
      ∫ w,((1-(if t.1≤0 then 1 else if θ=0 then Real.exp (-t.1) else (max 0 (1-θ*t.1))^(1/θ)))*
        (if w≤t.1 then 1 else 2*w/t.1-1))^r ∂modelMeasure θ) =
      max 1 ((2:ℝ)^r*∫ w,w^r ∂modelMeasure θ) :=
  actual_public_proposition_4_1 hθ hθ' hr

#check actual_theorem_1_1
#check actual_lemma_2_1_logConcave
#check actual_lemma_2_1_body
#check actual_lemma_2_1_logConcave_at
#check actual_lemma_2_1_body_at
#check actual_public_proposition_4_1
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
