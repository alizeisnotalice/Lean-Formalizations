module

public import Checks.Target
public import EuclideanBallJN

/- Each proof is type-checked directly against the independent transcription. -/
example : BallTarget.local_one := EuclideanBallJN.local_one
example : BallTarget.local_two := EuclideanBallJN.local_two
example : BallTarget.global_one := EuclideanBallJN.global_one
example : BallTarget.global_two := EuclideanBallJN.global_two

example : BallTarget.local_one ∧ BallTarget.local_two ∧
    BallTarget.global_one ∧ BallTarget.global_two :=
  EuclideanBallJN.euclidean_ball_orders

example : BallTarget.uniform := EuclideanBallJN.sharp_dimension_dependence

/- info: 'EuclideanBallJN.local_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- Exact message guard moved to the standalone auxiliary audit.
-- Auxiliary axiom audit in scripts/auxiliary.json

/- info: 'EuclideanBallJN.local_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- Exact message guard moved to the standalone auxiliary audit.
-- Auxiliary axiom audit in scripts/auxiliary.json

/- info: 'EuclideanBallJN.global_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- Exact message guard moved to the standalone auxiliary audit.
-- Auxiliary axiom audit in scripts/auxiliary.json

/- info: 'EuclideanBallJN.global_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- Exact message guard moved to the standalone auxiliary audit.
-- Auxiliary axiom audit in scripts/auxiliary.json

/- info: 'EuclideanBallJN.euclidean_ball_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- Exact message guard moved to the standalone auxiliary audit.
-- Auxiliary axiom audit in scripts/auxiliary.json

/- info: 'EuclideanBallJN.sharp_dimension_dependence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- Exact message guard moved to the standalone auxiliary audit.
-- Auxiliary axiom audit in scripts/auxiliary.json
