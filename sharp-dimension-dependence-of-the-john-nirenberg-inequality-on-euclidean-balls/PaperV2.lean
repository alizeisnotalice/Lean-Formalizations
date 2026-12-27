module

public import Checks.Complete
public import PaperV2.Conditioned
public import PaperV2.FullGaussian
public import PaperV2.Path
public import PaperV2.Prefactor
public import PaperV2.LocalPlateau
public import PaperV2.GlobalPlateau
public import PaperV2.VariableRate
public import PaperV2.VariableLower

@[expose] public section

/- Full eight numbered statements of Hexagon 2612.06035v2. Checks.Complete
independently matches Theorem 1.1 and guards its six theorem-level entries.
The seven additional rows below include both directions of Remark 5.2. -/

#check @EuclideanBallJN.PaperV2.interior_conditional
/- info: 'EuclideanBallJN.PaperV2.interior_conditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- Exact message guard moved to the standalone auxiliary audit.
-- Auxiliary axiom audit in scripts/auxiliary.json

#check @EuclideanBallJN.PaperV2.full_gaussian_oscillation
/- info: 'EuclideanBallJN.PaperV2.full_gaussian_oscillation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- Exact message guard moved to the standalone auxiliary audit.
-- Auxiliary axiom audit in scripts/auxiliary.json

#check @EuclideanBallJN.PaperV2.path_conditional_means
/- info: 'EuclideanBallJN.PaperV2.path_conditional_means' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- Exact message guard moved to the standalone auxiliary audit.
-- Auxiliary axiom audit in scripts/auxiliary.json

#check @EuclideanBallJN.PaperV2.prefactor_general
/- info: 'EuclideanBallJN.PaperV2.prefactor_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- Exact message guard moved to the standalone auxiliary audit.
-- Auxiliary axiom audit in scripts/auxiliary.json

#check @EuclideanBallJN.PaperV2.plateau_local
/- info: 'EuclideanBallJN.PaperV2.plateau_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- Exact message guard moved to the standalone auxiliary audit.
-- Auxiliary axiom audit in scripts/auxiliary.json

#check @EuclideanBallJN.PaperV2.plateau_global
/- info: 'EuclideanBallJN.PaperV2.plateau_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- Exact message guard moved to the standalone auxiliary audit.
-- Auxiliary axiom audit in scripts/auxiliary.json

#check @EuclideanBallJN.PaperV2.rate_upper
/- info: 'EuclideanBallJN.PaperV2.rate_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- Exact message guard moved to the standalone auxiliary audit.
-- Auxiliary axiom audit in scripts/auxiliary.json

#check @EuclideanBallJN.PaperV2.rate_lower
/- info: 'EuclideanBallJN.PaperV2.rate_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- Exact message guard moved to the standalone auxiliary audit.
-- Auxiliary axiom audit in scripts/auxiliary.json
