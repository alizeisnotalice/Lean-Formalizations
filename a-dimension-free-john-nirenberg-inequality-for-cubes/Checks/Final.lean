module

public import JohnNirenberg
public import Checks.Target

@[expose] public section

/-! Portable statement and axiom checks, built by the default Lake target.
The independent definitions in Checks.Target import only the basic definitions. -/

example : Target.statement := JohnNirenberg.dimensionFree
example : Target.exponential := JohnNirenberg.johnNirenberg
example : Target.existence := JohnNirenberg.exists_constants

/- info: 'JohnNirenberg.dimensionFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- Exact message guard moved to the standalone auxiliary audit.
-- Auxiliary axiom audit in scripts/auxiliary.json

/- info: 'JohnNirenberg.johnNirenberg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- Exact message guard moved to the standalone auxiliary audit.
-- Auxiliary axiom audit in scripts/auxiliary.json

/- info: 'JohnNirenberg.exists_constants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- Exact message guard moved to the standalone auxiliary audit.
-- Auxiliary axiom audit in scripts/auxiliary.json
