module

-- Literal original public v1 Theorem 1.1, using the genuine two
-- propositions and the actual finite stopping proof.
public import PlanarFourier.OSTProp21Actual
public import PlanarFourier.MainStopping
public import PlanarFourier.AngularActualL2

@[expose] public section

namespace PlanarFourier
open MeasureTheory Set Filter R210.Actual
open scoped ENNReal Classical Topology
noncomputable section

/-- Original Theorem 1.1, with full mesh endpoints and exact logarithmic exponent. -/
theorem manuscriptThm11 : ManuscriptThm11:=
  manuscriptThm11_of_props manuscriptProp21_actual manuscriptProp31

end
end PlanarFourier

-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms PlanarFourier.manuscriptThm11
