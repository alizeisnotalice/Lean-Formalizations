module
public import Challenge.PhysicalAllExponents
@[expose] public section
noncomputable section
namespace R587
open Set Filter MeasureTheory UniformSpace Completion
open scoped ENNReal Topology CStarAlgebra ComplexOrder
universe u
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}

def physicalLocalize (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)]
    (I:Set Circle)(hI:MeasurableSet I)(f:ActualTimeP τ p):ActualTimeP τ p:=
  ((Lp.memLp f).indicator hI.nullMeasurableSet).toLp (I.indicator (f:Circle → CompleteP τ p))

def rawPhysicalSimple (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)](f:SimpleFunc Circle A):ActualTimeP τ p:=
  let s:=f.map (fun a=>((show TracialDataCore τ p from a):CompleteP τ p))
  (s.memLp_of_isFiniteMeasure (ENNReal.ofReal p) circleProbability).toLp s

end R587
