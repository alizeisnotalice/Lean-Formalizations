module
public import Gap.Recovery.ActualPhaseCenterMassBound
public import Gap.Recovery.ActualPhaseHeatDifferenceTrace

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
def phaseP25EnergyCoefficient (c : ℕ→ℝ) (j : ℕ) (M : ℝ) :=
  M^2/(c j*(3/16:ℝ)^4)

def phaseP25SmallCoefficient (c : ℕ→ℝ) (j : ℕ) (a M H ε η δ : ℝ) :=
  (60*Components.traceConstant 16*phaseP25EnergyCoefficient c j M)*ε^(49/100:ℝ)+
  η*phaseP25EnergyCoefficient c j M+
  (2*M/a)^2*(H*δ/(1-Real.exp (-1)))*(1+ε⁻¹)

def phaseP25BadCoefficient (c : ℕ→ℝ) (j : ℕ) (M ε : ℝ) :=
  actualPhaseCenterMassConstant ε*phaseP25EnergyCoefficient c j M

def phaseP25FirstCoefficient (ε : ℝ) := 2*(1/2+ε)/ε

end YauGap.Recovery
