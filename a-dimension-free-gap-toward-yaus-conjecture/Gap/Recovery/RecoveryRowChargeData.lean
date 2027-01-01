module

public import Gap.Recovery.ActualRowGradientRecoveryLimit
public import Gap.Recovery.RecoveryChargeData

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint Selection
open scoped ENNReal ContDiff Topology

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

namespace RecoveryGradientList

/-- The actual amplitude and dyadic band data of (M:24) and (M:6)
at one input. The center is the physical source scale of each row. -/
structure RowDisplacementBandData (L : RecoveryGradientList n ι) (c C a D B : ℝ) where
  center : ι → ℝ × Amb n → ℝ
  center_measurable : ∀ i, Measurable (center i)
  amplitude : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T,
    ∀ᵐ y ∂L.patch i t, L.f i y ∈ Icc c C
  bands : ∀ j, recoveryBracket L.indices L.weight L.T (fun i t =>
    let U := {x | L.f i x ∈ Icc (c/2) (2*C)} ∩ logarithmicDyadicBands (fun x => center i (t,x)) j
    (∫⁻ x in U,ENNReal.ofReal (L.s*‖gradS (L.f i) x‖^2) ∂round n)+
      ∫⁻ x in U,ENNReal.ofReal |L.b i x| ∂weighted L.ρ) ≤ ENNReal.ofReal B
  heat_bands : ∀ j i, i ∈ L.indices → ∀ᵐ t ∂logTime L.T,
    ∀ r ∈ Ioc 0 (1/2 : ℝ), ∀ᵐ x ∂round n,
      x ∈ logarithmicDyadicBands (fun x => center i (t,x)) j →
      (∫ y,kernel n (r*t) y x ∂L.patch i t) ≤
        D*(L.s/t)*(t/(r*t))^(51/100 : ℝ)*Real.exp (-a*(j:ℝ)^2)

end RecoveryGradientList

end YauGap.Recovery
