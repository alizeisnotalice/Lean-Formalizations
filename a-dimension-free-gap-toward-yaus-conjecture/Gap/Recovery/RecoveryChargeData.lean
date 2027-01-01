module

public import Gap.Recovery.ActualGradientRecoveryLimit
public import Gap.Recovery.RecoveryClippedVolumeBracket
public import Gap.Recovery.RecoveryDetectorFractionBudgets

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint Selection
open scoped ENNReal ContDiff Topology

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

namespace RecoveryGradientList

/-- The actual amplitude and dyadic band data of (M:24) and (M:6)
at one input. The center is common to every row. -/
structure DisplacementBandData (L : RecoveryGradientList n ι) (c C a D B : ℝ) where
  center : ℝ × Amb n → ℝ
  center_measurable : Measurable center
  amplitude : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T,
    ∀ᵐ y ∂L.patch i t, L.f i y ∈ Icc c C
  bands : ∀ j, recoveryBracket L.indices L.weight L.T (fun i t =>
    let U := {x | L.f i x ∈ Icc (c/2) (2*C)} ∩ logarithmicDyadicBands (fun x => center (t,x)) j
    (∫⁻ x in U,ENNReal.ofReal (L.s*‖gradS (L.f i) x‖^2) ∂round n)+
      ∫⁻ x in U,ENNReal.ofReal |L.b i x| ∂weighted L.ρ) ≤ ENNReal.ofReal B
  heat_bands : ∀ j i, i ∈ L.indices → ∀ᵐ t ∂logTime L.T,
    ∀ r ∈ Ioc 0 (1/2 : ℝ), ∀ᵐ x ∂round n,
      x ∈ logarithmicDyadicBands (fun x => center (t,x)) j →
      (∫ y,kernel n (r*t) y x ∂L.patch i t) ≤
        D*(L.s/t)*(t/(r*t))^(51/100 : ℝ)*Real.exp (-a*(j:ℝ)^2)

/-- Physical support and the four nonnegative volume costs of (M:25).
Each separate upper bound follows from the displayed bound on their sum. -/
structure RecoveryCutoffData (L : RecoveryGradientList n ι)
    (g ψ β : ι → ℝ → Amb n → ℝ) (B : ℝ) : Prop where
  cutoff : ∀ i t x, ‖x‖ = Real.sqrt n → 0 ≤ ψ i t x ∧ ψ i t x ≤ β i t x ∧ β i t x ≤ 1
  buffer : ∀ i t x, ‖x‖ = Real.sqrt n → β i t x ≠ 1 → ψ i t x = 0
  patch_one : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ∀ᵐ y ∂L.patch i t, ψ i t y = 1
  local_charge : ∀ i t x, ‖x‖ = Real.sqrt n → 0 < β i t x → L.b i x = g i t x
  area : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal (L.detectorArea β (i,t,0,()))) ≤ ENNReal.ofReal B
  inner : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal (L.detectorGradient ψ (i,t,0,()))) ≤ ENNReal.ofReal B
  outer : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal (L.detectorGradient β (i,t,1,()))) ≤ ENNReal.ofReal B
  gradient : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal (L.localizedGradientCost β i t)) ≤ ENNReal.ofReal B

/-- The signed domination, mass errors and actual geometric tensor costs
in (M:26)–(M:27). The reference density in the positive law is the
same physical density as in the rest of the input. -/
structure LocalChargeData (L : RecoveryGradientList n ι) (hn : 0 < n)
    (A : Amb n → End n) (g β : ι → ℝ → Amb n → ℝ) (ε : ι → ℝ → Measure (Amb n))
    (c C J N : ℝ) (R : ℝ → ℝ) : Prop where
  positive : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ENNReal.ofReal c • L.patch i t ≤
    (weighted L.ρ).withDensity (fun x => ENNReal.ofReal (max (g i t x) 0))+ε i t
  error : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal ((ε i t).real univ+∫ y,max (-g i t y) 0 ∂weighted L.ρ)) ≤ ENNReal.ofReal N
  original : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal (L.detectorOriginal A β (i,t,0,()))) ≤ ENNReal.ofReal J
  corrected : ∀ h ∈ Ioc (0:ℝ) 1, ∀ r ∈ Icc h (min (2*h) 1),
    recoveryBracket L.indices L.weight L.T (fun i t =>
      ENNReal.ofReal (L.detectorRemainder hn A g (i,t,r,()))) ≤ ENNReal.ofReal (C*r^(49/100 : ℝ)+R h)

end RecoveryGradientList

end YauGap.Recovery
