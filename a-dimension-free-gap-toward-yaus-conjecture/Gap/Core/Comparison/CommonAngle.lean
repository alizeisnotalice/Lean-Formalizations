module
public import Gap.Core.Comparison.CommonTransfer

/-! # Mixed-angle replacement for arbitrary bounded unrestricted weights -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  (S : CommonPhysicalSources hn p h s ι)

variable {D c C η T r : ℝ} {F : ℝ → Amb n → ℝ}

abbrev kernelAngle (n : ℕ) := ℝ → (Metric.sphere (0:Amb n) 1 → ℝ) →
  (Metric.sphere (0:Amb n) 1 → ℝ) → ℝ

def mixedTime (T r : ℝ) (I : kernelAngle n) (f W : Amb n → ℝ)
    (F : ℝ → Amb n → ℝ) :=
  ∫⁻ t, ENNReal.ofReal (I (r*t) (f ∘ radial n) ((W*F t) ∘ radial n)) ∂logTime T

theorem mixedTime_eq (m : CommonMask S c C T D F) (hW : Charge W) (hf : Charge f) (r : ℝ) :
    mixedTime T r (RoundNormal.angularI n hn ρ A) f W F =
      (∫⁻ t, pair hn (r*t) (ρ*f) ((ρ*W)*F t) (tangentLoss A) ∂logTime T) ∧
    mixedTime T r (RoundNormal.angularIHat n hn ρ A) f W F =
      (∫⁻ t, pair hn (r*t) (ρ*f) ((ρ*W)*F t) (exteriorLoss A) ∂logTime T) := by
  constructor
  · apply lintegral_congr_ae
    filter_upwards [ae_time T] with t ht
    rw [mul_assoc ρ W (F t)]
    exact (actual_pair hn p h (r*t) hf (hW.mul (m.mask _ ht).charge)).1.symm
  · apply lintegral_congr_ae
    filter_upwards [ae_time T] with t ht
    rw [mul_assoc ρ W (F t)]
    exact (actual_pair hn p h (r*t) hf (hW.mul (m.mask _ ht).charge)).2.symm

theorem common_angle (m : CommonMask S c C T D F) (hη : 0 < η) (hr : r ∈ Ioc 0 1)
    (hW : Charge W) (he : raw (ρ*W) = S.law) (hf : Charge f) :
    mixedTime T r (RoundNormal.angularIHat n hn ρ A) f W F ≤
      ENNReal.ofReal (1+η)*mixedTime T r (RoundNormal.angularI n hn ρ A) f W F +
      ENNReal.ofReal (comparisonCost η D c C*s*r^gainExponent)*raw (ρ*f) univ := by
  obtain ⟨h1,h2⟩ := mixedTime_eq S m hW hf r
  rw [h1,h2]
  exact common_replace S m hη hr ((rho_charge p h).mul hW) he ((rho_charge p h).mul hf)

end YauGap.Comparison
