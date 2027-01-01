module
public import Gap.Core.Comparison.Unrestricted

/-! # Normal and tangent pair-kernel definitions in the paper -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open Metric InnerProductSpace
open scoped ENNReal
variable {D : Test n}

def onAngles (hn : 0 < n) (l : ℝ) (ρ F W : Amb n → ℝ) (D : Test n) : ℝ :=
  let L := roundRotationHeatLaw n hn
  ∫ a, F (radial n a.1)*W (radial n (L.roundRotation a.2 a.1))*D (radial n a.1) a.2
    ∂RoundNormal.pairMeasure L ρ (Real.sqrt n) l

theorem onAngles_eq (hn : 0 < n) (h : SmoothPair ρ A) (l : ℝ) :
    onAngles hn l ρ F W (tangentLoss A) =
      RoundNormal.angularI n hn ρ A l (F ∘ radial n) (W ∘ radial n) ∧
    onAngles hn l ρ F W (exteriorLoss A) =
      RoundNormal.angularIHat n hn ρ A l (F ∘ radial n) (W ∘ radial n) := by
  constructor
  · unfold onAngles RoundNormal.angularI
    apply integral_congr_ae
    apply ae_of_all
    intro p
    exact congrArg (fun a => F (radial n p.1)*W (radial n ((roundRotationHeatLaw n hn).roundRotation
      p.2 p.1))*a) (actual_stress_center_pair_angle hn h p.1 p.2)
  · unfold onAngles RoundNormal.angularIHat
    apply integral_congr_ae
    apply ae_of_all
    intro p
    exact congrArg (fun a => F (radial n p.1)*W (radial n ((roundRotationHeatLaw n hn).roundRotation
      p.2 p.1))*a) (roundNormalTraceAngle_rotation (A := A) hn p.1 p.2)

def signedPair (f w : Amb n → ℝ) (D : Test n) (p : Amb n × TensorRotationGroup n) :=
  f p.1 * w ((p.2 : End n) p.1) * D p.1 p.2

theorem signed_measurable (hf : Charge f) (hw : Charge w) (hD : Observable D) :
    Measurable (signedPair f w D) := by
  have hR : Continuous (fun p : Amb n × TensorRotationGroup n => (p.2 : End n) p.1) :=
    (continuous_subtypeVal.comp continuous_snd).clm_apply continuous_fst
  exact ((hf.meas.comp measurable_fst).mul (hw.meas.comp hR.measurable)).mul hD.cont.measurable

theorem signed_nonneg (hf : Charge f) (hw : Charge w) (hD : Observable D)
    (p : Amb n × TensorRotationGroup n) (hp : ‖p.1‖ = Real.sqrt n) :
    0 ≤ signedPair f w D p ∧ ENNReal.ofReal (signedPair f w D p) = pairWeight f w D p := by
  have h₀ := hf.pos p.1 hp
  have h₁ := hw.pos ((p.2 : End n) p.1) (by rw [Unitary.norm_map,hp])
  rw [signedPair,mul_assoc]
  exact ⟨mul_nonneg h₀ (mul_nonneg h₁ (hD.pos _ hp _)),ENNReal.ofReal_mul h₀⟩

end YauGap.Comparison
