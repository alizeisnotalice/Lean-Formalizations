module

public import Gap.Geometry.WeakAngularPrimitiveFubini

/-! # The two mixed terms of W20 are the actual weighted primitive energies -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection YauGap.Endpoint
  YauGap.Moving YauGap.Comparison YauGap.Heat
open scoped ContDiff Topology InnerProductSpace NNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ G W : Amb n → ℝ} {A : Amb n → End n} {dG dW : Amb n → Amb n}

theorem physicalAngularTimeForm_moving_mixed_energy
    (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {t L : ℝ} (ht : 0 < t) (hL : 0 < L) (hG : VolumeHOne G dG) (hW : VolumeHOne W dW) (hWc : Charge W) :
    (∫ z in Ioi (1:ℝ),(96/z^97)*
      physicalRotationTimePair angularVectorAction hn 0 (min (z*t) L)
        (fun x => ρ x • A x (dG x)) (angularWeakGradient ρ W dW)) =
      ∫ x,⟪dG x,A x (stressHeatPrimitiveGradient (weighted ρ) W t L x)⟫_ℝ ∂weighted ρ := by
  obtain ⟨_,_,_,hR,_⟩ := volumeHOneAngularJet_representatives h hG
  have hU := (memLp_congr_ae hR).mp (Lp.memLp _)
  rw [physicalRotationTimePair_moving_stress_gradient hn p h ht hL hW hWc hU,
    weighted_integral_eq_mul h]
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  rw [real_inner_smul_left,
    (h.2.2.2 x hx).2.1.2.1 (dG x) (stressHeatPrimitiveGradient (weighted ρ) W t L x)]

end YauGap.Geometry
