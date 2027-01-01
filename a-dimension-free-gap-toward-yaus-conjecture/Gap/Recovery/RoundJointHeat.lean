module

public import Gap.Recovery.RoundHeatSemigroup
public import Gap.Recovery.RoundKernelDifferentiation

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Metric Filter Selection Moving
open scoped InnerProductSpace ContDiff Topology

theorem continuous_roundLapPost {n : ℕ} : Continuous (roundLapPost (n := n)) := by
  let C := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
  have hP : Continuous (proj (n := n)) := Geometry.continuous_proj
  have hA : Continuous (fun x => C (proj x)) := C.continuous.comp hP
  have hB : Continuous (fun x => C.flip (proj x)) := C.flip.continuous.comp hP
  exact continuous_const.clm_comp (hA.clm_comp hB)

theorem round_lapS_joint_continuity {n : ℕ} {u : ℝ → Amb n → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × Amb n => lapS (u p.1) p.2) (Ioi (0 : ℝ) ×ˢ univ) := by
  let T : Set (ℝ × Amb n) := Ioi (0 : ℝ) ×ˢ univ
  have hU : ContDiffOn ℝ (∞ + 1) (Function.uncurry u) T := hu
  let J := (InnerProductSpace.toDual ℝ (Amb n)).symm.toContinuousLinearEquiv
  have hDeriv : ContDiffOn ℝ ∞ (fun p : ℝ × Amb n => fderiv ℝ (u p.1) p.2) T :=
    hU.fderiv_right (n := ∞) isOpen_univ
  have hGrad : ContDiffOn ℝ ∞ (Function.uncurry (fun t : ℝ => gradS (u t))) T := by
    exact (contDiff_roundProj.comp contDiff_snd).contDiffOn.clm_apply
      (J.contDiff.comp_contDiffOn hDeriv)
  have hGrad' : ContDiffOn ℝ (0 + 1) (Function.uncurry (fun t : ℝ => gradS (u t))) T :=
    hGrad.of_le (by simp)
  have hDGrad : ContinuousOn (fun p : ℝ × Amb n => fderiv ℝ (gradS (u p.1)) p.2) T :=
    (hGrad'.fderiv_right (n := 0) isOpen_univ).continuousOn
  exact (continuous_roundLapPost.comp_continuousOn continuous_snd.continuousOn).clm_apply hDGrad

/-- Integrable data acquire joint time and space regularity from the actual
positive-time kernel. -/
theorem contDiffOn_roundHeatApply_of_integrable {n : ℕ} (K : RoundKernel n)
    (hJoint : ContDiffOn ℝ ∞ (fun p : (ℝ × Amb n) × Amb n => K p.1.1 p.1.2 p.2)
      ((Ioi (0 : ℝ) ×ˢ univ) ×ˢ univ))
    {f : Amb n → ℝ} (hF : Integrable f (round n)) (hMeas : Measurable f) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t => heatApply K t f)) (Ioi (0 : ℝ) ×ˢ univ) := by
  let S := sphere (0 : Amb n) (Real.sqrt n)
  let T : Set (ℝ × Amb n) := Ioi (0 : ℝ) ×ˢ univ
  have hS : ∀ᵐ x ∂round n, x ∈ S := by
    simpa only [S, mem_sphere, dist_zero_right] using round_support n
  have hK : ContDiffOn ℝ ∞ (Function.uncurry (fun (p : ℝ × Amb n) y => K p.1 p.2 y)) (T ×ˢ S) :=
    hJoint.mono (Set.prod_mono_right (subset_univ _))
  have hSmooth := contDiffOn_weighted_integral_compact_support (round n)
    (isCompact_sphere (0 : Amb n) _) hS (isOpen_Ioi.prod isOpen_univ) hK hF hMeas
  apply hSmooth.congr
  intro p hp
  change heatApply K p.1 f p.2 = ∫ y, K p.1 p.2 y * f y ∂round n
  exact ite_eq_right ((show 0 < p.1 from hp.1).ne')

/-- Joint positive-time smoothness of the genuine scalar kernel supplies
the regularity needed for energy uniqueness and the L² semigroup. -/
theorem roundHeatJointLaplacian_of_joint_smooth {n : ℕ} (K : RoundKernel n)
    (hJoint : ContDiffOn ℝ ∞ (fun p : (ℝ × Amb n) × Amb n => K p.1.1 p.1.2 p.2)
      ((Ioi (0 : ℝ) ×ˢ univ) ×ˢ univ)) :
    RoundHeatJointLaplacian K := by
  intro f hf
  have hU := contDiffOn_roundHeatApply_of_integrable K hJoint
    (round_integrable_of_continuous hf.continuous) hf.continuous.measurable
  exact (round_lapS_joint_continuity hU).mono (Set.prod_mono_right (subset_univ _))

end YauGap.Recovery
