module

public import Gap.Geometry.TensorHeatSmoothGenerator
public import Mathlib.Topology.Separation.Hausdorff

/-! # Weak continuity in time of the genuine spherical rotation heat law -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace NormedSpace Topology
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.L2Operator

namespace YauGap.Geometry

variable {n : ℕ}

abbrev HeatMomentMatrix (n k : ℕ) :=
  Matrix (Fin k → Fin (n+2)) (Fin k → Fin (n+2)) ℝ

noncomputable local instance (k : ℕ) : NormedAlgebra ℚ (HeatMomentMatrix n k) :=
  .restrictScalars ℚ ℝ (HeatMomentMatrix n k)

theorem tensorHeatProbability_continuous (hn : 0 < n) :
    Continuous (fun t : ℝ => rotationHeatProbability (EuclideanSpace.basisFun (Fin (n+2)) ℝ)
      (n : ℝ) (show 0 < (n : ℝ) by exact_mod_cast hn) (Real.toNNReal t)) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let Hn : 0 < (n : ℝ) := by exact_mod_cast hn
  let I := Σ k : ℕ, (Fin k → Fin (n+2)) × (Fin k → Fin (n+2))
  let F (i : I) : C(TensorRotationGroup n,ℝ) := ⟨
    (fun g => rotationMomentRepresentation e i.1 g i.2.1 i.2.2),
    (continuous_rotationMomentRepresentation e i.1).matrix_elem i.2.1 i.2.2⟩
  let M := fun (p : ProbabilityMeasure (TensorRotationGroup n)) i =>
    ∫ g, F i g ∂(p : Measure (TensorRotationGroup n))
  let μ := fun t : ℝ => rotationHeatProbability e n Hn (Real.toNNReal t)
  have hM : Continuous M :=
    continuous_pi fun i => ProbabilityMeasure.continuous_integral_of_compactSpace (F i)
  have hInj : Function.Injective M := by
    intro p q hp
    apply ProbabilityMeasure.toMeasure_injective
    apply rotation_probability_eq_of_moments e
    intro k
    ext i j
    let L := matrixEntryCLM i j
    have hMk (r : ProbabilityMeasure (TensorRotationGroup n)) :
        L (∫ g, rotationMomentRepresentation e k g ∂(r : Measure (TensorRotationGroup n))) =
          M r ⟨k,i,j⟩ :=
      (L.integral_comp_comm ((continuous_rotationMomentRepresentation e k).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).symm
    change L _ = L _
    rw [hMk,hMk]
    exact congrFun hp ⟨k,i,j⟩
  have hEmb : IsClosedEmbedding M :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap hM hInj hM.isClosedMap
  have hTime : Continuous (M ∘ μ) := by
    apply continuous_pi
    intro i
    let k := i.1
    let B := representedRotationGenerator e (n : ℝ) k
    let L := matrixEntryCLM i.2.1 i.2.2
    have hEq : (fun t => M (μ t) i) = fun t => L (exp ((Real.toNNReal t : ℝ) • B)) := by
      funext t
      have hI : Integrable (fun g => rotationMomentRepresentation e k g) (μ t : Measure (TensorRotationGroup n)) :=
        (continuous_rotationMomentRepresentation e k).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      change (∫ g, L (rotationMomentRepresentation e k g) ∂(μ t : Measure (TensorRotationGroup n))) = _
      rw [L.integral_comp_comm hI, rotationHeatProbability_moment]
    have hC : Continuous (fun t : ℝ => L (exp ((Real.toNNReal t : ℝ) • B))) :=
      L.continuous.comp (exp_continuous.comp
        ((NNReal.continuous_coe.comp continuous_real_toNNReal).smul continuous_const))
    exact hEq.symm ▸ hC
  change Continuous μ
  exact (hEmb.isEmbedding.continuous_iff (f := μ)).mpr hTime

theorem tensorHeatLaw_integral_continuous (hn : 0 < n) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : TensorRotationGroup n → F} (hf : Continuous f) :
    Continuous (fun t : ℝ => ∫ g, f g ∂tensorHeatLaw n hn (Real.toNNReal t)) :=
  (ProbabilityMeasure.continuous_integral_of_continuous_of_compactSpace hf).comp
    (tensorHeatProbability_continuous hn)

end YauGap.Geometry
