module

public import Gap.Geometry.RankThreeIsometry
public import Gap.Angular.RotationHeatSymmetry

/-! # Self-adjointness of genuine round rank-three rotation heat -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace Metric
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

def roundRankThreePair (n : ℕ) (Y Z : Amb n → RankThree n) : ℝ :=
  ∫ x, ⟪Y x,Z x⟫_ℝ ∂round n

theorem roundRankThreePair_comm (Y Z : Amb n → RankThree n) :
    roundRankThreePair n Y Z = roundRankThreePair n Z Y :=
  integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)

theorem roundRankThreePair_rotate (g : TensorRotationGroup n) {Y Z : Amb n → RankThree n} :
    roundRankThreePair n Y (rotateRankThree g Z) = roundRankThreePair n (rotateRankThree g⁻¹ Y) Z := by
  let f := fun x => ⟪rotateRankThree g⁻¹ Y x,Z x⟫_ℝ
  let G := Unitary.linearIsometryEquiv g
  have hMP := measurePreserving_unitary_round g
  change _ = ∫ x, f x ∂round n
  rw [← hMP.integral_comp G.toHomeomorph.measurableEmbedding f]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  have hi := rankThreePullback_inner g (rotateRankThree g⁻¹ Y ((g : End n) x)) (Z ((g : End n) x))
  have hOne : rotateRankThree g (rotateRankThree g⁻¹ Y) x = Y x := by
    rw [rotateRankThree_comp,inv_mul_cancel,rotateRankThree_one]
  change ⟪Y x,rotateRankThree g Z x⟫_ℝ =
    ⟪rotateRankThree g⁻¹ Y ((g : End n) x),Z ((g : End n) x)⟫_ℝ
  change ⟪rotateRankThree g (rotateRankThree g⁻¹ Y) x,rotateRankThree g Z x⟫_ℝ = _ at hi
  rwa [hOne] at hi

set_option maxHeartbeats 500000 in
theorem roundRankThreePair_heat_expand (hn : 0 < n) (t : NNReal) {Y Z : Amb n → RankThree n}
    (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) :
    roundRankThreePair n Y (rankThreeRotationHeat hn t Z) =
      ∫ g, roundRankThreePair n Y (rotateRankThree g Z) ∂tensorHeatLaw n hn t := by
  let μ := tensorHeatLaw n hn t
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn t
  let : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let F : Amb n × TensorRotationGroup n → ℝ := fun p => ⟪Y p.1,rotateRankThree p.2 Z p.1⟫_ℝ
  have hF : Continuous F := (hY.continuous.comp continuous_fst).inner
    (rotateRankThree_joint_continuous hZ)
  let S := sphere (0 : Amb n) (Real.sqrt (n : ℝ))
  have hS : IsCompact S := isCompact_sphere _ _
  have he : ∀ᵐ p ∂(round n).prod μ, p ∈ S ×ˢ (univ : Set (TensorRotationGroup n)) :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hS.measurableSet.prod MeasurableSet.univ)).mpr
      ((round_support n).mono fun _ hx => ae_of_all _ fun g => ⟨mem_sphere_zero_iff_norm.mpr hx,mem_univ g⟩)
  have hi := hF.continuousOn.integrableOn_compact (μ := (round n).prod μ) (hS.prod isCompact_univ)
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem he] at hi
  change _ = ∫ g, ∫ x, F (x,g) ∂round n ∂μ
  rw [← integral_integral_swap hi]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  let L := innerSL ℝ (Y x)
  change L (∫ g, rotateRankThree g Z x ∂μ) = ∫ g, L (rotateRankThree g Z x) ∂μ
  have hx : Integrable (fun g : TensorRotationGroup n => rotateRankThree g Z x) μ :=
    (rotateRankThree_continuous hZ x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (L.integral_comp_comm hx).symm

theorem roundRankThreePair_heat_selfAdjoint (hn : 0 < n) (t : NNReal) {Y Z : Amb n → RankThree n}
    (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) :
    roundRankThreePair n Y (rankThreeRotationHeat hn t Z) =
      roundRankThreePair n (rankThreeRotationHeat hn t Y) Z := by
  rw [roundRankThreePair_heat_expand hn t hY hZ,
    roundRankThreePair_comm (rankThreeRotationHeat hn t Y) Z,
    roundRankThreePair_heat_expand hn t hZ hY]
  have hIm : Measurable (fun g : TensorRotationGroup n => g⁻¹) := by
    have hc : Continuous (fun g : TensorRotationGroup n => ((g⁻¹ : TensorRotationGroup n) : End n)) :=
      (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp continuous_subtypeVal
    exact (continuous_induced_rng.mpr hc).measurable
  let I : TensorRotationGroup n ≃ᵐ TensorRotationGroup n := ⟨Equiv.inv _,hIm,hIm⟩
  have hInv : MeasurePreserving I (tensorHeatLaw n hn t) (tensorHeatLaw n hn t) :=
    ⟨I.measurable,rotationHeatProbability_map_inv _ _ _⟩
  let k := fun g : TensorRotationGroup n => roundRankThreePair n Z (rotateRankThree g Y)
  change _ = ∫ g, k g ∂tensorHeatLaw n hn t
  rw [← hInv.integral_comp' k]
  apply integral_congr_ae
  exact ae_of_all _ fun g => (roundRankThreePair_rotate g).trans (roundRankThreePair_comm _ _)

end YauGap.Geometry
