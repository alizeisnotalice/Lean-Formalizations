module

public import Gap.Recovery.VectorHeatContinuity
public import Gap.Angular.ChargeTensorAdjoint

/-! # Symmetry of the actual one-form heat on the round sphere -/

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry InnerProductSpace Metric
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {n : ℕ}

def roundVectorPair (n : ℕ) (Y Z : Amb n → Amb n) : ℝ :=
  ∫ x, ⟪Y x,Z x⟫_ℝ ∂round n

theorem roundVectorPair_comm (Y Z : Amb n → Amb n) :
    roundVectorPair n Y Z = roundVectorPair n Z Y := by
  unfold roundVectorPair
  apply integral_congr_ae
  exact ae_of_all _ fun _ => real_inner_comm _ _

@[simp] theorem vectorRotationHeat_zero (hn : 0 < n) (Y : Amb n → Amb n) :
    vectorRotationHeat hn 0 Y = Y := by
  funext x
  rw [vectorRotationHeat,tensorHeatLaw_zero hn,integral_dirac]
  simp [rotateVector]

theorem continuous_rotateVector_joint {Y : Amb n → Amb n} (hY : Continuous Y) :
    Continuous (fun p : Amb n × TensorRotationGroup n => rotateVector p.2 Y p.1) := by
  have hG : Continuous (fun g : TensorRotationGroup n => (g : End n)) := continuous_subtypeVal
  have hA : Continuous (fun g : TensorRotationGroup n => (star g : End n)) :=
    (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp hG
  exact (hA.comp continuous_snd).clm_apply (hY.comp ((hG.comp continuous_snd).clm_apply continuous_fst))

theorem vectorRotationHeat_continuous (hn : 0 < n) (t : NNReal) {Y : Amb n → Amb n}
    (hY : Continuous Y) : Continuous (vectorRotationHeat hn t Y) := by
  let J : Amb n → ℝ × Amb n := fun x => (t,x)
  have hJ : Continuous J := continuous_const.prodMk continuous_id
  have h := (vectorRotationHeat_joint_continuous hn hY).comp hJ
  have he : ((fun p : ℝ × Amb n => vectorRotationHeat hn (Real.toNNReal p.1) Y p.2) ∘ J) =
      vectorRotationHeat hn t Y := by
    funext x
    change vectorRotationHeat hn (Real.toNNReal (t : ℝ)) Y x = _
    rw [Real.toNNReal_coe]
  rwa [he] at h

theorem roundVectorPair_rotate (g : TensorRotationGroup n) {Y Z : Amb n → Amb n} :
    roundVectorPair n Y (rotateVector g Z) = roundVectorPair n (rotateVector g⁻¹ Y) Z := by
  let f := fun x => ⟪rotateVector g⁻¹ Y x,Z x⟫_ℝ
  let G := Unitary.linearIsometryEquiv g
  have hMP := measurePreserving_unitary_round g
  change _ = ∫ x, f x ∂round n
  rw [← hMP.integral_comp G.toHomeomorph.measurableEmbedding f]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  have hi := Unitary.inner_map_map (star g) (rotateVector g⁻¹ Y ((g : End n) x)) (Z ((g : End n) x))
  have hOne : rotateVector g (rotateVector g⁻¹ Y) x = Y x := by
    rw [rotateVector_comp,inv_mul_cancel]
    simp [rotateVector]
  change ⟪Y x,rotateVector g Z x⟫_ℝ =
    ⟪rotateVector g⁻¹ Y ((g : End n) x),Z ((g : End n) x)⟫_ℝ
  change ⟪rotateVector g (rotateVector g⁻¹ Y) x,rotateVector g Z x⟫_ℝ = _ at hi
  rwa [hOne] at hi

theorem roundVectorPair_heat_expand (hn : 0 < n) (t : NNReal) {Y Z : Amb n → Amb n}
    (hY : Continuous Y) (hZ : Continuous Z) :
    roundVectorPair n Y (vectorRotationHeat hn t Z) =
      ∫ g, roundVectorPair n Y (rotateVector g Z) ∂tensorHeatLaw n hn t := by
  let μ := tensorHeatLaw n hn t
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn t
  let : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let F := fun p : Amb n × TensorRotationGroup n => ⟪Y p.1,rotateVector p.2 Z p.1⟫_ℝ
  have hF : Continuous F := (hY.comp continuous_fst).inner (continuous_rotateVector_joint hZ)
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
  change L (∫ g, rotateVector g Z x ∂μ) = ∫ g, L (rotateVector g Z x) ∂μ
  exact (L.integral_comp_comm (rotateVector_integrable hn t hZ x)).symm

/-- The genuine one-form rotation heat is self-adjoint for normalized round
area. No regularity higher than continuity is required. -/
theorem roundVectorPair_heat_selfAdjoint (hn : 0 < n) (t : NNReal) {Y Z : Amb n → Amb n}
    (hY : Continuous Y) (hZ : Continuous Z) :
    roundVectorPair n Y (vectorRotationHeat hn t Z) =
      roundVectorPair n (vectorRotationHeat hn t Y) Z := by
  rw [roundVectorPair_heat_expand hn t hY hZ,roundVectorPair_comm (vectorRotationHeat hn t Y) Z,
    roundVectorPair_heat_expand hn t hZ hY]
  have hIm : Measurable (fun g : TensorRotationGroup n => g⁻¹) := by
    have hc : Continuous (fun g : TensorRotationGroup n => ((g⁻¹ : TensorRotationGroup n) : End n)) :=
      (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp continuous_subtypeVal
    exact (continuous_induced_rng.mpr hc).measurable
  let I : TensorRotationGroup n ≃ᵐ TensorRotationGroup n := ⟨Equiv.inv _,hIm,hIm⟩
  have hInv : MeasurePreserving I (tensorHeatLaw n hn t) (tensorHeatLaw n hn t) :=
    ⟨I.measurable,rotationHeatProbability_map_inv _ _ _⟩
  let k := fun g : TensorRotationGroup n => roundVectorPair n Z (rotateVector g Y)
  change _ = ∫ g, k g ∂tensorHeatLaw n hn t
  rw [← hInv.integral_comp' k]
  apply integral_congr_ae
  exact ae_of_all _ fun g => (roundVectorPair_rotate g).trans (roundVectorPair_comm _ _)

end YauGap.Recovery
