module

public import Gap.Geometry.TensorHeatCovariance
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Weak physical pairings against finite mixtures of rotations -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def rotationVolumeL2 (K : TensorRotationGroup n → E →L[ℝ] E) (g : TensorRotationGroup n) :
    Lp E 2 (round n) →L[ℝ] Lp E 2 (round n) :=
  ((K g).compLpL 2 (round n)).comp
    ((Lp.compMeasurePreservingₗᵢ (E := E) (𝕜 := ℝ) (p := 2) _ (measurePreserving_unitary_round g)).toContinuousLinearMap)

theorem rotationVolumeL2_ae (K : TensorRotationGroup n → E →L[ℝ] E)
    (g : TensorRotationGroup n) (u : Lp E 2 (round n)) :
    rotationVolumeL2 K g u =ᵐ[round n] fun x => K g (u ((g : End n) x)) := by
  change (K g).compLp (Lp.compMeasurePreserving _ (measurePreserving_unitary_round g) u) =ᵐ[round n] _
  filter_upwards [(K g).coeFn_compLp (Lp.compMeasurePreserving _ (measurePreserving_unitary_round g) u),
    Lp.coeFn_compMeasurePreserving u (measurePreserving_unitary_round g)] with x hx hU
  rw [hx,hU]
  rfl

theorem rotationVolumeL2_norm (K : TensorRotationGroup n → E →L[ℝ] E) (hK : ∀ g, Isometry (K g))
    (g : TensorRotationGroup n) (u : Lp E 2 (round n)) :
    ‖rotationVolumeL2 K g u‖ = ‖u‖ := by
  change ‖(K g).compLp (Lp.compMeasurePreserving _ (measurePreserving_unitary_round g) u)‖ = _
  rw [ContinuousLinearMap.norm_compLp_of_isometry (hK g),Lp.norm_compMeasurePreserving]

theorem weakRotationIntegrand_eq (K : TensorRotationGroup n → E →L[ℝ] E)
    (u v : Lp E 2 (round n)) (g : TensorRotationGroup n) :
    ⟪u,rotationVolumeL2 K g v⟫_ℝ = ∫ x,⟪u x,K g (v ((g : End n) x))⟫_ℝ ∂round n := by
  rw [L2.inner_def]
  apply integral_congr_ae
  exact (rotationVolumeL2_ae K g v).mono fun x hx => congrArg (fun z => ⟪u x,z⟫_ℝ) hx

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem weakRotationIntegrand_integrable (K : TensorRotationGroup n → E →L[ℝ] E)
    (hMeas : Measurable (fun q : TensorRotationGroup n × E => K q.1 q.2)) (hK : ∀ g, Isometry (K g))
    (μ : Measure (TensorRotationGroup n)) [IsFiniteMeasure μ] (u v : Lp E 2 (round n)) :
    Integrable (fun g => ⟪u,rotationVolumeL2 K g v⟫_ℝ) μ := by
  have hg : Continuous (fun q : TensorRotationGroup n × Amb n => (q.1 : End n) q.2) :=
    (continuous_subtypeVal.comp continuous_fst).clm_apply continuous_snd
  have hv : Measurable (fun q : TensorRotationGroup n × Amb n => v ((q.1 : End n) q.2)) :=
    (Lp.stronglyMeasurable v).measurable.comp hg.measurable
  have hu : Measurable (fun q : TensorRotationGroup n × Amb n => u q.2) :=
    (Lp.stronglyMeasurable u).measurable.comp measurable_snd
  have hB : Measurable (fun q : TensorRotationGroup n × Amb n => ⟪u q.2,K q.1 (v ((q.1 : End n) q.2))⟫_ℝ) :=
    ((continuous_fst.inner continuous_snd : Continuous (fun q : E × E => ⟪q.1,q.2⟫_ℝ)).measurable).comp
      (hu.prodMk (hMeas.comp (measurable_fst.prodMk hv)))
  have hM : Measurable (fun g => ⟪u,rotationVolumeL2 K g v⟫_ℝ) := by
    simp_rw [weakRotationIntegrand_eq]
    exact (show StronglyMeasurable (Function.uncurry (fun g x => ⟪u x,K g (v ((g : End n) x))⟫_ℝ))
      from hB.stronglyMeasurable).integral_prod_right.measurable
  refine Integrable.of_bound hM.aestronglyMeasurable (‖u‖*‖v‖) (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs,← rotationVolumeL2_norm K hK g v]
  exact abs_real_inner_le_norm _ _

def weakRotationVolumePair (K : TensorRotationGroup n → E →L[ℝ] E)
    (hMeas : Measurable (fun q : TensorRotationGroup n × E => K q.1 q.2)) (hK : ∀ g, Isometry (K g))
    (μ : Measure (TensorRotationGroup n)) [IsFiniteMeasure μ] :
    Lp E 2 (round n) →L[ℝ] Lp E 2 (round n) →L[ℝ] ℝ := by
  let B := LinearMap.mk₂ ℝ (fun (u v : Lp E 2 (round n)) =>
    ∫ g,⟪u,rotationVolumeL2 K g v⟫_ℝ ∂μ)
    (by
      intro u v z
      simp_rw [inner_add_left]
      exact integral_add (weakRotationIntegrand_integrable K hMeas hK μ u z)
        (weakRotationIntegrand_integrable K hMeas hK μ v z))
    (by
      intro a u v
      simp_rw [real_inner_smul_left,integral_const_mul]
      rfl)
    (by
      intro u v z
      simp_rw [map_add,inner_add_right]
      exact integral_add (weakRotationIntegrand_integrable K hMeas hK μ u v)
        (weakRotationIntegrand_integrable K hMeas hK μ u z))
    (by
      intro a u v
      simp_rw [map_smul,real_inner_smul_right,integral_const_mul]
      rfl)
  refine B.mkContinuous₂ (μ.real univ) fun u v => ?_
  change ‖∫ g,⟪u,rotationVolumeL2 K g v⟫_ℝ ∂μ‖ ≤ μ.real univ*‖u‖*‖v‖
  rw [mul_assoc,mul_comm (μ.real univ)]
  apply norm_integral_le_of_norm_le_const
  refine ae_of_all _ fun g => ?_
  rw [Real.norm_eq_abs,← rotationVolumeL2_norm K hK g v]
  exact abs_real_inner_le_norm _ _

theorem weakRotationVolumePair_eq (K : TensorRotationGroup n → E →L[ℝ] E)
    (hMeas : Measurable (fun q : TensorRotationGroup n × E => K q.1 q.2)) (hK : ∀ g, Isometry (K g))
    (μ : Measure (TensorRotationGroup n)) [IsFiniteMeasure μ]
    {u v : Amb n → E} {U V : Lp E 2 (round n)} (hu : U =ᵐ[round n] u) (hv : V =ᵐ[round n] v) :
    weakRotationVolumePair K hMeas hK μ U V =
      ∫ g,∫ x,⟪u x,K g (v ((g : End n) x))⟫_ℝ ∂round n ∂μ := by
  unfold weakRotationVolumePair
  change (∫ g,⟪U,rotationVolumeL2 K g V⟫_ℝ ∂μ) = _
  apply integral_congr_ae
  refine ae_of_all _ fun g => ?_
  change ⟪U,rotationVolumeL2 K g V⟫_ℝ = _
  rw [weakRotationIntegrand_eq]
  apply integral_congr_ae
  filter_upwards [hu,(measurePreserving_unitary_round g).quasiMeasurePreserving.ae_eq_comp hv] with x hx hy
  change V ((g : End n) x) = v ((g : End n) x) at hy
  rw [hx,hy]

end YauGap.Geometry
