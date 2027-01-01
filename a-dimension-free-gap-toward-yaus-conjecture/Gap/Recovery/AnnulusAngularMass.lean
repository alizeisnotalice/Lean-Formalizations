module

public import Gap.Recovery.AnnulusProductBudget
public import Gap.Recovery.AnnulusNormalBudget

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint Transfer Metric InnerProductSpace TensorProduct
open scoped ENNReal ContDiff Interval InnerProductSpace TensorProduct

variable {n : ℕ}

theorem rotationBivectorAngle_bounds (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (a : UnitRound n × TensorRotationGroup n) :
    0 ≤ RoundNormal.rotationBivectorAngle n hn A a ∧ RoundNormal.rotationBivectorAngle n hn A a ≤ 1 := by
  obtain ⟨p,ν,_,hν,hp,hMass,hMom⟩ := smoothPair_normal_sampling_unitSphere hn h
  let L := roundRotationHeatLaw n hn
  rcases a with ⟨x,g⟩
  have he : RoundNormal.rotationBivectorAngle n hn A (x,g) = RoundNormal.exteriorAngle L p ν hν (x,g) := by
    unfold RoundNormal.rotationBivectorAngle
    dsimp only
    rw [bivectorTensor_of_normalLaw _ _ _ (p x) (ν x) (hMom x),
      bivectorTensor_of_normalLaw _ _ _ (p (L.roundRotation g x))
        (ν (L.roundRotation g x)) (hMom (L.roundRotation g x))]
    exact (RoundNormal.exteriorAngle_pairing L p ν hν hMass x g).symm
  rw [he]
  exact RoundNormal.exteriorAngle_bounds L p ν hν hp hMass _

def annulusExteriorRowMass (hn : 0 < n) (ρ V : Amb n → ℝ) (A : Amb n → End n)
    (l : ℝ) (x : UnitRound n) : ℝ :=
  ∫ t in l/2..l, annulusRotationRow hn (ρ*V) (RoundNormal.rotationBivectorAngle n hn A) t x

theorem annulusExteriorRowMass_continuous (hn : 0 < n) {ρ V : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (hV : Continuous V) {l : ℝ} (hl : 0 < l) :
    Continuous (annulusExteriorRowMass hn ρ V A l) := by
  let time := volume.restrict (Ioc (l/2) l)
  let _ : IsFiniteMeasure time := Real.isFiniteMeasure_restrict_Ioc _ _
  let a := RoundNormal.rotationBivectorAngle n hn A
  have hTime : Smoothing.CompactParam time (fun t => t) :=
    ⟨aestronglyMeasurable_id,Icc (l/2) l,isCompact_Icc,
      (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht⟩
  have hc := annulusRotationRow_joint_continuous hn (h.1.continuous.mul hV)
    (rotationBivectorAngle_continuous hn h)
  unfold annulusExteriorRowMass
  simp only [intervalIntegral.integral_of_le (show l/2 ≤ l by linarith)]
  exact hTime.continuous_integral (hc.comp continuous_swap)

theorem annulusExteriorRowMass_bounds (hn : 0 < n) {ρ V : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (hV : ContDiff ℝ ∞ V)
    (hV₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x) {l : ℝ} (hl : 0 < l) {B : ℝ}
    (hJ : ∀ x : RoundSupport n, Endpoint.roundHeatPrimitive n l (ρ*V) x.1 ≤ B)
    (x : UnitRound n) :
    0 ≤ annulusExteriorRowMass hn ρ V A l x ∧ annulusExteriorRowMass hn ρ V A l x ≤ B := by
  let f := ρ*V
  let a := RoundNormal.rotationBivectorAngle n hn A
  let H := fun t => annulusRotationRow hn f a t x
  let x₀ : RoundSupport n := ⟨radial n x,norm_radial x⟩
  let g := fun t => heatApply (Heat.kernel n) t f x₀.1
  have hF : ContDiff ℝ ∞ f := h.1.mul hV
  have hF₀ (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : 0 ≤ f y :=
    mul_nonneg (h.2.2.2 y hy).1.le (hV₀ y hy)
  have hB (t : ℝ) (ht : 0 < t) : 0 ≤ H t ∧ H t ≤ g t := by
    let μ := tensorHeatLaw n hn t.toNNReal
    let _ : IsProbabilityMeasure μ := tensorHeatLaw_probability hn t.toNNReal
    let _ : IsFiniteMeasureOnCompacts μ :=
      ⟨fun s _ => (measure_mono (μ := μ) (subset_univ s)).trans_lt (by rw [measure_univ]; exact ENNReal.one_lt_top)⟩
    let R := fun q : TensorRotationGroup n => f ((q : End n) x₀.1)
    have hR : Continuous R := hF.continuous.comp (continuous_subtypeVal.clm_apply continuous_const)
    have hr : Continuous (fun q : TensorRotationGroup n => R q * a (x,q)) :=
      hR.mul ((rotationBivectorAngle_continuous hn h).comp (continuous_const.prodMk continuous_id))
    have hR₀ (q : TensorRotationGroup n) : 0 ≤ R q := hF₀ _ ((Unitary.norm_map q x₀.1).trans x₀.property)
    have hi := integral_mono
      (hr.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _))
      (hR.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _))
      (fun q => mul_le_of_le_one_right (hR₀ q) (rotationBivectorAngle_bounds hn h (x,q)).2)
    refine ⟨integral_nonneg (fun q => mul_nonneg (hR₀ q) (rotationBivectorAngle_bounds hn h (x,q)).1),?_⟩
    exact hi.trans_eq (scalarRotationHeat_eq_heatApply hn ht hF.continuous x₀.property)
  have hH : Continuous H := (annulusRotationRow_joint_continuous hn hF.continuous
    (rotationBivectorAngle_continuous hn h)).comp (continuous_id.prodMk continuous_const)
  have hg : ContinuousOn g (Ici 0) := roundHeat_fixed_point_continuousOn hn hF x₀.property
  have ha : 0 < l/2 := half_pos hl
  have hab : l/2 ≤ l := by linarith
  change 0 ≤ (∫ t in l/2..l,H t) ∧ (∫ t in l/2..l,H t) ≤ B
  refine ⟨intervalIntegral.integral_nonneg hab (fun t ht => (hB t (ha.trans_le ht.1)).1),?_⟩
  have hI₁ := (hg.mono (show Icc 0 (l/2) ⊆ Ici 0 from Icc_subset_Ici_self)).intervalIntegrable_of_Icc (μ := volume) ha.le
  have hI₂ := (hg.mono (show Icc (l/2) l ⊆ Ici 0 from fun _ ht => ha.le.trans ht.1)).intervalIntegrable_of_Icc (μ := volume) hab
  have hB' := intervalIntegral.integral_mono_on hab (hH.intervalIntegrable _ _) hI₂
    (fun t ht => (hB t (ha.trans_le ht.1)).2)
  have h₀ := intervalIntegral.integral_nonneg (μ := volume) ha.le
    (fun t ht => round_heatKernel_apply_nonneg (actual_heat_kernel hn) hF₀ ht.1 x₀.property)
  have he := intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂
  have hJ₀ := hJ x₀
  change (∫ t in 0..l,g t) ≤ B at hJ₀
  exact hB'.trans (by linarith only [h₀,he,hJ₀])

theorem annulusExteriorRowMass_integral (hn : 0 < n) {ρ V : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (hV : Continuous V) {l : ℝ} (hl : 0 < l) :
    (∫ x, (ρ*V) (radial n x)*annulusExteriorRowMass hn ρ V A l x
      ∂Rotation.sphericalProbability (Amb n)) =
      ∫ t in l/2..l,RoundNormal.angularIHat n hn ρ A t (V ∘ radial n) (V ∘ radial n) := by
  let L := roundRotationHeatLaw n hn
  let a := RoundNormal.rotationBivectorAngle n hn A
  let f := ρ*V
  have hf : Continuous f := h.1.continuous.mul hV
  have ha : Continuous a := rotationBivectorAngle_continuous hn h
  unfold annulusExteriorRowMass RoundNormal.angularIHat
  rw [← (annulus_pair_time_swap hn hf ha hl).1]
  apply intervalIntegral.integral_congr
  intro t _
  exact (annulus_pair_disintegrate hn h hV ha t).symm

end YauGap.Recovery
