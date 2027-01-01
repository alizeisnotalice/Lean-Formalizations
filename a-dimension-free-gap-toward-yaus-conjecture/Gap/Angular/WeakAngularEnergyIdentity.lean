module

public import Gap.Angular.WeakChargePotential

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Endpoint YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The true heat energy of the corrected angular tensor. -/
def weakChargeHeatEnergy (hn : 0 < n) (h : SmoothPair ρ A) (t : NNReal) (G : RoundL2 n) : ℝ :=
  let Z := weakChargeCorrected hn h G
  angularTensorPair (tensorHeatLaw n hn 0) Z Z -
    angularTensorPair (tensorHeatLaw n hn t) Z Z

theorem weakChargeHeatEnergy_continuous (hn : 0 < n) (h : SmoothPair ρ A) (t : NNReal) :
    Continuous (weakChargeHeatEnergy hn h t) :=
  (((angularTensorPair (tensorHeatLaw n hn 0)).continuous.comp
    (weakChargeCorrected_continuous hn h)).clm_apply (weakChargeCorrected_continuous hn h)).sub
  (((angularTensorPair (tensorHeatLaw n hn t)).continuous.comp
    (weakChargeCorrected_continuous hn h)).clm_apply (weakChargeCorrected_continuous hn h))

/-- Formula (A:12) extends without a smoothness assumption on a real charge.
All operators act on the same physical round-volume L² and second-order graph. -/
theorem weak_angular_energy_identity (hn : 0 < n) (h : SmoothPair ρ A) {t : ℝ} (ht : 0 < t)
    (G : RoundL2 n) :
    let F := weakChargeLoad h G
    let J := roundPrimitiveGraphMap hn ht.le F
    weakChargeAngular hn h (Real.toNNReal t) G =
      weakChargeAngular hn h 0 G + weakChargeHeatEnergy hn h (Real.toNNReal t) G -
        2 * weakChargeMixed h G J + ⟪F, roundHeatL2Primitive hn ht.le F⟫_ℝ -
          t * (lpMean (round n) F)^2 := by
  let T := Real.toNNReal t
  let F := weakChargeLoad h
  let J (G : RoundL2 n) := roundPrimitiveGraphMap hn ht.le (F G)
  let Y (G : RoundL2 n) := weakChargeAngular hn h 0 G + weakChargeHeatEnergy hn h T G -
    2 * weakChargeMixed h G (J G) + ⟪F G, roundHeatL2Primitive hn ht.le (F G)⟫_ℝ -
      t * (lpMean (round n) (F G))^2
  let S : Set (RoundL2 n) := {g | weakChargeAngular hn h T g = Y g}
  have hF := weakChargeLoad_continuous h
  have hJ : Continuous J := (roundPrimitiveGraphMap hn ht.le).continuous.comp hF
  have hMix : Continuous (fun G ↦ weakChargeMixed h G (J G)) :=
    hF.inner ((roundH2L A h.2.1.continuous).continuous.comp hJ)
  have hY : Continuous Y :=
    ((((weakChargeAngular_continuous hn h 0).add (weakChargeHeatEnergy_continuous hn h T)).sub
      (hMix.const_mul 2)).add (hF.inner ((roundHeatL2Primitive hn ht.le).continuous.comp hF))).sub
        (((lpMean (round n)).continuous.comp hF).pow 2 |>.const_mul t)
  have hS : IsClosed S := isClosed_eq (weakChargeAngular_continuous hn h T) hY
  let L (φ : Limit.SmoothSphereTests n) := smoothRoundH2 (round n) (round_support n) φ.val φ.property
  have hDense : DenseRange (fun φ ↦ roundH2Value (L φ)) :=
    (denseRange_roundH2Value hn).comp (smoothRoundH2_denseRange (round_support n))
      roundH2Value.continuous
  change G ∈ S
  apply closure_minimal _ hS (hDense G)
  rintro _ ⟨φ,rfl⟩
  let g := φ.val
  let U := roundH2Value (L φ)
  have hg : ContDiff ℝ ∞ g := φ.property
  have hU : U =ᵐ[round n] g := (memLp_roundSupport (round_support n) hg.continuous).coeFn_toLp
  obtain ⟨u,hu,hm,hD,hL⟩ := lemma63_angular_energy hn h hg
  let μ := ∫ y, g y ∂weighted ρ
  let j : Amb n → ℝ := fun x ↦ u x-scalarRotationHeat hn T u x+t*μ
  have hj : ContDiff ℝ ∞ j := (hu.sub (scalarRotationHeat_contDiff hn T hu)).add contDiff_const
  obtain ⟨hRep,hEq⟩ := hL t ht
  have hZ := weakChargeCorrected_smooth hn h hU hu hm hD
  have hCf := h.1.continuous.mul hg.continuous
  have hZc : Continuous (fun x ↦ hessS u x + normalChargeTensor ρ A g x) :=
    (contDiff_roundHess hu).continuous.add (hCf.smul (continuous_complement h.2.1.continuous))
  have hHE : weakChargeHeatEnergy hn h T U =
      chargeCorrectedPair hn 0 ρ A g u - chargeCorrectedPair hn T ρ A g u := by
    simp only [weakChargeHeatEnergy]
    rw [angularTensorPair_heat hn 0 hZc hZc hZ hZ,
      angularTensorPair_heat hn T hZc hZc hZ hZ]
    rfl
  have hMass : lpMean (round n) (F U) = μ := by
    rw [lpMean_ae_eq _ _ (weakCharge_representatives h hU).1]
    exact (weighted_integral_eq_mul h g).symm
  have hGraph : J U = smoothRoundH2 (round n) (round_support n) j hj :=
    weakChargePrimitive_smooth hn h hU hg.continuous ht.le hj hRep
  change weakChargeAngular hn h T U = Y U
  dsimp only [Y,F]
  rw [weakChargeAngular_continuous_charge hn h T hU hg.continuous,
    weakChargeAngular_continuous_charge hn h 0 hU hg.continuous,
    chargeAngularAt_zero hn h hg.continuous,hHE,hGraph,weakChargeMixed_smooth hn h hU hg hj,
    weakChargePrimitive_pair_smooth hn h hU hg.continuous ht.le hj hRep,show lpMean (round n) (weakChargeLoad h U) = μ from hMass]
  exact hEq

end YauGap.Geometry
