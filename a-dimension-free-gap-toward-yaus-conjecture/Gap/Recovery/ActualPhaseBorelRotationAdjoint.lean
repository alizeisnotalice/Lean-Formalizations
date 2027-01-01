module
public import Gap.Geometry.RankThreeHeatAdjoint
public import Gap.Geometry.WeakAngularRotationActions

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff Topology
set_option maxHeartbeats 2500000
variable {n : ℕ}

theorem phase_rotateRankThree_borel {Z : Amb n→RankThree n} (hZ : Measurable Z) :
    Measurable (fun z : Amb n×TensorRotationGroup n=>rotateRankThree z.2 Z z.1) := by
  have hG : Continuous (fun z : Amb n×TensorRotationGroup n=>(z.2:End n)) :=
    continuous_subtypeVal.comp continuous_snd
  have hArg : Continuous (fun z : Amb n×TensorRotationGroup n=>(z.2:End n) z.1) :=
    hG.clm_apply continuous_fst
  have hY' : Measurable (fun z : Amb n×TensorRotationGroup n=>Z ((z.2:End n) z.1)) :=
    hZ.comp hArg.measurable
  let j (z : Amb n×TensorRotationGroup n) : End n×RankThree n :=
    (z.2,Z ((z.2:End n) z.1))
  have hj : Measurable j := hG.measurable.prodMk hY'
  change Measurable ((fun q : End n×RankThree n=>rankThreePullback q.1 q.2) ∘ j)
  exact (rankThreePullback_joint_contDiff n).continuous.measurable.comp hj

theorem phase_rotateRankThree_bound {Z : Amb n→RankThree n} {M : ℝ}
    (hZ : ∀ x,‖x‖=Real.sqrt n→‖Z x‖≤M) {x : Amb n} (hx : ‖x‖=Real.sqrt n) (g : TensorRotationGroup n) :
    ‖rotateRankThree g Z x‖≤M := by
  unfold rotateRankThree
  rw [rankThreePullback_norm g]
  exact hZ _ (by rwa [Unitary.norm_map])

/-- Genuine rotation Fubini for arbitrary bounded Borel tensor
sources and tests on the original sphere, including the actual
sampled projected P25 source. -/
theorem phase_roundRankThreePair_heat_expand_borel (hn : 0<n) (t : NNReal)
    {Y Z : Amb n→RankThree n} (hY : Measurable Y) (hZ : Measurable Z)
    {M N : ℝ} (hM : 0≤M) (hN : 0≤N)
    (hYb : ∀ x,‖x‖=Real.sqrt n→‖Y x‖≤M) (hZb : ∀ x,‖x‖=Real.sqrt n→‖Z x‖≤N) :
    roundRankThreePair n Y (rankThreeRotationHeat hn t Z)=
      ∫ g,roundRankThreePair n Y (rotateRankThree g Z) ∂tensorHeatLaw n hn t := by
  let μ := tensorHeatLaw n hn t
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn t
  let : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let : SFinite μ := inferInstance
  let F : Amb n×TensorRotationGroup n→ℝ := fun z=>⟪Y z.1,rotateRankThree z.2 Z z.1⟫_ℝ
  have hP : Measurable (fun z : Amb n×TensorRotationGroup n=>(Y z.1,rotateRankThree z.2 Z z.1)) :=
    (hY.comp measurable_fst).prodMk (phase_rotateRankThree_borel hZ)
  have hInner : Continuous (fun z : RankThree n×RankThree n=>⟪z.1,z.2⟫_ℝ) := continuous_fst.inner continuous_snd
  have hF : Measurable F := hInner.measurable.comp hP
  let : IsFiniteMeasure ((round n).prod μ) := inferInstance
  have hi : Integrable F ((round n).prod μ) := by
    apply Integrable.of_bound hF.aestronglyMeasurable (M*N)
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (round_support n)] with z hz
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hYb _ hz)
      (phase_rotateRankThree_bound hZb hz z.2) (norm_nonneg _) hM)
  change _=∫ g,∫ x,F (x,g) ∂round n ∂μ
  rw [← integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  let L := innerSL ℝ (Y x)
  change L (∫ g,rotateRankThree g Z x ∂μ)=∫ g,L (rotateRankThree g Z x) ∂μ
  have hZx : Measurable (fun g : TensorRotationGroup n=>rotateRankThree g Z x) :=
    Measurable.of_uncurry_left (f:=fun (x : Amb n) (g : TensorRotationGroup n)=>rotateRankThree g Z x) (phase_rotateRankThree_borel hZ)
  exact (L.integral_comp_comm (Integrable.of_bound hZx.aestronglyMeasurable N
    (ae_of_all _ fun g=>phase_rotateRankThree_bound hZb hx g))).symm

theorem phase_roundRankThreePair_heat_selfAdjoint_borel (hn : 0<n) (t : NNReal)
    {Y Z : Amb n→RankThree n} (hY : Measurable Y) (hZ : Measurable Z)
    {M N : ℝ} (hM : 0≤M) (hN : 0≤N)
    (hYb : ∀ x,‖x‖=Real.sqrt n→‖Y x‖≤M) (hZb : ∀ x,‖x‖=Real.sqrt n→‖Z x‖≤N) :
    roundRankThreePair n Y (rankThreeRotationHeat hn t Z)=
      roundRankThreePair n (rankThreeRotationHeat hn t Y) Z := by
  rw [phase_roundRankThreePair_heat_expand_borel hn t hY hZ hM hN hYb hZb,
    roundRankThreePair_comm (rankThreeRotationHeat hn t Y) Z,
    phase_roundRankThreePair_heat_expand_borel hn t hZ hY hN hM hZb hYb]
  have hIm : Measurable (fun g : TensorRotationGroup n=>g⁻¹) := by
    have hc : Continuous (fun g : TensorRotationGroup n=>((g⁻¹ : TensorRotationGroup n):End n)) :=
      (ContinuousLinearMap.adjoint : End n≃ₗᵢ[ℝ] End n).continuous.comp continuous_subtypeVal
    exact (continuous_induced_rng.mpr hc).measurable
  let I : TensorRotationGroup n≃ᵐ TensorRotationGroup n := ⟨Equiv.inv _,hIm,hIm⟩
  have hInv : MeasurePreserving I (tensorHeatLaw n hn t) (tensorHeatLaw n hn t) :=
    ⟨I.measurable,rotationHeatProbability_map_inv _ _ _⟩
  let k := fun g : TensorRotationGroup n=>roundRankThreePair n Z (rotateRankThree g Y)
  change _=∫ g,k g ∂tensorHeatLaw n hn t
  rw [← hInv.integral_comp' k]
  apply integral_congr_ae
  exact ae_of_all _ fun g=>(roundRankThreePair_rotate g).trans (roundRankThreePair_comm _ _)

end YauGap.Recovery
