module
public import Gap.Recovery.ActualPhaseProjectedRotation

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff Topology
set_option maxHeartbeats 3500000
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

theorem phaseCenterSamplePoint_measurable (x : PhaseSphere n) :
    Measurable (phaseCenterSamplePoint x) :=
  ((continuous_subtypeVal.clm_apply continuous_const :
    Continuous (fun g : RoundRotationGroup n=>(g:End n) x.val))).measurable.subtype_mk

theorem phaseCenterSampleNormal_measurable (N : PhaseNormalSampling A) (x : PhaseSphere n) :
    Measurable (phaseCenterSampleNormal N x) := by
  have hInv : Measurable (fun g : RoundRotationGroup n=>((g⁻¹ : RoundRotationGroup n):End n)) :=
    measurable_subtypeVal.comp (continuous_round_rotation_inv (n:=n)).measurable
  apply measurable_from_prod_countable_left
  intro i
  exact (continuous_fst.clm_apply continuous_snd :
    Continuous (fun q : End n×Amb n=>q.1 q.2)).measurable.comp
      (hInv.prodMk ((N.meas i).2.comp (phaseCenterSamplePoint_measurable x)))

theorem phaseCenterSampleWeight_measurable (N : PhaseNormalSampling A)
    {w : Amb n→ℝ} (hw : Measurable w) (x : PhaseSphere n) :
    Measurable (phaseCenterSampleWeight N w x) := by
  apply measurable_from_prod_countable_left
  intro i
  have hy := phaseCenterSamplePoint_measurable x
  exact (hw.comp (measurable_subtypeVal.comp hy)).mul ((N.meas i).1.comp hy)

theorem phaseCenterSampleProjector_measurable (N : PhaseNormalSampling A) (x : PhaseSphere n) :
    Measurable (phaseCenterSampleProjector N x) := by
  have hRank : Continuous (fun v : Amb n=>rankOne ℝ v v) := by
    change Continuous (fun v : Amb n=>(innerSL ℝ v).smulRight v)
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Amb n) (Amb n)).continuous.comp
       (innerSL ℝ : Amb n→L[ℝ] Amb n→L[ℝ] ℝ).continuous).clm_apply continuous_id
  exact ((LinearMap.continuous_of_finiteDimensional
    (Geometry.tensorCoordinates : End n→ₗ[ℝ] TensorCoordinates n)).comp hRank).measurable.comp
      (phaseCenterSampleNormal_measurable N x)

theorem phaseCenterSampleNormal_unit (N : PhaseNormalSampling A) (x : PhaseSphere n)
    (z : RoundRotationGroup n×Fin (n+2)) : ‖phaseCenterSampleNormal N x z‖=1 := by
  unfold phaseCenterSampleNormal
  rw [Unitary.norm_map]
  exact (N.rep (phaseCenterSamplePoint x z.1)).2.2.1 z.2 |>.1

theorem phaseCenterSampleProjector_unit (N : PhaseNormalSampling A) (x : PhaseSphere n)
    (z : RoundRotationGroup n×Fin (n+2)) : ‖phaseCenterSampleProjector N x z‖=1 := by
  let v := phaseCenterSampleNormal N x z
  change ‖Geometry.tensorCoordinates (rankOne ℝ v v)‖=1
  have h := rank_one_hs_sq v v
  change ‖Geometry.tensorCoordinates (rankOne ℝ v v)‖^2=‖v‖^2*‖v‖^2 at h
  rw [phaseCenterSampleNormal_unit] at h
  nlinarith only [norm_nonneg (Geometry.tensorCoordinates (rankOne ℝ v v)),h]

/-- Actual transported first derivative for the center law of rho*G,
including the reciprocal restricted weight which is bounded on the
original multiplier support. -/
def phaseCenterProjectedDerivative (N : PhaseNormalSampling A) (x : PhaseSphere n)
    (m G : Amb n→ℝ) (d : Amb n→Amb n) (z : RoundRotationGroup n×Fin (n+2)) : Amb n :=
  (m (phaseCenterSamplePoint x z.1).val/G (phaseCenterSamplePoint x z.1).val) •
    lineComplement (phaseCenterSampleNormal N x z)
      (((z.1⁻¹ : RoundRotationGroup n):End n) (d (phaseCenterSamplePoint x z.1).val))

theorem phaseCenterProjectedDerivative_measurable (N : PhaseNormalSampling A) (x : PhaseSphere n)
    {m G : Amb n→ℝ} (hm : Measurable m) (hG : Measurable G)
    {d : Amb n→Amb n} (hd : Measurable d) :
    Measurable (phaseCenterProjectedDerivative N x m G d) := by
  have hY : Measurable (fun z : RoundRotationGroup n×Fin (n+2)=>(phaseCenterSamplePoint x z.1).val) :=
    measurable_subtypeVal.comp ((phaseCenterSamplePoint_measurable x).comp measurable_fst)
  have hInv : Measurable (fun z : RoundRotationGroup n×Fin (n+2)=>((z.1⁻¹ : RoundRotationGroup n):End n)) :=
    (measurable_subtypeVal.comp (continuous_round_rotation_inv (n:=n)).measurable).comp measurable_fst
  have hV := (continuous_fst.clm_apply continuous_snd :
    Continuous (fun q : End n×Amb n=>q.1 q.2)).measurable.comp (hInv.prodMk (hd.comp hY))
  have hProj := lineComplement_eval_continuous.measurable.comp
    ((phaseCenterSampleNormal_measurable N x).prodMk hV)
  exact ((hm.comp hY).div (hG.comp hY)).smul hProj

theorem phase_lineComplement_norm_le {u v : Amb n} (hv : ‖v‖=1) :
    ‖lineComplement v u‖≤‖u‖ := by
  have h : ‖lineComplement v u‖^2=‖u‖^2-⟪v,u⟫_ℝ^2 := by
    rw [lineComplement_apply,norm_sub_sq_real,real_inner_smul_right,norm_smul,hv,
      Real.norm_eq_abs,mul_one,sq_abs,real_inner_comm u v]
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [h]
  exact sub_le_self _ (sq_nonneg _)

theorem phaseCenterProjectedDerivative_bound (N : PhaseNormalSampling A) (x : PhaseSphere n)
    {m G : Amb n→ℝ} {d : Amb n→Amb n} {M B : ℝ} (hM : 0≤M)
    (hratio : ∀ y,‖y‖=Real.sqrt n→|m y/G y|≤M)
    (hd : ∀ y,‖y‖=Real.sqrt n→‖d y‖≤B)
    (z : RoundRotationGroup n×Fin (n+2)) :
    ‖phaseCenterProjectedDerivative N x m G d z‖≤M*B := by
  let y := phaseCenterSamplePoint x z.1
  unfold phaseCenterProjectedDerivative
  rw [norm_smul,Real.norm_eq_abs]
  refine mul_le_mul (hratio _ y.property) ?_ (norm_nonneg _) hM
  exact (phase_lineComplement_norm_le (phaseCenterSampleNormal_unit N x z)).trans
    (by rw [Unitary.norm_map];exact hd _ y.property)

theorem phaseCenterProjectedDerivative_memLp (N : PhaseNormalSampling A) (x : PhaseSphere n)
    {m G : Amb n→ℝ} (hm : Measurable m) (hG : Measurable G)
    {d : Amb n→Amb n} (hd : Measurable d)
    {M B : ℝ} (hM : 0≤M)
    (hratio : ∀ y,‖y‖=Real.sqrt n→|m y/G y|≤M)
    (hDb : ∀ y,‖y‖=Real.sqrt n→‖d y‖≤B)
    {hn : 0<n} {t : ℝ} (C : PhasePhysicalCenterLaw hn t N (ρ*G) x) :
    MemLp (phaseCenterProjectedDerivative N x m G d) 2 C.center.law := by
  let _ : IsFiniteMeasure C.center.law := C.center.finite
  exact MemLp.of_bound (phaseCenterProjectedDerivative_measurable N x hm hG hd).aestronglyMeasurable
    (M*B) (ae_of_all _ (phaseCenterProjectedDerivative_bound N x hM hratio hDb))

end YauGap.Recovery
