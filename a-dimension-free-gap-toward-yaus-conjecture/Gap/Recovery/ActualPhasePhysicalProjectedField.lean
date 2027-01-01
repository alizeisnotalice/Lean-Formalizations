module
public import Gap.Recovery.ActualPhasePhysicalCenterLaw
public import Gap.Moving.MovingScoreMeasurable

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff Topology
set_option maxHeartbeats 2000000
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

theorem phaseTensorProduct_continuous :
    Continuous (fun z : Amb n×TensorCoordinates n=>phaseTensorProduct z.1 z.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (n+2)×Fin (n+2)×Fin (n+2)=>ℝ)).comp
  apply continuous_pi
  intro i
  exact ((PiLp.continuous_apply 2 (fun _ : Fin (n+2)=>ℝ) i.1).comp continuous_fst).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin (n+2)×Fin (n+2)=>ℝ) i.2).comp continuous_snd)

/-- True Borel projected rank-three field with the same single physical
normal sampling at every row and time. Away from the sphere it is zero;
all physical pairings stay on the sphere. -/
def phasePhysicalProjectedField (N : PhaseNormalSampling A) (d : Amb n→Amb n) (x : Amb n) : RankThree n :=
  if hx : ‖x‖=Real.sqrt n then
    phaseProjectedTensor (N.prob ⟨x,hx⟩) (N.normal ⟨x,hx⟩) (d x)
  else 0

theorem phasePhysicalProjectedField_measurable (N : PhaseNormalSampling A)
    {d : Amb n→Amb n} (hd : Measurable d) : Measurable (phasePhysicalProjectedField N d) := by
  let S : Set (Amb n) := {x|‖x‖=Real.sqrt n}
  have hS : MeasurableSet S := measurableSet_eq_fun continuous_norm.measurable measurable_const
  let F (x : S) := phaseProjectedTensor (N.prob x) (N.normal x) (d x.val)
  have hTc : Continuous (Geometry.tensorCoordinates : End n→TensorCoordinates n) :=
    LinearMap.continuous_of_finiteDimensional _
  have hRank : Continuous (fun z : Amb n=>rankOne ℝ z z) := by
    change Continuous (fun z : Amb n=>(innerSL ℝ z).smulRight z)
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Amb n) (Amb n)).continuous.comp
      (innerSL ℝ : Amb n→L[ℝ] Amb n→L[ℝ] ℝ).continuous).clm_apply continuous_id
  have hF : Measurable F := by
    unfold F phaseProjectedTensor
    apply Finset.measurable_fun_sum
    intro i hi
    have hV := lineComplement_eval_continuous.measurable.comp
      (((N.meas i).2).prodMk (hd.comp measurable_subtypeVal))
    have hJ := (hTc.comp hRank).measurable.comp (N.meas i).2
    exact (N.meas i).1.smul (phaseTensorProduct_continuous.measurable.comp (hV.prodMk hJ))
  exact hF.dite measurable_const hS

theorem phasePhysicalProjectedField_normSq (N : PhaseNormalSampling A)
    {d : Amb n→Amb n} {x : Amb n} (hx : ‖x‖=Real.sqrt n) (hd : ⟪d x,x⟫_ℝ=0) :
    ‖phasePhysicalProjectedField N d x‖^2≤⟪A x (d x),d x⟫_ℝ := by
  let a : PhaseSphere n := ⟨x,hx⟩
  rw [phasePhysicalProjectedField,dif_pos hx]
  exact phaseProjectedTensor_normSq (N.rep a).1 (N.rep a).2.1
    (fun i=>(N.rep a).2.2.1 i |>.1) hd (N.rep a).2.2.2

/-- The literal projected source rho*m times the sampled full tensor
is square-integrable for the actual bounded multiplier and smooth
derivative. -/
def phaseProjectedCharge (ρ : Amb n→ℝ) (N : PhaseNormalSampling A)
    (m : Amb n→ℝ) (d : Amb n→Amb n) : Amb n→RankThree n :=
  fun x=>(ρ x*m x) • phasePhysicalProjectedField N d x

theorem phaseProjectedCharge_measurable (h : SmoothPair ρ A) (N : PhaseNormalSampling A)
    {m : Amb n→ℝ} (hm : Measurable m) {d : Amb n→Amb n} (hd : Measurable d) :
    Measurable (phaseProjectedCharge ρ N m d) :=
  (h.1.continuous.measurable.mul hm).smul (phasePhysicalProjectedField_measurable N hd)

theorem phaseProjectedCharge_normSq (h : SmoothPair ρ A) (N : PhaseNormalSampling A)
    {m : Amb n→ℝ} {d : Amb n→Amb n} {x : Amb n}
    (hx : ‖x‖=Real.sqrt n) (hd : ⟪d x,x⟫_ℝ=0) :
    ‖phaseProjectedCharge ρ N m d x‖^2≤(ρ x*m x)^2*⟪A x (d x),d x⟫_ℝ := by
  unfold phaseProjectedCharge
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_left (phasePhysicalProjectedField_normSq N hx hd) (sq_nonneg _)

end YauGap.Recovery
