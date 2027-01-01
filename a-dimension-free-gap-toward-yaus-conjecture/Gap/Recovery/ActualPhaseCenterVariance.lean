module
public import Gap.Endpoint.StressCenterAngle
public import Gap.Core.Transfer.Borel
public import Gap.Recovery.ActualPhaseDefectCostFields

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat Mixed InnerProductSpace Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 3000000

/-- The actual transported conditional normal-line variance, at each
space/time point, for a jointly Borel true weighted center density. -/
def actualPhaseCenterVariance {n : ℕ} (hn : 0<n) (ρ : Amb n→ℝ) (A : Amb n→End n)
    (ε : ℝ) (W : ℝ→Amb n→ℝ) (z : ℝ×Amb n) : ℝ :=
  let w := ρ*W z.1
  let p := centerNormalMass hn (ε*z.1) w z.2
  let N := centerNormalMoment hn (ε*z.1) w (complement A) z.2
  p-‖N‖^2/p

theorem centerNormalMass_joint_measurable {n : ℕ} (hn : 0<n)
    {w : ℝ→Amb n→ℝ} (hw : Measurable (Function.uncurry w)) (ε : ℝ) :
    Measurable (fun z : ℝ×Amb n=>centerNormalMass hn (ε*z.1) (w z.1) z.2) := by
  let q (z : (ℝ×Amb n)×TensorRotationGroup n) := w z.1.1 ((z.2:End n) z.1.2)
  have hEnd : Continuous (fun z : (ℝ×Amb n)×TensorRotationGroup n=>(z.2:End n)) :=
    continuous_subtypeVal.comp continuous_snd
  have hArg := hEnd.clm_apply (continuous_snd.comp (continuous_fst (X:=ℝ×Amb n)))
  have hq : Measurable q := hw.comp ((measurable_fst.fst).prodMk hArg.measurable)
  exact (rotation_integral_measurable hn (measurable_fst.const_mul ε) hq.stronglyMeasurable).measurable

theorem centerNormalMoment_joint_measurable {n : ℕ} (hn : 0<n)
    {w : ℝ→Amb n→ℝ} (hw : Measurable (Function.uncurry w)) {B : Amb n→End n}
    (hB : Continuous B) (ε : ℝ) :
    Measurable (fun z : ℝ×Amb n=>centerNormalMoment hn (ε*z.1) (w z.1) B z.2) := by
  let q (z : (ℝ×Amb n)×TensorRotationGroup n) :=
    w z.1.1 ((z.2:End n) z.1.2) • Geometry.tensorCoordinates (rotateTensor z.2 B z.1.2)
  have hEnd : Continuous (fun z : (ℝ×Amb n)×TensorRotationGroup n=>(z.2:End n)) :=
    continuous_subtypeVal.comp continuous_snd
  have hArg := hEnd.clm_apply (continuous_snd.comp (continuous_fst (X:=ℝ×Amb n)))
  have hBrot : Continuous (fun z : (ℝ×Amb n)×TensorRotationGroup n=>rotateTensor z.2 B z.1.2) :=
    ((((ContinuousLinearMap.adjoint : End n≃ₗᵢ[ℝ] End n).continuous.comp hEnd).mul
      (hB.comp hArg)).mul hEnd)
  have hcTC : Continuous (Geometry.tensorCoordinates : End n→TensorCoordinates n) :=
    LinearMap.continuous_of_finiteDimensional _
  have hq : Measurable q := (hw.comp (measurable_fst.fst.prodMk hArg.measurable)).smul
    (hcTC.comp hBrot).measurable
  exact (rotation_integral_measurable hn (measurable_fst.const_mul ε) hq.stronglyMeasurable).measurable

theorem actualPhaseCenterVariance_measurable {n : ℕ} (hn : 0<n)
    {ρ : Amb n→ℝ} {A : Amb n→End n} (pair : SmoothPair ρ A)
    (ε : ℝ) {W : ℝ→Amb n→ℝ} (hW : Measurable (Function.uncurry W)) :
    Measurable (actualPhaseCenterVariance hn ρ A ε W) := by
  let w t := ρ*W t
  have hw : Measurable (Function.uncurry w) := (pair.1.continuous.measurable.comp measurable_snd).mul hW
  have hB : Continuous (complement A) := contDiff_proj.continuous.sub pair.2.1.continuous
  have hp := centerNormalMass_joint_measurable hn hw ε
  have hN := centerNormalMoment_joint_measurable hn hw hB ε
  exact hp.sub ((hN.norm.pow_const 2).div hp)

def actualPhaseExceptionalCenters {n : ℕ} (hn : 0<n) (ρ : Amb n→ℝ) (A : Amb n→End n)
    (ε η s : ℝ) (W : ℝ→Amb n→ℝ) : Set (ℝ×Amb n) :=
  {z|η*s/z.1<actualPhaseCenterVariance hn ρ A ε W z}

theorem actualPhaseExceptionalCenters_measurable {n : ℕ} (hn : 0<n)
    {ρ : Amb n→ℝ} {A : Amb n→End n} (pair : SmoothPair ρ A)
    (ε η s : ℝ) {W : ℝ→Amb n→ℝ} (hW : Measurable (Function.uncurry W)) :
    MeasurableSet (actualPhaseExceptionalCenters hn ρ A ε η s W) :=
  measurableSet_lt (measurable_const.div measurable_fst)
    (actualPhaseCenterVariance_measurable hn pair ε hW)

/-- Exact physical bad-center area cost with the original ηs/t
threshold. M13's true angular quantity is the right side, not a
pointwise replacement or an abstract variance. -/
theorem actual_phase_exceptional_center_cost {n : ℕ} (hn : 0<n)
    {ρ : Amb n→ℝ} {A : Amb n→End n} (pair : SmoothPair ρ A)
    {ε η s t : ℝ} (hε : 0<ε) (hη : 0<η) (hs : 0<s) (ht : 0<t)
    {W : ℝ→Amb n→ℝ} (hW : Measurable (Function.uncurry W))
    {M : ℝ} (hWB : ∀ x,‖x‖=Real.sqrt n→|W t x|≤M)
    (hW₀ : ∀ x,‖x‖=Real.sqrt n→0≤W t x) :
    (s/t^2)*(round n).real (exceptionalSection (actualPhaseExceptionalCenters hn ρ A ε η s W) t)≤
      RoundNormal.angularI n hn ρ A (2*(ε*t)) ((W t)∘radial n) ((W t)∘radial n)/(η^2*s) := by
  have hM := stress_exceptional_projection_center_angularI hn pair (mul_pos hε ht)
    (show 0<η*s/t by positivity) (hW.comp (measurable_const.prodMk measurable_id)) hWB hW₀
  change (round n).real (exceptionalSection (actualPhaseExceptionalCenters hn ρ A ε η s W) t)≤
    RoundNormal.angularI n hn ρ A (2*(ε*t)) ((W t)∘radial n) ((W t)∘radial n)/(η*s/t)^2 at hM
  refine (mul_le_mul_of_nonneg_left hM (div_nonneg hs.le (sq_nonneg _))).trans_eq ?_
  field_simp [hη.ne',hs.ne',ht.ne']

end YauGap.Recovery
