module
public import Gap.Endpoint.ProjectionDual
public import Gap.Core.RankOne.Integrated
public import Gap.Selection.PotentialPairing

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff Topology
set_option maxHeartbeats 2000000
variable {n : ℕ}

theorem phase_roundFieldCost_eq_hOne {t : ℝ} (ht : 0<t) {Y : Amb n→Amb n}
    (hY : ContDiff ℝ ∞ Y) : roundFieldCost n t Y=RankOne.hOne t Y^2 := by
  rw [RankOne.hOne_sq ht]
  unfold roundFieldCost
  have hMass : Integrable (fun x=>‖Y x‖^2) (round n) := round_integrable_of_continuous (hY.continuous.norm.pow 2)
  rw [integral_add (hMass.const_mul t⁻¹) (round_integrable_of_continuous (RankOne.cont_hsSq hY)),integral_const_mul]
  ring

theorem phase_covD_smul (c : ℝ) {Y : Amb n→Amb n} (hY : ContDiff ℝ ∞ Y) (x : Amb n) :
    covD (c • Y) x=c • covD Y x := by
  unfold covD
  have hh : DifferentiableAt ℝ Y x := hY.differentiable (by simp) x
  change (proj x).comp ((fderiv ℝ (c • Y) x).comp (proj x))=_
  rw [show fderiv ℝ (c • Y) x=c • fderiv ℝ Y x from fderiv_const_smul hh c]
  ext1 v
  change (proj x) (c • (fderiv ℝ Y x) ((proj x) v))=c • (proj x) ((fderiv ℝ Y x) ((proj x) v))
  exact map_smul _ _ _

theorem phase_roundFieldCost_smul {t : ℝ} {Y : Amb n→Amb n} (hY : ContDiff ℝ ∞ Y)
    (c : ℝ) : roundFieldCost n t (c • Y)=c^2*roundFieldCost n t Y := by
  unfold roundFieldCost
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by
    change t⁻¹*‖(c • Y) x‖^2+hsSq (covD (c • Y) x)=_
    rw [phase_covD_smul c hY,hsSq,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    change t⁻¹*‖c • Y x‖^2+c^2*‖Geometry.tensorCoordinates (covD Y x)‖^2=_
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    unfold hsSq
    ring

/-- The actual first projected dual norm bounds every smooth tangent
test, not only the unit ball used to define it. Boundedness of the
supremum follows from the actual physical volume L² norm. -/
theorem phase_roundTangentDualNorm_dualBound {t : ℝ} (ht : 0<t)
    {X : Amb n→Amb n} (hX : MemLp X 2 (round n)) :
    RankOne.DualBound t X (roundTangentDualNorm n t X) := by
  have hXI := hX.integrable_norm_pow (p:=2) (by decide)
  let Z := Real.sqrt (∫ x,‖X x‖^2 ∂round n)
  let S : Set ℝ := {v | ∃ Y : Amb n→Amb n,ContDiff ℝ ∞ Y∧
    (∀ x,‖x‖=Real.sqrt n→⟪Y x,x⟫_ℝ=0)∧roundFieldCost n t Y≤1∧
    v=|∫ x,⟪X x,Y x⟫_ℝ ∂round n|}
  have hMass (Y : Amb n→Amb n) (hY : ContDiff ℝ ∞ Y) :
      (∫ x,‖Y x‖^2 ∂round n)≤t*roundFieldCost n t Y := by
    have hYD : 0≤(∫ x,hsSq (covD Y x) ∂round n) := integral_nonneg (fun x=>sq_nonneg ‖Geometry.tensorCoordinates (covD Y x)‖)
    rw [phase_roundFieldCost_eq_hOne ht hY,RankOne.hOne_sq ht]
    rw [mul_add,← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]
    exact le_add_of_nonneg_left (mul_nonneg ht.le hYD)
  have hBdd : BddAbove S := by
    refine ⟨Z*Real.sqrt t,?_⟩
    intro v hv
    obtain ⟨Y,hY,hTan,hCost,rfl⟩ := hv
    have hYI := round_integrable_of_continuous (hY.continuous.norm.pow 2)
    exact (integral_inner_abs_le_norm_factors hXI hYI).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((hMass Y hY).trans
        (mul_le_of_le_one_right ht.le hCost))) (Real.sqrt_nonneg _))
  intro Y hY hTan
  let H := RankOne.hOne t Y
  have hH : 0≤H := Real.sqrt_nonneg _
  have hM := hMass Y hY
  rw [phase_roundFieldCost_eq_hOne ht hY] at hM
  by_cases h : H=0
  · have hz : (∫ x,‖Y x‖^2 ∂round n)=0 := by
      have hb : (∫ x,‖Y x‖^2 ∂round n)≤t*H^2 := hM
      rw [h,zero_pow (by decide),mul_zero] at hb
      exact le_antisymm hb (integral_nonneg fun x=>sq_nonneg _)
    change |roundVectorPair n X Y|≤_ * H
    rw [h,mul_zero]
    have hYI := round_integrable_of_continuous (hY.continuous.norm.pow 2)
    exact (integral_inner_abs_le_norm_factors hXI hYI).trans_eq (by rw [hz,Real.sqrt_zero,mul_zero])
  · let U := H⁻¹ • Y
    have hU : ContDiff ℝ ∞ U := by
      change ContDiff ℝ ∞ (fun x=>H⁻¹ • Y x)
      exact hY.const_smul _
    have hUT (x : Amb n) (hx : ‖x‖=Real.sqrt n) : ⟪U x,x⟫_ℝ=0 := by
      change ⟪H⁻¹ • Y x,x⟫_ℝ=0
      rw [real_inner_smul_left,hTan x hx,mul_zero]
    have hCost : roundFieldCost n t U≤1 := by
      unfold U
      rw [phase_roundFieldCost_smul hY,phase_roundFieldCost_eq_hOne ht hY]
      change H⁻¹^2*H^2≤1
      rw [← mul_pow,inv_mul_cancel₀ h,one_pow]
    have hIn : |∫ x,⟪X x,U x⟫_ℝ ∂round n|∈S := ⟨U,hU,hUT,hCost,rfl⟩
    have hSup := le_csSup hBdd hIn
    change _≤roundTangentDualNorm n t X at hSup
    have hScale (x : Amb n) : ⟪X x,U x⟫_ℝ=H⁻¹*⟪X x,Y x⟫_ℝ := by
      unfold U
      rw [Pi.smul_apply,real_inner_smul_right]
    simp_rw [hScale] at hSup
    rw [integral_const_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr hH)] at hSup
    change |∫ x,⟪X x,Y x⟫_ℝ ∂round n|≤_ * H
    exact (inv_mul_le_iff₀ (lt_of_le_of_ne hH (Ne.symm h))).mp hSup |>.trans_eq (mul_comm _ _)

end YauGap.Recovery
