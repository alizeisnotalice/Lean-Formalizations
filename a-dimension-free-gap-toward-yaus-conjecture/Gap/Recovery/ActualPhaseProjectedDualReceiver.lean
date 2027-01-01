module
public import Gap.Recovery.ActualPhaseProjectionDual
public import Gap.Geometry.RankThreeA14
public import Gap.Selection.PotentialPairing

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 2000000
variable {n : ℕ}

theorem phase_rankThree_covariant_cost_smul (t a : ℝ) {Y : Amb n→RankThree n} (hY : ContDiff ℝ ∞ Y) :
    rankThreeCovariantHOne t (a • Y)=|a| * rankThreeCovariantHOne t Y := by
  unfold rankThreeCovariantHOne
  have h : (∫ x,rankThreeGradientSq (a • Y) x+t⁻¹*‖(a • Y) x‖^2 ∂round n)=
      a^2*(∫ x,rankThreeGradientSq Y x+t⁻¹*‖Y x‖^2 ∂round n) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by
      change rankThreeGradientSq (fun y=>a • Y y) x+t⁻¹*‖a • Y x‖^2=_
      rw [rankThreeGradientSq_const_smul a hY,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      ring
  rw [h,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq_eq_abs]

theorem phase_rankThree_covariant_mass (hn : 0<n) {t : ℝ} (ht : 0<t) (Y : SmoothTangentRankThree n) :
    (∫ x,‖Y.val x‖^2 ∂round n)≤t*rankThreeCovariantHOne t Y.val^2 := by
  let V := ∫ x,‖Y.val x‖^2 ∂round n
  let G := ∫ x,rankThreeGradientSq Y.val x ∂round n
  have hV : 0≤V := integral_nonneg fun _=>sq_nonneg _
  have hG : 0≤G := integral_nonneg fun x=>by unfold rankThreeGradientSq;positivity
  have hY := (smoothTangentRankThree Y).1
  have hVi : Integrable (fun x=>‖Y.val x‖^2) (round n) := round_integrable_of_continuous (hY.continuous.norm.pow 2)
  have hGi := round_integrable_of_continuous (rankThreeGradientSq_continuous hY)
  unfold rankThreeCovariantHOne
  rw [integral_add hGi (hVi.const_mul _),integral_const_mul]
  change V≤t*(Real.sqrt (G+t⁻¹*V))^2
  rw [Real.sq_sqrt (add_nonneg hG (mul_nonneg (inv_nonneg.mpr ht.le) hV)),mul_add,←mul_assoc,
    mul_inv_cancel₀ ht.ne',one_mul]
  exact le_add_of_nonneg_left (mul_nonneg ht.le hG)

/-- The actual P25 projected tensor dual norm controls arbitrary smooth
tangent three-tensor tests, including tests whose intrinsic norm is zero. -/
theorem phase_projected_dual_norm_bound (hn : 0<n) {t : ℝ} (ht : 0<t)
    {U : Amb n→RankThree n} (hU : MemLp U 2 (round n)) (Y : SmoothTangentRankThree n) :
    |roundRankThreePair n U Y.val|≤phaseProjectedDualNorm t U*rankThreeCovariantHOne t Y.val := by
  have hUi := hU.integrable_norm_pow (p:=2) (by decide)
  let Z := Real.sqrt (∫ x,‖U x‖^2 ∂round n)
  let S : Set ℝ := {v | ∃ Y : SmoothTangentRankThree n,rankThreeCovariantHOne t Y.val≤1 ∧
    v=|roundRankThreePair n U Y.val|}
  have hBdd : BddAbove S := by
    refine ⟨Z*Real.sqrt t,?_⟩
    rintro v ⟨Y,hCost,rfl⟩
    have hYi := round_integrable_of_continuous ((smoothTangentRankThree Y).1.continuous.norm.pow 2)
    have hN : 0≤rankThreeCovariantHOne t Y.val := Real.sqrt_nonneg _
    have hM : (∫ x,‖Y.val x‖^2 ∂round n)≤t :=
      (phase_rankThree_covariant_mass hn ht Y).trans
        (mul_le_of_le_one_right ht.le (pow_le_one₀ hN hCost))
    exact (integral_inner_abs_le_norm_factors hUi hYi).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM) (Real.sqrt_nonneg _))
  let H := rankThreeCovariantHOne t Y.val
  have hH : 0≤H := Real.sqrt_nonneg _
  have hM := phase_rankThree_covariant_mass hn ht Y
  by_cases h : H=0
  · have hz : (∫ x,‖Y.val x‖^2 ∂round n)=0 := by
      change _≤t*H^2 at hM
      rw [h,zero_pow (by decide),mul_zero] at hM
      exact le_antisymm hM (integral_nonneg fun _=>sq_nonneg _)
    change _≤_ * H
    rw [h,mul_zero]
    have hYi := round_integrable_of_continuous ((smoothTangentRankThree Y).1.continuous.norm.pow 2)
    exact (integral_inner_abs_le_norm_factors hUi hYi).trans_eq (by rw [hz,Real.sqrt_zero,mul_zero])
  · let W : SmoothTangentRankThree n := H⁻¹ • Y
    have hCost : rankThreeCovariantHOne t W.val≤1 := by
      change rankThreeCovariantHOne t (H⁻¹ • Y.val)≤1
      rw [phase_rankThree_covariant_cost_smul t _ (smoothTangentRankThree Y).1,
        abs_of_nonneg (inv_nonneg.mpr hH)]
      change H⁻¹*H≤1
      rw [inv_mul_cancel₀ h]
    have hSup := le_csSup hBdd (show |roundRankThreePair n U W.val|∈S from ⟨W,hCost,rfl⟩)
    have hScale : roundRankThreePair n U W.val=H⁻¹*roundRankThreePair n U Y.val := by
      unfold roundRankThreePair W
      change (∫ x,⟪U x,H⁻¹ • Y.val x⟫_ℝ ∂round n)=_
      simp only [real_inner_smul_right,integral_const_mul]
    rw [hScale,abs_mul,abs_of_nonneg (inv_nonneg.mpr hH)] at hSup
    exact ((inv_mul_le_iff₀ (lt_of_le_of_ne hH (Ne.symm h))).mp hSup).trans_eq (mul_comm _ _)

theorem phase_rankThree_cost_shorter {t l : ℝ} (hl : 0<l) (hlt : l≤t)
    (Y : SmoothTangentRankThree n) : rankThreeCovariantHOne t Y.val≤rankThreeCovariantHOne l Y.val := by
  have hY := (smoothTangentRankThree Y).1
  have hi := round_integrable_of_continuous (rankThreeGradientSq_continuous hY)
  have hv := round_integrable_of_continuous (hY.continuous.norm.pow 2)
  unfold rankThreeCovariantHOne
  apply Real.sqrt_le_sqrt
  apply integral_mono (hi.add (hv.const_mul _)) (hi.add (hv.const_mul _))
  intro x
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (inv_anti₀ hl hlt) (sq_nonneg _))

end YauGap.Recovery
