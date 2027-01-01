module

public import Gap.Angular.TensorHeatJointEnergy
public import Gap.Angular.ChargeTensorAdjoint

open MeasureTheory Filter Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ}

theorem tensorHeatPair_halftime (hn : 0 < n) {V : Amb n → End n}
    (hV : Continuous V) (hSym : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,V x v⟫_ℝ = ⟪v,V x u⟫_ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, hsSq (tensorRotationHeat hn (Real.toNNReal (t/2)) V x) ∂round n) =
      roundTensorPair n V (tensorRotationHeat hn (Real.toNNReal t) V) := by
  let a := Real.toNNReal (t/2)
  let H := tensorRotationHeat hn a
  have hSymH : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪H V x u,v⟫_ℝ = ⟪u,H V x v⟫_ℝ := by
    intro x hx u v
    exact (real_inner_comm _ _).trans (tensorRotationHeat_symmetric hn a hV hx hSym v u)
  have hCom := roundTensorPair_heat_selfAdjoint hn a hV (tensorRotationHeat_continuous hn a hV) hSymH
  have hSemi : H (H V) = tensorRotationHeat hn (Real.toNNReal t) V := by
    have he := funext (tensorRotationHeat_semigroup hn a a hV)
    change tensorRotationHeat hn (a+a) V = H (H V) at he
    have ha : 0 ≤ t/2 := by positivity
    have hSum : a+a = Real.toNNReal t := by
      unfold a
      rw [← Real.toNNReal_add ha ha,show t/2+t/2 = t by ring]
    rw [hSum] at he
    exact he.symm
  change roundTensorPair n V (H (H V)) = roundTensorPair n (H V) (H V) at hCom
  rw [hSemi] at hCom
  rw [hCom]
  unfold roundTensorPair
  simp only [real_inner_self_eq_norm_sq,hsSq,H,a]

set_option maxHeartbeats 400000 in
/-- The time-integrated tensor energy inequality of Lemma 6.4 for the
actual compact rotation heat and actual covariant divergence and curl. -/
theorem round_tensor_heat_dissipation (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,V x v⟫_ℝ = ⟪v,V x u⟫_ℝ)
    {t : ℝ} (ht : 0 < t) :
    let Q := fun r : ℝ ↦ tensorRotationHeat hn (Real.toNNReal r) V
    roundTensorPair n V V - roundTensorPair n V (Q t) ≤
      4 * ∫ r in 0..t/2, (∫ x, roundTensorHalfCurlSq (Q r) x ∂round n) +
        (∫ x, ‖divTensor (Q r) x‖^2 ∂round n) := by
  dsimp only
  let Q := fun r : ℝ ↦ tensorRotationHeat hn (Real.toNNReal r) V
  let r := t/2
  have hr : 0 ≤ r := by dsimp [r]; positivity
  let K s := roundTensorPair n (Q s) (tensorCasimirField (Q s))
  have hI : (∫ x, hsSq (Q r x) ∂round n) -
      (∫ x, hsSq (V x) ∂round n) = 2 * ∫ v in 0..r, K v :=
    tensorHeat_pair_time_identity hn hV hTan hSym hr
  have hSelf : roundTensorPair n V V = ∫ x, hsSq (V x) ∂round n := by
    simp only [roundTensorPair,real_inner_self_eq_norm_sq,hsSq]
  have hHalf : (∫ x, hsSq (Q r x) ∂round n) = roundTensorPair n V (Q t) :=
    tensorHeatPair_halftime hn hV.continuous hSym ht.le
  let C s := (∫ x, roundTensorHalfCurlSq (Q s) x ∂round n) +
    ∫ x, ‖divTensor (Q s) x‖^2 ∂round n
  have hJ (s : ℝ) : -K s ≤ 2*C s := by
    have htS := tensorRotationHeat_tangent hn (Real.toNNReal s) hV.continuous hTan hSym
    have hsS (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :=
      tensorRotationHeat_symmetric hn (Real.toNNReal s) hV.continuous hx hSym
    exact round_tensor_heatForm_le_curl_div hn (tensorRotationHeat_contDiff hn _ hV) htS hsS
  have hKi : IntervalIntegrable K volume 0 r :=
    jointIntervalIntegrable_round_time hr (continuous_tensorHeatCasimirPair hn hV)
  let fC (p : ℝ × Amb n) := roundTensorHalfCurlSq (Q p.1) p.2
  let fD (p : ℝ × Amb n) := divTensor (Q p.1) p.2
  have hCC : Continuous fC := tensorRotationHeat_halfCurl_joint_continuous hn hV
  have hDD : Continuous fD := tensorRotationHeat_div_joint_continuous hn hV
  have hSwap : Continuous (Prod.swap : Amb n × ℝ → ℝ × Amb n) := continuous_swap
  have hIC : IntervalIntegrable (fun s ↦ ∫ x, fC (s,x) ∂round n) volume 0 r :=
    jointIntervalIntegrable_round_time hr (hCC.comp hSwap)
  have hID : IntervalIntegrable (fun s ↦ ∫ x, ‖fD (s,x)‖^2 ∂round n) volume 0 r :=
    jointIntervalIntegrable_round_time hr (((hDD.comp hSwap).norm).pow 2)
  have hCi : IntervalIntegrable C volume 0 r := hIC.add hID
  have hBound : (∫ v in 0..r, -K v) ≤ ∫ v in 0..r, 2*C v :=
    intervalIntegral.integral_mono_on hr hKi.neg (hCi.const_mul 2) (fun s _ ↦ hJ s)
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_const_mul] at hBound
  rw [hHalf,← hSelf] at hI
  change roundTensorPair n V V - roundTensorPair n V (Q t) ≤ 4 * ∫ v in 0..r, C v
  linarith only [hI,hBound]

end YauGap.Geometry
