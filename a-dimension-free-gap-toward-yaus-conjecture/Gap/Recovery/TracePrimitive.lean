module

public import Gap.Recovery.SingleTimeTrace

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Selection Heat

theorem roundHeatPrimitive_after_heat {n : ℕ} (hn : 0 < n) {K : RoundKernel n}
    (hK : IsRoundHeatKernel K) (hLap : RoundHeatJointLaplacian K)
    (f : Lp ℝ 2 (round n)) {l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) :
    roundHeatPrimitive hK l (roundHeatOperator hK u f) =
      roundHeatOperator hK u (roundHeatPrimitive hK l f) := by
  let P := roundHeatOperator hK
  have hC : ∀ t ≥ 0, P t (P u f) = P u (P t f) := by
    intro t ht
    have h₁ : P (t+u) f = P t (P u f) :=
      congrArg (fun L : Lp ℝ 2 (round n) →L[ℝ] Lp ℝ 2 (round n) => L f)
        (roundHeatOperator_comp hn hK hLap hu ht)
    have h₂ : P (u+t) f = P u (P t f) :=
      congrArg (fun L : Lp ℝ 2 (round n) →L[ℝ] Lp ℝ 2 (round n) => L f)
        (roundHeatOperator_comp hn hK hLap ht hu)
    exact h₁.symm.trans ((congrArg (fun r => P r f) (add_comm t u)).trans h₂)
  change (∫ t in 0..l, P t (P u f)) = P u (∫ t in 0..l, P t f)
  have hComp : (∫ t in 0..l, P t (P u f)) = ∫ t in 0..l, P u (P t f) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hl] at ht
    exact hC t ht.1
  rw [hComp]
  simp only [intervalIntegral.integral_of_le hl]
  exact (P u).integral_comp_comm (roundHeatOperator_intervalIntegrable hn hK f le_rfl hl).1

theorem roundHeatPrimitive_twice {n : ℕ} (hn : 0 < n) {K : RoundKernel n}
    (hK : IsRoundHeatKernel K) (hLap : RoundHeatJointLaplacian K)
    (f : Lp ℝ 2 (round n)) {l : ℝ} (hl : 0 < l) :
    roundHeatPrimitive hK (2*l) f =
      roundHeatPrimitive hK l f + roundHeatOperator hK l (roundHeatPrimitive hK l f) := by
  let P := roundHeatOperator hK
  have hI₀ := roundHeatOperator_intervalIntegrable hn hK f le_rfl hl.le
  have hI₁ := roundHeatOperator_intervalIntegrable hn hK f hl.le (show l ≤ 2*l by linarith)
  have hAdj := (intervalIntegral.integral_add_adjacent_intervals hI₀ hI₁).symm
  have hBlock := roundHeatOperator_block_integral hn hK hLap f hl 1
  have hSet : heatBlock l 1 = Ioc l (2*l) := by
    norm_num [heatBlock, ← two_mul]
  simp only [hSet, Nat.cast_one, one_mul] at hBlock
  rw [← intervalIntegral.integral_of_le (show l ≤ 2*l by linarith)] at hBlock
  change (∫ t in 0..2*l, P t f) = (∫ t in 0..l, P t f) +
    P l (roundHeatPrimitive hK l f)
  exact hAdj.trans (congrArg ((∫ t in 0..l, P t f) + ·) hBlock)

theorem roundHeatPrimitive_after_heat_le {n : ℕ} (hn : 0 < n) {K : RoundKernel n}
    (hK : IsRoundHeatKernel K) (hLap : RoundHeatJointLaplacian K)
    (f : Lp ℝ 2 (round n)) {l u B : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u)
    (hF : ∀ᵐ x ∂round n, roundHeatPrimitive hK l f x ≤ B) :
    ∀ᵐ x ∂round n, roundHeatPrimitive hK l (roundHeatOperator hK u f) x ≤ B := by
  rw [roundHeatPrimitive_after_heat hn hK hLap f hl hu]
  exact roundHeatOperator_le_const hK u B _ hF

theorem roundHeatPrimitive_twice_le {n : ℕ} (hn : 0 < n) {K : RoundKernel n}
    (hK : IsRoundHeatKernel K) (hLap : RoundHeatJointLaplacian K)
    (f : Lp ℝ 2 (round n)) {l B : ℝ} (hl : 0 < l)
    (hF : ∀ᵐ x ∂round n, roundHeatPrimitive hK l f x ≤ B) :
    ∀ᵐ x ∂round n, roundHeatPrimitive hK (2*l) f x ≤ 2*B := by
  rw [roundHeatPrimitive_twice hn hK hLap f hl]
  filter_upwards [Lp.coeFn_add (roundHeatPrimitive hK l f)
    (roundHeatOperator hK l (roundHeatPrimitive hK l f)),
    hF, roundHeatOperator_le_const hK l B _ hF] with x hx h₀ h₁
  rw [hx]
  change roundHeatPrimitive hK l f x + roundHeatOperator hK l (roundHeatPrimitive hK l f) x ≤ 2*B
  linarith

end YauGap.Recovery
