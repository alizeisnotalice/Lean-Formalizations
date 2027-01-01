module

public import Gap.Recovery.RoundHeatRough
public import Gap.Recovery.HeatBlocks

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Selection Moving YauGap.Limit
open scoped ContDiff Topology

def roundHeatPrimitive {n : ℕ} {K : RoundKernel n} (hK : IsRoundHeatKernel K)
    (l : ℝ) (f : Lp ℝ 2 (round n)) : Lp ℝ 2 (round n) :=
  ∫ t in 0..l, roundHeatOperator hK t f

theorem roundHeatOperator_intervalIntegrable {n : ℕ} (hn : 0 < n) {K : RoundKernel n}
    (hK : IsRoundHeatKernel K) (f : Lp ℝ 2 (round n)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun r => roundHeatOperator hK r f) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact (roundHeatOperator_continuousOn hn hK f).mono fun _ ht => ha.trans ht.1

theorem roundHeatOperator_intervalIntegrable_ae {n : ℕ} (hn : 0 < n) {K : RoundKernel n}
    (hK : IsRoundHeatKernel K) (hJoint : RoundHeatJointContinuous K)
    (f : Lp ℝ 2 (round n)) {B a b : ℝ} (hB : 0 ≤ B)
    (hF : ∀ᵐ y ∂round n, |f y| ≤ B) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, roundHeatOperator hK t f) =ᵐ[round n]
      fun x => ∫ t in a..b, heatApply K t f x := by
  obtain ⟨g, hgMeas, hgBound, hgEq, hgRep⟩ := exists_roundHeat_field hK hJoint f hB hF
  simp only [intervalIntegral.integral_of_le hab]
  have hM : ∀ᵐ t ∂volume.restrict (Ioc a b), t ∈ Ioc a b := ae_restrict_mem measurableSet_Ioc
  refine (ae_lp_integral_eq_pointwise _ _ (fun t => roundHeatOperator hK t f) g (fun _ => B)
    (roundHeatOperator_intervalIntegrable hn hK f ha hab).1 hgMeas (integrable_const _)
    hgBound (hM.mono fun t ht => hgRep t (ha.trans_lt ht.1))).trans ?_
  apply (round_support n).mono
  intro x hx
  apply integral_congr_ae
  exact hM.mono fun t ht => hgEq t (ha.trans_lt ht.1) x hx

theorem roundHeatOperator_block_integral {n : ℕ} (hn : 0 < n) {K : RoundKernel n}
    (hK : IsRoundHeatKernel K) (hLap : RoundHeatJointLaplacian K)
    (f : Lp ℝ 2 (round n)) {l : ℝ} (hl : 0 < l) (k : ℕ) :
    (∫ t in heatBlock l k, roundHeatOperator hK t f) =
      roundHeatOperator hK ((k : ℝ) * l) (roundHeatPrimitive hK l f) := by
  let d : ℝ := (k : ℝ) * l
  let P := roundHeatOperator hK
  have hd : 0 ≤ d := mul_nonneg (Nat.cast_nonneg k) hl.le
  have hShift : heatBlock l k = Ioc (0 + d) (l + d) := by
    unfold heatBlock d
    congr 1 <;> ring
  have hEq : (∫ t in 0..l, P (t+d) f) = ∫ t in 0..l, P d (P t f) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hl.le] at hr
    calc
      P (r+d) f = P (d+r) f := congrArg (fun s => P s f) (add_comm r d)
      _ = P d (P r f) :=
        congrArg (fun L : Lp ℝ 2 (round n) →L[ℝ] Lp ℝ 2 (round n) => L f)
          (roundHeatOperator_comp hn hK hLap hr.1 hd)
  change (∫ t in heatBlock l k, P t f) = P d (roundHeatPrimitive hK l f)
  rw [hShift, ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_comp_add_right, hEq]
  unfold roundHeatPrimitive
  change (∫ t in 0..l, P d (P t f)) = P d (∫ t in 0..l, P t f)
  simp only [intervalIntegral.integral_of_le hl.le]
  exact (P d).integral_comp_comm (roundHeatOperator_intervalIntegrable hn hK f le_rfl hl.le).1

theorem roundHeatOperator_le_const {n : ℕ} {K : RoundKernel n}
    (hK : IsRoundHeatKernel K) (t C : ℝ) (f : Lp ℝ 2 (round n))
    (hf : ∀ᵐ x ∂round n, f x ≤ C) : ∀ᵐ x ∂round n, roundHeatOperator hK t f x ≤ C := by
  unfold roundHeatOperator
  split_ifs with ht
  · exact roundHeatL2_le_const hK ht C hf
  · exact hf

theorem round_heatKernel_apply_nonneg_ae {n : ℕ} {K : RoundKernel n} (hK : IsRoundHeatKernel K)
    (f : Lp ℝ 2 (round n)) (hF : ∀ᵐ y ∂round n, 0 ≤ f y)
    {t : ℝ} (ht : 0 < t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    0 ≤ heatApply K t f x := by
  rw [heatApply, ite_eq_right ht.ne']
  apply integral_nonneg_of_ae
  filter_upwards [round_support n, hF] with y hy hf
  exact mul_nonneg (hK.2.1 t ht x y hx hy).1.le hf

/-- A single time-integrated upper bound on the real sphere controls all
blocks and the positive Laplace resolvent. -/
theorem roundHeatOperator_Laplace_bound {n : ℕ} (hn : 0 < n) {K : RoundKernel n}
    (hK : IsRoundHeatKernel K) (hLap : RoundHeatJointLaplacian K) (hJoint : RoundHeatJointContinuous K)
    (f : Lp ℝ 2 (round n)) {M l B : ℝ} (hM : 0 ≤ M) (hl : 0 < l)
    (hF : ∀ᵐ y ∂round n, 0 ≤ f y ∧ f y ≤ M)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply K t f x) ≤ B) :
    ∀ᵐ x ∂round n,
      0 ≤ (∫ t in Ioi (0 : ℝ), Real.exp (-t / l) * heatApply K t f x) ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-t / l) * heatApply K t f x) ≤
        B / (1 - Real.exp (-1)) := by
  have hFabs : ∀ᵐ y ∂round n, |f y| ≤ M :=
    hF.mono fun y hy => by rw [abs_of_nonneg hy.1]; exact hy.2
  have hNonneg : ∀ᵐ y ∂round n, 0 ≤ f y := hF.mono fun _ hy => hy.1
  have hInit : ∀ᵐ x ∂round n, roundHeatPrimitive hK l f x ≤ B := by
    filter_upwards [roundHeatOperator_intervalIntegrable_ae hn hK hJoint (B := M) (a := 0)
      (b := l) f hM hFabs le_rfl hl.le, hFirst] with x hx hf
    exact hx ▸ hf
  have hBlockBound (k : ℕ) : ∀ᵐ x ∂round n, (∫ t in heatBlock l k, heatApply K t f x) ≤ B := by
    let a : ℝ := (k : ℝ) * l
    let b : ℝ := ((k : ℝ) + 1) * l
    have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) hl.le
    have hab : a ≤ b := by dsimp [a, b]; nlinarith
    have hBlock : heatBlock l k = Ioc a b := rfl
    have hB₁ := roundHeatOperator_intervalIntegrable_ae hn hK hJoint f hM hFabs ha hab
    simp only [intervalIntegral.integral_of_le hab, ← hBlock] at hB₁
    rw [roundHeatOperator_block_integral hn hK hLap f hl k] at hB₁
    filter_upwards [hB₁, roundHeatOperator_le_const hK a B _ hInit] with x hx hb
    exact hx ▸ hb
  obtain ⟨g, hgMeas, hgBound, hgEq, _⟩ := exists_roundHeat_field hK hJoint f hM hFabs
  filter_upwards [round_support n, ae_all_iff.2 hBlockBound] with x hx hBlocks
  let u : ℝ → ℝ := fun t => heatApply K t f x
  have hPos (t : ℝ) (ht : 0 < t) : 0 ≤ u t := round_heatKernel_apply_nonneg_ae hK f hNonneg ht hx
  have hMeas : Measurable (fun t => g (t,x)) := hgMeas.comp (measurable_id.prodMk measurable_const)
  have hInt (k : ℕ) : IntegrableOn u (heatBlock l k) := by
    have hPosBlock : ∀ᵐ t ∂volume.restrict (heatBlock l k), 0 < t := by
      have hk : 0 ≤ (k : ℝ) * l := mul_nonneg (Nat.cast_nonneg k) hl.le
      exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hk.trans_lt ht.1
    have hGi : IntegrableOn (fun t => g (t,x)) (heatBlock l k) := by
      have hFin : volume (heatBlock l k) ≠ ⊤ := by simp [heatBlock]
      apply (integrableOn_const (C := M) hFin).mono' hMeas.aestronglyMeasurable
      exact Eventually.of_forall fun t => hgBound t x
    exact hGi.congr (hPosBlock.mono fun t ht => hgEq t ht x hx)
  have hDamped : IntegrableOn (fun t => Real.exp (-t / l) * u t) (Ioi 0) := by
    have hG : IntegrableOn (fun t => Real.exp (-t / l) * g (t,x)) (Ioi 0) := by
      have hExp : IntegrableOn (fun t => Real.exp (-l⁻¹ * t) * M) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr (inv_pos.mpr hl)) 0).mul_const M
      have hEq (t : ℝ) : -l⁻¹ * t = -t / l := by rw [div_eq_mul_inv]; ring
      have hExp' : IntegrableOn (fun t => Real.exp (-t / l) * M) (Ioi 0) := by
        simpa only [hEq] using hExp
      apply hExp'.mono' ((Real.continuous_exp.measurable.comp
        (measurable_id.neg.div_const l)).mul hMeas).aestronglyMeasurable
      exact Eventually.of_forall fun t => by
        change ‖Real.exp (-t / l) * g (t,x)‖ ≤ Real.exp (-t / l) * M
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hgBound t x) (Real.exp_nonneg _)
    apply hG.congr
    exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      congrArg (Real.exp (-t / l) * ·) (hgEq t ht x hx)
  exact ⟨setIntegral_nonneg measurableSet_Ioi (fun t ht => mul_nonneg (Real.exp_nonneg _) (hPos t ht)),
    heatLaplace_le_of_blocks l B hl u hPos hInt hDamped hBlocks⟩

end YauGap.Recovery
