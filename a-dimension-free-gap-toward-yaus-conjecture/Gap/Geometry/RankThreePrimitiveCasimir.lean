module

public import Gap.Geometry.RankThreeCasimirDual

/-! # Weak integration of the literal three-tensor heat generator -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Recovery
open scoped ContDiff Topology InnerProductSpace Interval

namespace YauGap.Geometry

variable {n : ℕ}

set_option maxHeartbeats 600000 in
theorem rankThreeHeatPrimitive_casimirPair (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {R F : Amb n → RankThree n} (hR : ContDiff ℝ ∞ R) (hF : ContDiff ℝ ∞ F) :
    roundRankThreePair n (rankThreeCasimir (rankThreeHeatPrimitive hn t R)) F =
      (1/2) * (roundRankThreePair n (rankThreeRotationHeat hn (Real.toNNReal (2*t)) R) F -
        roundRankThreePair n R F) := by
  let Y := rankThreeHeatPrimitive hn t R
  let Q : ℝ → Amb n → RankThree n := fun r => rankThreeRotationHeat hn (Real.toNNReal r) R
  let G : ℝ → Amb n → RankThree n := fun r => Q (2*r)
  let D : ℝ → Amb n → RankThree n := fun r => rankThreeCasimir (G r)
  let j : ℝ × Amb n → ℝ × Amb n := fun p => (2*p.1,p.2)
  have hj : Continuous j := (continuous_fst.const_mul 2).prodMk continuous_snd
  let q : ℝ × Amb n → RankThree n := fun p => Q p.1 p.2
  have hq : Continuous q := rankThreeRotationHeat_joint_continuous hn hR
  have hG : Continuous (Function.uncurry G) := Continuous.comp (g := q) (f := j) hq hj
  let d : ℝ × Amb n → RankThree n := fun p => rankThreeCasimir (Q p.1) p.2
  have hd : Continuous d := rankThreeCasimir_heat_joint_continuous hn hR
  have hD : Continuous (Function.uncurry D) := Continuous.comp (g := d) (f := j) hd hj
  have hY : ContDiff ℝ ∞ Y := rankThreeHeatPrimitive_contDiff hn ht hR
  have hFTC (x : Amb n) : (∫ r in 0..t, D r x) = (2 : ℝ)⁻¹ • (Q (2*t) x - R x) := by
    have h₁ := intervalIntegral.integral_comp_mul_left (fun r => rankThreeCasimir (Q r) x)
      (a := 0) (b := t) (c := 2) (by norm_num)
    simp only [mul_zero] at h₁
    change (∫ r in 0..t, D r x) = (2 : ℝ)⁻¹ • ∫ r in 0..(2*t),rankThreeCasimir (Q r) x at h₁
    have h₂ : (∫ r in 0..(2*t),rankThreeCasimir (Q r) x) = Q (2*t) x - R x :=
      rankThreeHeat_timeFTC hn hR x (by positivity : 0 ≤ 2*t)
    exact h₁.trans (congrArg (fun z : RankThree n => (2 : ℝ)⁻¹ • z) h₂)
  have hPair : roundRankThreePair n (rankThreeCasimir Y) F =
      roundRankThreePair n (fun x => ∫ r in 0..t, D r x) F := by
    rw [round_rankThree_casimir_symm hn hY hF]
    change roundRankThreePair n (fun x => ∫ r in 0..t,G r x) (rankThreeCasimir F) = _
    rw [rankThreePair_timeIntegral ht hG (rankThreeCasimir_contDiff hF).continuous,
      rankThreePair_timeIntegral ht hD hF.continuous]
    apply intervalIntegral.integral_congr
    intro r _
    change roundRankThreePair n (G r) (rankThreeCasimir F) =
      roundRankThreePair n (rankThreeCasimir (G r)) F
    exact (round_rankThree_casimir_symm hn (rankThreeRotationHeat_contDiff hn _ hR) hF).symm
  rw [hPair]
  have hQ : ContDiff ℝ ∞ (Q (2*t)) := rankThreeRotationHeat_contDiff hn _ hR
  have hi : Integrable (fun x => ⟪Q (2*t) x,F x⟫_ℝ) (round n) :=
    round_integrable_of_continuous (hQ.continuous.inner hF.continuous)
  have hm : Integrable (fun x => ⟪R x,F x⟫_ℝ) (round n) :=
    round_integrable_of_continuous (hR.continuous.inner hF.continuous)
  unfold roundRankThreePair
  simp_rw [hFTC,real_inner_smul_left,inner_sub_left,integral_const_mul,integral_sub hi hm,one_div]
  rfl

end YauGap.Geometry
