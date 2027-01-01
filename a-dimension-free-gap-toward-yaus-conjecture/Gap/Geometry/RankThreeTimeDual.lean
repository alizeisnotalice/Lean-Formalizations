module

public import Gap.Geometry.RankThreeTimePrimitive
public import Gap.Geometry.RankThreeHeatEnergy

/-! # The dimension-free time-integrated dual estimate for an actual three-tensor charge -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace Metric YauGap.Recovery
open scoped ContDiff Topology InnerProductSpace Interval

namespace YauGap.Geometry

variable {n : ℕ}

theorem roundRankThreePair_heat_nonneg (hn : 0 < n) (s t : NNReal)
    {R : Amb n → RankThree n} (hR : ContDiff ℝ ∞ R) :
    0 ≤ roundRankThreePair n (rankThreeRotationHeat hn s R) (rankThreeRotationHeat hn t R) := by
  let r := (s+t)/2
  have hr : r+r = s+t := by
    apply NNReal.eq
    change ((s : ℝ)+(t : ℝ))/2+((s : ℝ)+(t : ℝ))/2 = (s : ℝ)+(t : ℝ)
    ring
  rw [← roundRankThreePair_heat_selfAdjoint hn s hR (rankThreeRotationHeat_contDiff hn t hR)]
  have hST : rankThreeRotationHeat hn s (rankThreeRotationHeat hn t R) =
      rankThreeRotationHeat hn r (rankThreeRotationHeat hn r R) := by
    funext x
    rw [← rankThreeRotationHeat_semigroup hn t s hR,← rankThreeRotationHeat_semigroup hn r r hR,
      hr,add_comm s t]
  rw [hST,roundRankThreePair_heat_selfAdjoint hn r hR (rankThreeRotationHeat_contDiff hn r hR)]
  exact integral_nonneg fun _ => real_inner_self_nonneg

set_option maxHeartbeats 650000 in
theorem rankThreeHeatPrimitive_energy (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {R : Amb n → RankThree n} (hR : ContDiff ℝ ∞ R) :
    let Y := rankThreeHeatPrimitive hn t R
    (∫ x, rankThreeLieEnergy Y x ∂round n) ≤
      (1/2) * ∫ r in 0..t, ∫ x, ‖rankThreeRotationHeat hn (Real.toNNReal r) R x‖^2 ∂round n := by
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
  have hPair : roundRankThreePair n (rankThreeCasimir Y) Y =
      roundRankThreePair n (fun x => ∫ r in 0..t, D r x) Y := by
    rw [roundRankThreePair_comm (rankThreeCasimir Y) Y]
    change roundRankThreePair n (fun x => ∫ r in 0..t,G r x) (rankThreeCasimir Y) = _
    rw [rankThreePair_timeIntegral ht hG (rankThreeCasimir_contDiff hY).continuous,
      rankThreePair_timeIntegral ht hD hY.continuous]
    apply intervalIntegral.integral_congr
    intro r _
    change roundRankThreePair n (G r) (rankThreeCasimir Y) =
      roundRankThreePair n (rankThreeCasimir (G r)) Y
    exact (round_rankThree_casimir_symm hn (rankThreeRotationHeat_contDiff hn _ hR) hY).symm
  have hSplit : roundRankThreePair n (fun x => ∫ r in 0..t,D r x) Y =
      (2 : ℝ)⁻¹ * (roundRankThreePair n (Q (2*t)) Y - roundRankThreePair n R Y) := by
    have hQ : ContDiff ℝ ∞ (Q (2*t)) := rankThreeRotationHeat_contDiff hn _ hR
    have hi : Integrable (fun x => ⟪Q (2*t) x,Y x⟫_ℝ) (round n) :=
      round_integrable_of_continuous (hQ.continuous.inner hY.continuous)
    have hm : Integrable (fun x => ⟪R x,Y x⟫_ℝ) (round n) :=
      round_integrable_of_continuous (hR.continuous.inner hY.continuous)
    unfold roundRankThreePair
    simp_rw [hFTC,real_inner_smul_left,inner_sub_left,integral_const_mul,integral_sub hi hm]
  have hPos : 0 ≤ roundRankThreePair n (Q (2*t)) Y := by
    rw [roundRankThreePair_comm (Q (2*t)) Y]
    change 0 ≤ roundRankThreePair n (fun x => ∫ r in 0..t,G r x) (Q (2*t))
    rw [rankThreePair_timeIntegral ht hG (rankThreeRotationHeat_contDiff hn _ hR).continuous]
    apply intervalIntegral.integral_nonneg ht
    intro r _
    exact roundRankThreePair_heat_nonneg hn _ _ hR
  change (∫ x, rankThreeLieEnergy Y x ∂round n) ≤ (1/2) * ∫ r in 0..t, ∫ x, ‖Q r x‖^2 ∂round n
  have hp : roundRankThreePair n R Y = ∫ r in 0..t, ∫ x, ‖Q r x‖^2 ∂round n :=
    rankThreeHeatPrimitive_pair hn ht hR
  rw [← hp]
  have hEn := round_rankThree_casimir_energy hn hY
  rw [hPair,hSplit] at hEn
  linarith only [hEn,hPos]

set_option maxHeartbeats 650000 in
theorem rankThreeHeatPrimitive_mass (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {R : Amb n → RankThree n} (hR : ContDiff ℝ ∞ R) :
    (∫ x, ‖rankThreeHeatPrimitive hn t R x‖^2 ∂round n) ≤
      t * ∫ r in 0..t, ∫ x, ‖rankThreeRotationHeat hn (Real.toNNReal r) R x‖^2 ∂round n := by
  let Q : ℝ → Amb n → RankThree n := fun r => rankThreeRotationHeat hn (Real.toNNReal r) R
  let G : ℝ → Amb n → RankThree n := fun r => Q (2*r)
  let j : ℝ × Amb n → ℝ × Amb n := fun p => (2*p.1,p.2)
  have hj : Continuous j := (continuous_fst.const_mul 2).prodMk continuous_snd
  let q : ℝ × Amb n → RankThree n := fun p => Q p.1 p.2
  have hq : Continuous q := rankThreeRotationHeat_joint_continuous hn hR
  have hG : Continuous (Function.uncurry G) := Continuous.comp (g := q) (f := j) hq hj
  let f : Amb n × ℝ → ℝ := fun p => ‖G p.2 p.1‖^2
  have hf : Continuous f := (hG.comp continuous_swap).norm.pow 2
  have hF := integrable_rankThreeHeat_roundTime (t := t) hf
  have hP (x : Amb n) : ‖rankThreeHeatPrimitive hn t R x‖^2 ≤ t*(∫ r in 0..t, f (x,r)) := by
    let i : ℝ → ℝ × Amb n := fun r => (r,x)
    have hi : Continuous i := continuous_id.prodMk continuous_const
    have h : Continuous (fun r : ℝ => G r x) := Continuous.comp (g := Function.uncurry G) (f := i) hG hi
    exact interval_normSq_integral_le ht h
  have hY : Integrable (fun x => ‖rankThreeHeatPrimitive hn t R x‖^2) (round n) :=
    round_integrable_of_continuous ((rankThreeHeatPrimitive_contDiff hn ht.le hR).continuous.norm.pow 2)
  have hB : Integrable (fun x => t*(∫ r in 0..t, f (x,r))) (round n) := by
    simp only [intervalIntegral.integral_of_le ht.le]
    exact hF.integral_prod_left.const_mul t
  have h := integral_mono hY hB hP
  rw [integral_const_mul] at h
  have he : (∫ x, (∫ r in 0..t, f (x,r)) ∂round n) = ∫ r in 0..t, ∫ x, f (x,r) ∂round n := by
    simp only [intervalIntegral.integral_of_le ht.le]
    exact integral_integral_swap hF
  rw [he] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ ht.le)
  have hI : IntervalIntegrable (fun r => ∫ x, f (x,r) ∂round n) volume 0 t :=
    jointIntervalIntegrable_round_time ht.le hf
  have hJ : IntervalIntegrable (fun r => ∫ x, ‖Q r x‖^2 ∂round n) volume 0 t :=
    jointIntervalIntegrable_round_time ht.le
      (((rankThreeRotationHeat_joint_continuous hn hR).comp continuous_swap).norm.pow 2)
  apply intervalIntegral.integral_mono_on ht.le hI hJ
  intro r hr
  change (∫ x, ‖G r x‖^2 ∂round n) ≤ ∫ x, ‖Q r x‖^2 ∂round n
  change (∫ x, ‖rankThreeRotationHeat hn (Real.toNNReal (2*r)) R x‖^2 ∂round n) ≤ _
  rw [rankThreeHeat_double hn hR hr.1]
  have hd := rankThreeHeat_energy_dissipation hn (rankThreeRotationHeat_contDiff hn (Real.toNNReal r) hR) hr.1
  have hN : 0 ≤ ∫ s in 0..r, ∫ x, rankThreeLieEnergy
        (rankThreeRotationHeat hn (Real.toNNReal s) (Q r)) x ∂round n := by
    apply intervalIntegral.integral_nonneg hr.1
    intro s _
    apply integral_nonneg
    intro x
    unfold rankThreeLieEnergy
    positivity
  change (∫ x, ‖Q r x‖^2 ∂round n) -
    (∫ x, ‖rankThreeRotationHeat hn (Real.toNNReal r) (Q r) x‖^2 ∂round n) =
      2 * (∫ s in 0..r, ∫ x, rankThreeLieEnergy
        (rankThreeRotationHeat hn (Real.toNNReal s) (Q r)) x ∂round n) at hd
  linarith only [hd,hN]

theorem rankThreeGradientSq_continuous {R : Amb n → RankThree n} (hR : ContDiff ℝ ∞ R) :
    Continuous (rankThreeGradientSq R) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hD : ContDiff ℝ ∞ (fderiv ℝ R) := hR.fderiv_right (by simp)
  have hA (i : Fin (n+2)) : ContDiff ℝ ∞ (fun x => fderiv ℝ R x (proj x (e i))) :=
    hD.clm_apply (contDiff_proj.clm_apply contDiff_const)
  have hC (i : Fin (n+2)) : ContDiff ℝ ∞ (fun x => covDRankThree R x (e i)) := by
    apply contDiff_euclidean.mpr
    rintro ⟨j,k,l⟩
    change ContDiff ℝ ∞ (fun x => rankThreePair (fderiv ℝ R x (proj x (e i)))
      (proj x (e j)) (proj x (e k)) (proj x (e l)))
    exact rankThreePair_contDiff (hA i) (contDiff_proj.clm_apply contDiff_const)
      (contDiff_proj.clm_apply contDiff_const) (contDiff_proj.clm_apply contDiff_const)
  exact continuous_finsetSum _ fun i _ => (hC i).continuous.norm.pow 2

theorem rankThreeHeatPrimitive_gradient (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {R : Amb n → RankThree n} (hR : ContDiff ℝ ∞ R) (hT : TangentRankThree R) :
    (∫ x, rankThreeGradientSq (rankThreeHeatPrimitive hn t R) x ∂round n) ≤
      (1/2) * ∫ r in 0..t, ∫ x, ‖rankThreeRotationHeat hn (Real.toNNReal r) R x‖^2 ∂round n := by
  let Y := rankThreeHeatPrimitive hn t R
  have hY : ContDiff ℝ ∞ Y := rankThreeHeatPrimitive_contDiff hn ht hR
  have hTan := rankThreeHeatPrimitive_tangent hn (t := t) hR hT
  have hG : Integrable (rankThreeGradientSq Y) (round n) :=
    round_integrable_of_continuous (rankThreeGradientSq_continuous hY)
  have hE : Integrable (rankThreeLieEnergy Y) (round n) := by
    unfold rankThreeLieEnergy
    exact round_integrable_of_continuous ((continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => (rankThreeLieDerivative_contDiff _ hY).continuous.norm.pow 2).const_mul _)
  have h : (∫ x, rankThreeGradientSq Y x ∂round n) ≤ ∫ x, rankThreeLieEnergy Y x ∂round n :=
    integral_mono_ae hG hE ((round_support n).mono fun x hx => rankThreeGradientSq_le_lieEnergy hn hY hTan hx)
  exact h.trans (rankThreeHeatPrimitive_energy hn ht hR)

end YauGap.Geometry
