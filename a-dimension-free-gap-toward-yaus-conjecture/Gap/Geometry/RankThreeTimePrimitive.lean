module

public import Gap.Geometry.RankThreeHeatEnergy
public import Gap.Geometry.RankThreeEnergySplit
public import Gap.Recovery.VectorPrimitiveDual

/-! # The integrated heat test field on genuine covariant three-tensors -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace Metric YauGap.Recovery
open scoped ContDiff Topology InnerProductSpace Interval

namespace YauGap.Geometry

variable {n : ℕ}

set_option maxHeartbeats 500000 in
theorem rankThreeHeat_timeFTC (hn : 0 < n) {V : Amb n → RankThree n}
    (hV : ContDiff ℝ ∞ V) (x : Amb n) {t : ℝ} (ht : 0 ≤ t) :
    let Q := fun r : ℝ => rankThreeRotationHeat hn (Real.toNNReal r) V
    (∫ r in 0..t, rankThreeCasimir (Q r) x) = Q t x - V x := by
  let Q : ℝ → Amb n → RankThree n := fun r => rankThreeRotationHeat hn (Real.toNNReal r) V
  let i : ℝ → ℝ × Amb n := fun r => (r,x)
  let q : ℝ × Amb n → RankThree n := fun p => Q p.1 p.2
  let d : ℝ × Amb n → RankThree n := fun p => rankThreeCasimir (Q p.1) p.2
  have hi : Continuous i := continuous_id.prodMk continuous_const
  have hq : Continuous q := rankThreeRotationHeat_joint_continuous hn hV
  have hd : Continuous d := rankThreeCasimir_heat_joint_continuous hn hV
  have hQ : Continuous (fun r => Q r x) := Continuous.comp (g := q) (f := i) hq hi
  have hD : Continuous (fun r => rankThreeCasimir (Q r) x) := Continuous.comp (g := d) (f := i) hd hi
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hQ.continuousOn
    (fun r hr => (rankThreeHeat_derivative_right hn hV x hr.1.le).mono (fun _ hz => hz.le))
    (hD.intervalIntegrable 0 t)
  change (∫ r in 0..t, rankThreeCasimir (Q r) x) = Q t x - Q 0 x at h
  have h₀ : Q 0 = V := by simp only [Q,Real.toNNReal_zero,rankThreeRotationHeat_zero]
  rwa [h₀] at h

theorem rankThreePair_timeIntegral {t : ℝ} (ht : 0 ≤ t)
    {G : ℝ → Amb n → RankThree n} (hG : Continuous (Function.uncurry G))
    {W : Amb n → RankThree n} (hW : Continuous W) :
    roundRankThreePair n (fun x => ∫ r in 0..t,G r x) W =
      ∫ r in 0..t,roundRankThreePair n (G r) W := by
  let P : Amb n × ℝ → ℝ := fun p => ⟪G p.2 p.1,W p.1⟫_ℝ
  have hP : Continuous P := (hG.comp continuous_swap).inner (hW.comp continuous_fst)
  change (∫ x, ⟪(∫ r in 0..t,G r x),W x⟫_ℝ ∂round n) = _
  simp only [intervalIntegral.integral_of_le ht]
  change _ = ∫ r,∫ x,P (x,r) ∂round n ∂volume.restrict (Ioc 0 t)
  let ν := volume.restrict (Ioc 0 t)
  let : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc 0 t
  let S := sphere (0 : Amb n) (Real.sqrt (n : ℝ))
  have hS : IsCompact S := isCompact_sphere _ _
  have he : ∀ᵐ p ∂(round n).prod ν, p ∈ S ×ˢ Icc 0 t :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hS.measurableSet.prod measurableSet_Icc)).mpr
      ((round_support n).mono fun _ hx =>
        (ae_restrict_mem measurableSet_Ioc).mono (fun _ hr => ⟨mem_sphere_zero_iff_norm.mpr hx,Ioc_subset_Icc_self hr⟩))
  have hi := hP.continuousOn.integrableOn_compact (μ := (round n).prod ν)
    (hS.prod (isCompact_Icc (a := (0 : ℝ)) (b := t)))
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem he] at hi
  rw [← integral_integral_swap hi]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  let L := innerSL ℝ (W x)
  let I : ℝ → ℝ × Amb n := fun r => (r,x)
  have hI : Continuous I := continuous_id.prodMk continuous_const
  have hC : Continuous (fun r => G r x) := Continuous.comp (g := Function.uncurry G) (f := I) hG hI
  calc
    _ = L (∫ r,G r x ∂ν) := real_inner_comm _ _
    _ = ∫ r,L (G r x) ∂ν := (L.integral_comp_comm (hC.intervalIntegrable 0 t).1).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun r => by
        change ⟪W x,G r x⟫_ℝ = ⟪G r x,W x⟫_ℝ
        exact real_inner_comm _ _

def rankThreeHeatPrimitive (hn : 0 < n) (t : ℝ) (R : Amb n → RankThree n) (x : Amb n) : RankThree n :=
  ∫ r in 0..t, rankThreeRotationHeat hn (Real.toNNReal (2*r)) R x

theorem rankThreeHeatPrimitive_contDiff (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {R : Amb n → RankThree n} (hR : ContDiff ℝ ∞ R) :
    ContDiff ℝ ∞ (rankThreeHeatPrimitive hn t R) := by
  let Q := fun r : ℝ => rankThreeRotationHeat hn (Real.toNNReal r) R
  have he (x : Amb n) : rankThreeHeatPrimitive hn t R x = (2 : ℝ)⁻¹ • ∫ r in 0..(2*t),Q r x := by
    have h := intervalIntegral.integral_comp_mul_left (fun r => Q r x)
      (a := 0) (b := t) (c := 2) (by norm_num)
    change (∫ r in 0..t, Q (2*r) x) = (2 : ℝ)⁻¹ • ∫ r in 0..(2*t),Q r x
    simp only [mul_zero] at h
    exact h
  rw [funext he]
  let k : Amb n → End n → RankThree n := fun x T => rankThreePullback T (R (T x))
  have hk : ContDiff ℝ ∞ (Function.uncurry k) := rankThreePullback_contDiff_param hR
  exact (intervalIntegral_rotationHeat_contDiff hn (by positivity) hk).const_smul _

theorem rankThreeHeatPrimitive_tangent (hn : 0 < n) {t : ℝ} {R : Amb n → RankThree n}
    (hR : ContDiff ℝ ∞ R) (hTan : TangentRankThree R) :
    TangentRankThree (rankThreeHeatPrimitive hn t R) := by
  intro x hx
  let G : ℝ → Amb n → RankThree n := fun s => rankThreeRotationHeat hn (Real.toNNReal (2*s)) R
  let j : ℝ → ℝ × Amb n := fun s => (2*s,x)
  have hj : Continuous j := (continuous_id.const_mul 2).prodMk continuous_const
  have hG : Continuous (fun s => G s x) := (rankThreeRotationHeat_joint_continuous hn hR).comp hj
  have hPair (a b c : Amb n) : rankThreePair (rankThreeHeatPrimitive hn t R x) a b c =
      ∫ s in 0..t, rankThreePair (G s x) a b c := by
    obtain ⟨L,hL⟩ := rankThreePair_linear_const a b c
    unfold rankThreeHeatPrimitive
    simp_rw [← hL]
    exact (L.intervalIntegral_comp_comm (hG.intervalIntegrable 0 t)).symm
  have hX (s : ℝ) := rankThreeRotationHeat_tangent hn (Real.toNNReal (2*s)) hR hTan x hx
  refine ⟨?_,?_,?_⟩
  · intro b c
    rw [hPair]
    have he : (fun s : ℝ => rankThreePair (G s x) x b c) = fun _ => (0 : ℝ) :=
      funext fun s => (hX s).1 b c
    rw [he,intervalIntegral.integral_zero]
  · intro a c
    rw [hPair]
    have he : (fun s : ℝ => rankThreePair (G s x) a x c) = fun _ => (0 : ℝ) :=
      funext fun s => (hX s).2.1 a c
    rw [he,intervalIntegral.integral_zero]
  · intro a b
    rw [hPair]
    have he : (fun s : ℝ => rankThreePair (G s x) a b x) = fun _ => (0 : ℝ) :=
      funext fun s => (hX s).2.2 a b
    rw [he,intervalIntegral.integral_zero]

theorem rankThreeHeat_double (hn : 0 < n) {R : Amb n → RankThree n}
    (hR : ContDiff ℝ ∞ R) {r : ℝ} (hr : 0 ≤ r) :
    rankThreeRotationHeat hn (Real.toNNReal (2*r)) R =
      rankThreeRotationHeat hn (Real.toNNReal r) (rankThreeRotationHeat hn (Real.toNNReal r) R) := by
  funext x
  rw [two_mul,Real.toNNReal_add hr hr,rankThreeRotationHeat_semigroup hn _ _ hR]

theorem rankThreeHeatPrimitive_representation (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {R W : Amb n → RankThree n} (hR : ContDiff ℝ ∞ R) (hW : ContDiff ℝ ∞ W) :
    roundRankThreePair n (rankThreeHeatPrimitive hn t R) W =
      ∫ r in 0..t, roundRankThreePair n
        (rankThreeRotationHeat hn (Real.toNNReal r) R) (rankThreeRotationHeat hn (Real.toNNReal r) W) := by
  let G : ℝ → Amb n → RankThree n := fun s => rankThreeRotationHeat hn (Real.toNNReal (2*s)) R
  let j : ℝ × Amb n → ℝ × Amb n := fun p => (2*p.1,p.2)
  have hj : Continuous j := (continuous_fst.const_mul 2).prodMk continuous_snd
  have hG : Continuous (Function.uncurry G) := (rankThreeRotationHeat_joint_continuous hn hR).comp hj
  unfold rankThreeHeatPrimitive
  rw [rankThreePair_timeIntegral ht hG hW.continuous]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht] at hr
  change roundRankThreePair n (G r) W = _
  change roundRankThreePair n (rankThreeRotationHeat hn (Real.toNNReal (2*r)) R) W = _
  rw [rankThreeHeat_double hn hR hr.1]
  exact (roundRankThreePair_heat_selfAdjoint hn _ (rankThreeRotationHeat_contDiff hn _ hR) hW).symm

theorem rankThreeHeatPrimitive_pair (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {R : Amb n → RankThree n} (hR : ContDiff ℝ ∞ R) :
    roundRankThreePair n R (rankThreeHeatPrimitive hn t R) =
      ∫ r in 0..t, ∫ x, ‖rankThreeRotationHeat hn (Real.toNNReal r) R x‖^2 ∂round n := by
  rw [roundRankThreePair_comm R (rankThreeHeatPrimitive hn t R),
    rankThreeHeatPrimitive_representation hn ht hR hR]
  simp only [roundRankThreePair,real_inner_self_eq_norm_sq]

end YauGap.Geometry
