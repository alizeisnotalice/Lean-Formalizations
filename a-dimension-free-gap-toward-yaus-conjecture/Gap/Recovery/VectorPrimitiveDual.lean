module

public import Gap.Recovery.RotationTimeKernel
public import Gap.Recovery.VectorTimeIntegratedDual
public import Gap.Geometry.TensorHeatJensen
public import Gap.Angular.ScalarChargeHeat

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Interval ENNReal

variable {n : ℕ}

theorem roundVectorPair_timeIntegral {t : ℝ} (ht : 0 ≤ t)
    {G : ℝ → Amb n → Amb n} (hG : Continuous (Function.uncurry G))
    {W : Amb n → Amb n} (hW : Continuous W) :
    roundVectorPair n (fun x => ∫ r in 0..t,G r x) W =
      ∫ r in 0..t,roundVectorPair n (G r) W := by
  let P := fun p : Amb n × ℝ => ⟪G p.2 p.1,W p.1⟫_ℝ
  have hP : Continuous P := (hG.comp continuous_swap).inner (hW.comp continuous_fst)
  change (∫ x, ⟪(∫ r in 0..t,G r x),W x⟫_ℝ ∂round n) = _
  simp only [intervalIntegral.integral_of_le ht]
  change _ = ∫ r,∫ x,P (x,r) ∂round n ∂volume.restrict (Ioc 0 t)
  rw [← integral_integral_swap (joint_integrable_round_time hP)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  let L := innerSL ℝ (W x)
  have hC : Continuous (fun r => G r x) := hG.comp (continuous_id.prodMk continuous_const)
  calc
    _ = L (∫ r,G r x ∂volume.restrict (Ioc 0 t)) := real_inner_comm _ _
    _ = ∫ r,L (G r x) ∂volume.restrict (Ioc 0 t) := (L.integral_comp_comm (hC.intervalIntegrable 0 t).1).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun r => by
        change ⟪W x,G r x⟫_ℝ = ⟪G r x,W x⟫_ℝ
        exact real_inner_comm _ _

theorem interval_normSq_integral_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {t : ℝ} (ht : 0 < t) {f : ℝ → G} (hf : Continuous f) :
    ‖(∫ r in 0..t,f r)‖^2 ≤ t*(∫ r in 0..t,‖f r‖^2) := by
  let μ := volume.restrict (Ioc 0 t)
  let : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Ioc 0 t
  have hm : ∫ r : ℝ, (1 : ℝ) ∂μ = t := by
    rw [integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,sub_zero,
      ENNReal.toReal_ofReal ht.le,smul_eq_mul,mul_one]
  have hi : Integrable (fun r => ‖f r‖) μ := (hf.norm.intervalIntegrable 0 t).1
  have hj : Integrable (fun r => ‖f r‖^2) μ := ((hf.norm.pow 2).intervalIntegrable 0 t).1
  have hk : (∫ r : ℝ, t⁻¹ ∂μ) = 1 := by
    have he : (∫ r : ℝ, t⁻¹*(1 : ℝ) ∂μ) = 1 := by
      rw [integral_const_mul,hm,inv_mul_cancel₀ ht.ne']
    simpa only [mul_one] using he
  have hJ := weighted_square_jensen (μ := μ) (k := fun _ => t⁻¹) (f := fun r => ‖f r‖)
    (integrable_const _) (ae_of_all _ fun _ => inv_nonneg.mpr ht.le) hk (hi.const_mul _) (hj.const_mul _)
  rw [integral_const_mul,integral_const_mul] at hJ
  let a := ∫ r,‖f r‖ ∂μ
  let b := ∫ r,‖f r‖^2 ∂μ
  have hQ : (a/t)^2 ≤ (t*b)/t^2 := by
    calc
      _ = (t⁻¹*a)^2 := by rw [div_eq_mul_inv,mul_comm]
      _ ≤ t⁻¹*b := hJ
      _ = _ := by field_simp
  rw [div_pow] at hQ
  have hB : a^2 ≤ t*b := (div_le_div_iff_of_pos_right (sq_pos_of_pos ht)).mp hQ
  rw [intervalIntegral.integral_of_le ht.le,intervalIntegral.integral_of_le ht.le]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans hB

private theorem round_vector_heatL2_contraction (hn : 0 < n) (t : NNReal)
    {W : Amb n → Amb n} (hW : Continuous W) :
    (∫ x, ‖vectorRotationHeat hn t W x‖^2 ∂round n) ≤ ∫ x, ‖W x‖^2 ∂round n := by
  have hm : (∫ x, scalarRotationHeat hn t (fun y => ‖W y‖^2) x ∂round n) =
      ∫ x, ‖W x‖^2 ∂round n := scalarRotationHeat_mean hn t (hW.norm.pow 2)
  rw [← hm]
  have hVol := isotropic_round_stress hn
  let f := fun (x : Amb n) (T : End n) => ‖W (T x)‖^2
  have hf : Continuous (Function.uncurry f) := ((hW.norm.pow 2).comp (continuous_snd.clm_apply continuous_fst))
  have hQ : Continuous (scalarRotationHeat hn t (fun x => ‖W x‖^2)) :=
    (rotationHeat_compact_param hn t).continuous_integral hf
  exact integral_mono
    (hVol.integrable ((vectorRotationHeat_continuous hn t hW).norm.pow 2))
    (hVol.integrable hQ) (vectorRotationHeat_normSq hn t hW)

private theorem round_vector_timeIntegral_normSq (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {G : ℝ → Amb n → Amb n} (hG : Continuous (Function.uncurry G)) :
    (∫ x,‖(∫ r in 0..t,G r x)‖^2 ∂round n) ≤ t*(∫ r in 0..t,∫ x,‖G r x‖^2 ∂round n) := by
  let P := fun p : Amb n × ℝ => ‖G p.2 p.1‖^2
  have hP : Continuous P := (hG.comp continuous_swap).norm.pow 2
  let μ := volume.restrict (Ioc 0 t)
  let : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Ioc 0 t
  have hp : Smoothing.CompactParam μ (id : ℝ → ℝ) :=
    ⟨aestronglyMeasurable_id,Icc 0 t,isCompact_Icc,
      (ae_restrict_mem measurableSet_Ioc).mono fun _ hr => Ioc_subset_Icc_self hr⟩
  have hG' : Continuous (fun p : Amb n × ℝ => G p.2 p.1) := hG.comp continuous_swap
  have hI : Continuous (fun x : Amb n => ∫ r in 0..t,G r x) := by
    have hh := hp.continuous_integral (f := fun x r => G r x) hG'
    simpa only [id_eq,intervalIntegral.integral_of_le ht.le] using hh
  have hJ : Continuous (fun x : Amb n => ∫ r in 0..t,P (x,r)) := by
    have hh := hp.continuous_integral (f := fun x r => P (x,r)) hP
    simpa only [id_eq,intervalIntegral.integral_of_le ht.le] using hh
  have hVol := isotropic_round_stress hn
  have hb (x : Amb n) : ‖(∫ r in 0..t,G r x)‖^2 ≤ t*(∫ r in 0..t,P (x,r)) :=
    interval_normSq_integral_le ht (hG.comp (continuous_id.prodMk continuous_const))
  have h := integral_mono (hVol.integrable (hI.norm.pow 2)) (hVol.integrable (hJ.const_mul t)) hb
  rw [integral_const_mul] at h
  simp only [intervalIntegral.integral_of_le ht.le] at h ⊢
  rw [integral_integral_swap (joint_integrable_round_time hP)] at h
  exact h

set_option maxHeartbeats 700000 in
/-- The exact integrated one-form heat duality used in the angular bound.
The cost is any certified upper bound for the squared negative norm of
the smooth charge at this scale. -/
theorem actual_vector_integrated_heat_dual (hn : 0 < n) {t C : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    {R : Amb n → Amb n} (hR : ContDiff ℝ ∞ R)
    (hTan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪R x,x⟫_ℝ = 0)
    (hDual : ∀ W : Amb n → Amb n, ContDiff ℝ ∞ W →
      (∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪W x,x⟫_ℝ = 0) →
      (roundVectorPair n R W)^2 ≤ C*(∫ x,t⁻¹*‖W x‖^2+hsSq (covD W x) ∂round n)) :
    (∫ r in 0..t, ∫ x, ‖vectorRotationHeat hn (Real.toNNReal r) R x‖^2 ∂round n) ≤ (3/2)*C := by
  let Q := fun r W => vectorRotationHeat hn (Real.toNNReal r) W
  let Y := fun r : ℝ => Q r R
  let G := fun r : ℝ => Q (2*r) R
  let F := fun x => ∫ r in 0..t,G r x
  have hY : Continuous (Function.uncurry Y) := vectorRotationHeat_joint_continuous hn hR.continuous
  let A := fun p : ℝ × Amb n => (2*p.1,p.2)
  have hA : Continuous A := (continuous_const.mul continuous_fst).prodMk continuous_snd
  have hG : Continuous (Function.uncurry G) := hY.comp hA
  have hF : ContDiff ℝ ∞ F := by
    have he (x : Amb n) : F x = (2 : ℝ)⁻¹ • ∫ r in 0..(2*t),Q r R x := by
      have hh := intervalIntegral.integral_comp_mul_left (fun r => Q r R x)
        (a := 0) (b := t) (c := 2) (by norm_num)
      simpa only [mul_zero] using hh
    rw [funext he]
    let k := fun (x : Amb n) (T : End n) => T.adjoint (R (T x))
    have hk : ContDiff ℝ ∞ (Function.uncurry k) := rotationVector_contDiff_param hR
    exact (intervalIntegral_rotationHeat_contDiff hn (by positivity) hk).const_smul _
  have hFT (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) : ⟪F x,x⟫_ℝ = 0 := by
    let L := innerSL ℝ x
    have hCx : Continuous (fun r => G r x) := hG.comp (continuous_id.prodMk continuous_const)
    rw [real_inner_comm]
    change L (∫ r in 0..t,G r x) = 0
    rw [← L.intervalIntegral_comp_comm (hCx.intervalIntegrable 0 t)]
    have he : (fun r => L (G r x)) = fun _ => (0 : ℝ) := by
      funext r
      change ⟪x,G r x⟫_ℝ = 0
      rw [real_inner_comm (G r x) x]
      exact vectorRotationHeat_tangent hn _ hR.continuous hTan hx
    rw [he,intervalIntegral.integral_zero]
  have hQ (r : ℝ) (hr : 0 ≤ r) : G r = Q r (Y r) := by
    funext x
    change vectorRotationHeat hn (Real.toNNReal (2*r)) R x =
      vectorRotationHeat hn (Real.toNNReal r) (vectorRotationHeat hn (Real.toNNReal r) R) x
    rw [two_mul,Real.toNNReal_add hr hr,vectorRotationHeat_semigroup hn _ _ hR.continuous]
  have hS (W : Amb n → Amb n) (hW : Continuous W) :
      roundVectorPair n F W = ∫ r in 0..t, roundVectorPair n (Y r) (Q r W) := by
    rw [roundVectorPair_timeIntegral ht.le hG hW]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ht.le] at hr
    change roundVectorPair n (G r) W = roundVectorPair n (Y r) (Q r W)
    rw [hQ r hr.1]
    exact (roundVectorPair_heat_selfAdjoint hn _ (vectorRotationHeat_continuous hn _ hR.continuous) hW).symm
  let B := ∫ r in 0..t,∫ x, ‖Y r x‖^2 ∂round n
  have hP : roundVectorPair n R F = B := by
    rw [roundVectorPair_comm,hS R hR.continuous]
    simp only [B,roundVectorPair,← real_inner_self_eq_norm_sq]
    rfl
  have hGrad := actual_vector_heat_time_dual hn hF hFT ht.le Y hY (fun W hW => hS W hW.continuous)
  have hMass : (∫ x,‖F x‖^2 ∂round n) ≤ t*B := by
    refine (round_vector_timeIntegral_normSq hn ht hG).trans (mul_le_mul_of_nonneg_left ?_ ht.le)
    have hGa : Continuous (fun r : ℝ => ∫ x,‖G r x‖^2 ∂round n) :=
      (Smoothing.round_param n).continuous_integral (f := fun r x => ‖G r x‖^2) (hG.norm.pow 2)
    have hYa : Continuous (fun r : ℝ => ∫ x,‖Y r x‖^2 ∂round n) :=
      (Smoothing.round_param n).continuous_integral (f := fun r x => ‖Y r x‖^2) (hY.norm.pow 2)
    apply intervalIntegral.integral_mono_on (μ := volume) ht.le
      (hGa.intervalIntegrable 0 t) (hYa.intervalIntegrable 0 t)
    intro r hr
    change (∫ x,‖G r x‖^2 ∂round n) ≤ ∫ x,‖Y r x‖^2 ∂round n
    rw [hQ r hr.1]
    exact round_vector_heatL2_contraction hn _ (vectorRotationHeat_continuous hn _ hR.continuous)
  have hInts : Integrable (fun x => hsSq (covD F x)) (round n) :=
    (isotropic_round_stress hn).integrable
      (((LinearMap.continuous_of_finiteDimensional
        (Geometry.tensorCoordinates : End n →ₗ[ℝ] TensorCoordinates n)).comp
          (contDiff_covD hF).continuous).norm.pow 2)
  have hIntF : Integrable (fun x => ‖F x‖^2) (round n) :=
    (isotropic_round_stress hn).integrable (hF.continuous.norm.pow 2)
  have hGrad' : (∫ x, ‖F x‖^2+hsSq (covD F x) ∂round n) ≤ (1/2)*B := hGrad
  have hG' : (∫ x, hsSq (covD F x) ∂round n) ≤ (1/2)*B := by
    rw [integral_add hIntF hInts] at hGrad'
    linarith only [hGrad',integral_nonneg (μ := round n) fun x : Amb n => sq_nonneg (‖F x‖)]
  have hM' : t⁻¹*(∫ x,‖F x‖^2 ∂round n) ≤ B := by
    have hh := mul_le_mul_of_nonneg_left hMass (inv_nonneg.mpr ht.le)
    rwa [← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul] at hh
  have hD := hDual F hF hFT
  rw [hP,integral_add (hIntF.const_mul _) hInts,integral_const_mul] at hD
  have hCD := mul_le_mul_of_nonneg_left (add_le_add hM' hG') hC
  have hBD : B^2 ≤ (3/2)*C*B := hD.trans (hCD.trans_eq (by ring))
  change B ≤ (3/2)*C
  by_contra! hnot
  have hp : 0 < B := lt_of_le_of_lt (by positivity) hnot
  nlinarith only [hBD,mul_pos (sub_pos.mpr hnot) hp]

end YauGap.Recovery
