module

public import Gap.Recovery.RoundHeatGenerator

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Metric Selection Moving YauGap.Limit
open scoped InnerProductSpace ContDiff Topology

set_option maxHeartbeats 600000 in
/-- A positive-time orbit of any L² datum solves the actual weak heat
equation. A strictly earlier positive-time slice supplies smooth
initial data without asking for any regularity of the original datum. -/
theorem roundHeatOperator_weakDerivative_of_Lp {n : ℕ} (hn : 0 < n) {K : RoundKernel n}
    (hK : IsRoundHeatKernel K) (hLap : RoundHeatJointLaplacian K)
    (f : Lp ℝ 2 (round n)) (φ : SmoothSphereTests n) {t : ℝ} (ht : 0 < t) :
    let v := smoothRoundH2 (round n) (round_support n) φ.val (SmoothSphereTests.smooth φ)
    HasDerivAt (fun r => ⟪roundH2Value v, roundHeatOperator hK r f⟫_ℝ)
      (-⟪roundH2D n v, roundHeatOperator hK t f⟫_ℝ) t := by
  let P := roundHeatOperator hK
  let v := smoothRoundH2 (round n) (round_support n) φ.val (SmoothSphereTests.smooth φ)
  let s := t / 2
  have hs : 0 < s := half_pos ht
  have hst : s < t := by dsimp [s]; linarith
  let F := heatApply K s f
  let hF := roundHeatL2_smooth hK hs f
  let g : SmoothSphereTests n := ⟨F, hF⟩
  let w := smoothRoundH2 (round n) (round_support n) F hF
  have hw : roundH2Value w = P s f := by
    have hw' : roundH2Value w = roundHeatL2 hK hs f := (roundHeatL2_eq_toLp hK hs f).symm
    simpa [P, roundHeatOperator, hs] using hw'
  have hShift (r : ℝ) (hr : s < r) : P (r-s) (roundH2Value w) = P r f := by
    have he := congrArg (fun L : Lp ℝ 2 (round n) →L[ℝ] Lp ℝ 2 (round n) => L f)
      (roundHeatOperator_comp hn hK hLap hs.le (sub_nonneg.mpr hr.le))
    change P (r-s+s) f = P (r-s) (P s f) at he
    rw [sub_add_cancel] at he
    rw [hw, he]
  have hDeriv : HasDerivAt (fun r => ⟪roundH2Value v, P r (roundH2Value w)⟫_ℝ)
      (-⟪roundH2D n v, P (t-s) (roundH2Value w)⟫_ℝ) (t-s) :=
    roundHeatOperator_weakDerivative hn hK hLap g φ (sub_pos.mpr hst)
  have hLocal : (fun r => ⟪roundH2Value v, P r f⟫_ℝ) =ᶠ[𝓝 t]
      fun r => ⟪roundH2Value v, P (r-s) (roundH2Value w)⟫_ℝ := by
    filter_upwards [Ioi_mem_nhds hst] with r hr
    exact congrArg (fun g => ⟪roundH2Value v, g⟫_ℝ) (hShift r hr).symm
  exact ((hDeriv.comp_sub_const t s).congr_of_eventuallyEq hLocal).congr_deriv
    (congrArg (fun g => -⟪roundH2D n v, g⟫_ℝ) (hShift t hst))

/-- The physical L² heat Laplace integral is the physical shifted volume
resolvent on its whole datum space. -/
theorem roundHeatOperator_Laplace_resolvent {n : ℕ} (hn : 0 < n) {K : RoundKernel n}
    (hK : IsRoundHeatKernel K) (hLap : RoundHeatJointLaplacian K)
    {a : ℝ} (ha : 0 < a) (f : Lp ℝ 2 (round n)) :
    ∃ z : RoundDomain n, shiftedRoundLoad a 1 z = f ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-a * t) • roundHeatOperator hK t f) = roundH2Value z := by
  let u := fun t => roundHeatOperator hK t f
  have hCont := roundHeatOperator_continuousOn hn hK f
  obtain ⟨z, hz, hzLap⟩ := round_heatLaplace_weak_resolvent hn ha u ‖f‖
    ((hCont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    (fun t _ => roundHeatOperator_norm_apply_le hK t f)
    (hCont 0 le_rfl) (fun φ _ ht => roundHeatOperator_weakDerivative_of_Lp hn hK hLap f φ ht)
  refine ⟨z, hz.trans ?_, hzLap⟩
  simp [u, roundHeatOperator]

/-- Markov contraction holds pointwise on the sphere for essentially
bounded data using the genuine kernel integral. -/
theorem round_heatKernel_apply_abs_le_ae {n : ℕ} {K : RoundKernel n} (hK : IsRoundHeatKernel K)
    (f : Lp ℝ 2 (round n)) (B : ℝ) (hF : ∀ᵐ y ∂round n, |f y| ≤ B)
    {t : ℝ} (ht : 0 < t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    |heatApply K t f x| ≤ B := by
  let S := sphere (0 : Amb n) (Real.sqrt n)
  have hs : ∀ᵐ x ∂round n, x ∈ S := by
    simpa only [S, mem_sphere, dist_zero_right] using round_support n
  have hC : Continuous (K t x) := (hK.1 t ht).continuous.comp (continuous_const.prodMk continuous_id)
  have hInt := integrable_smul_of_continuousOn_compact_support
    (isCompact_sphere (0 : Amb n) _) hs hC.continuousOn ((Lp.memLp f).integrable (by norm_num))
  have hInt' : Integrable (fun y => K t x y * f y) (round n) := by
    simpa only [smul_eq_mul, mul_comm] using hInt
  rw [heatApply, ite_eq_right ht.ne', ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hLe : ∀ᵐ y ∂round n, ‖K t x y * f y‖ ≤ K t x y * B := by
    filter_upwards [round_support n, hF] with y hy hb
    have hp : 0 ≤ K t x y := (hK.2.1 t ht x y hx hy).1.le
    rw [norm_mul, Real.norm_of_nonneg hp, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hb hp
  calc
    _ ≤ ∫ y, K t x y * B ∂round n :=
      integral_mono_ae hInt'.norm ((round_integrable_of_continuous hC).mul_const B) hLe
    _ = B := by rw [integral_mul_const, hK.2.2.1 t ht x hx, one_mul]

/-- The joint regularity used to choose measurable scalar representatives
for the L² heat orbits. Only the physical sphere is involved. -/
def RoundHeatJointContinuous {n : ℕ} (K : RoundKernel n) : Prop :=
  ∀ f : Lp ℝ 2 (round n),
    ContinuousOn (fun p : ℝ × Amb n => heatApply K p.1 f p.2)
      (Ioi (0 : ℝ) ×ˢ {x | ‖x‖ = Real.sqrt n})

theorem roundHeatJointContinuous_of_joint_smooth {n : ℕ} (K : RoundKernel n)
    (hJoint : ContDiffOn ℝ ∞ (fun p : (ℝ × Amb n) × Amb n => K p.1.1 p.1.2 p.2)
      ((Ioi (0 : ℝ) ×ˢ univ) ×ˢ univ)) : RoundHeatJointContinuous K := by
  intro f
  exact (contDiffOn_roundHeatApply_of_integrable K hJoint
    ((Lp.memLp f).integrable (by norm_num)) (Lp.stronglyMeasurable f).measurable).continuousOn.mono
    (Set.prod_mono_right (subset_univ _))

/-- A bounded jointly measurable representative of the heat field, agreeing
with the physical integral at every positive time on the sphere. -/
theorem exists_roundHeat_field {n : ℕ} {K : RoundKernel n}
    (hK : IsRoundHeatKernel K)
    (hJoint : RoundHeatJointContinuous K)
    (f : Lp ℝ 2 (round n)) {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ᵐ y ∂round n, |f y| ≤ B) :
    ∃ g : ℝ × Amb n → ℝ, Measurable g ∧ (∀ t x, |g (t,x)| ≤ B) ∧
      (∀ t > 0, ∀ x : Amb n, ‖x‖ = Real.sqrt n → g (t,x) = heatApply K t f x) ∧
      (∀ t > 0, roundHeatOperator hK t f =ᵐ[round n] fun x => g (t,x)) := by
  classical
  let S : Set (ℝ × Amb n) := Ioi (0 : ℝ) ×ˢ {x | ‖x‖ = Real.sqrt n}
  let F : ℝ × Amb n → ℝ := fun p => heatApply K p.1 f p.2
  let g : ℝ × Amb n → ℝ := S.indicator F
  have hSphere : MeasurableSet {x : Amb n | ‖x‖ = Real.sqrt n} :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  have hGCont : ContinuousOn F S := hJoint f
  have hMeas : Measurable g := by
    have h : Measurable (S.piecewise F (fun _ => (0 : ℝ))) :=
      hGCont.measurable_piecewise continuous_const.continuousOn (measurableSet_Ioi.prod hSphere)
    convert h using 1
    funext p
    by_cases hp : p ∈ S <;> simp [g, Set.piecewise, hp]
  have hBound (t : ℝ) (x : Amb n) : |g (t,x)| ≤ B := by
    by_cases hp : (t,x) ∈ S
    · rw [show g (t,x) = heatApply K t f x from indicator_of_mem hp _]
      exact round_heatKernel_apply_abs_le_ae hK f B hF hp.1 hp.2
    · rw [show g (t,x) = 0 from indicator_of_notMem hp _, abs_zero]
      exact hB
  have hEq (t : ℝ) (ht : 0 < t) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      g (t,x) = heatApply K t f x := indicator_of_mem (show (t,x) ∈ S from ⟨ht,hx⟩) F
  refine ⟨g, hMeas, hBound, hEq, ?_⟩
  intro t ht
  have hu : roundHeatOperator hK t f = roundHeatL2 hK ht f := by simp [roundHeatOperator, ht]
  rw [hu]
  filter_upwards [roundHeatL2_ae hK ht f, round_support n] with x hx hs
  exact hx.trans (hEq t ht x hs).symm

/-- The pointwise form of the physical Laplace resolvent for a bounded
measurable L² datum. The exact time integral uses the genuine kernel. -/
theorem roundHeatOperator_Laplace_resolvent_ae {n : ℕ} (hn : 0 < n) {K : RoundKernel n}
    (hK : IsRoundHeatKernel K) (hLap : RoundHeatJointLaplacian K)
    (hJoint : RoundHeatJointContinuous K)
    {a : ℝ} (ha : 0 < a) (f : Lp ℝ 2 (round n)) {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ᵐ y ∂round n, |f y| ≤ B) :
    ∃ z : RoundDomain n, shiftedRoundLoad a 1 z = f ∧
      roundH2Value z =ᵐ[round n] fun x =>
        ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) * heatApply K t f x := by
  classical
  let u := fun t => roundHeatOperator hK t f
  have hCont := roundHeatOperator_continuousOn hn hK f
  obtain ⟨g, hMeas, hBound, hEq, hRep₀⟩ := exists_roundHeat_field hK hJoint f hB hF
  have hRep : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), u t =ᵐ[round n] fun x => g (t,x) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hRep₀ t ht
  obtain ⟨z, hz, hzLap⟩ := round_heatLaplace_weak_resolvent_ae hn ha u g ‖f‖ B
    ((hCont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    (fun t _ => roundHeatOperator_norm_apply_le hK t f)
    (hCont 0 le_rfl) (fun φ _ ht => roundHeatOperator_weakDerivative_of_Lp hn hK hLap f φ ht)
    hMeas hBound hRep
  refine ⟨z, hz.trans (by simp [u, roundHeatOperator]), hzLap.trans ?_⟩
  apply (round_support n).mono
  intro x hx
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [hEq t ht x hx]

end YauGap.Recovery
