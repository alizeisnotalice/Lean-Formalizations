module

public import Gap.Angular.CommonW16CentralTrajectories

open MeasureTheory Filter Set InnerProductSpace
open scoped InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Recovery YauGap.Endpoint

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  {Q : CommonPhysicalSources hn p h s ι}

private theorem roundWeakCurl_norm_time_eq (W : smoothTensorLTwoSpace n)
    {t t' : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (ht' : 0 < t') (ht'₁ : t' ≤ 1) (he : t = t') :
    ‖roundWeakCurl hn W ht ht₁‖ = ‖roundWeakCurl hn W ht' ht'₁‖ := by
  subst t'
  rfl

set_option maxHeartbeats 1800000 in
/-- Interpret the common central weak curl at the physical Sobolev scale,
preserving its existing logarithmic-time square budget exactly. -/
theorem common_W16_central_curl (B : Transport.Range Q c C T) (hT₁ : T ≤ 1)
    {g : ℝ → Amb n → ℝ} {d : ℝ → Amb n → Amb n} (hG : ∀ t ∈ Ioc 0 T, VolumeHOne (g t) (d t))
    (hg : Measurable (Function.uncurry g)) (hd : Measurable (Function.uncurry d))
    (hgS : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s Q.scale t → g t x = 0)
    (hdS : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s Q.scale t → d t x = 0)
    (K : ℝ)
    (hZ : let Y := commonWeakCurlTrajectory hn h T 1 hT₁ (by norm_num) hG
          Integrable (fun t ↦ ‖Y (Real.log t)‖^2) (logTime T) ∧
          (∫ t,‖Y (Real.log t)‖^2 ∂logTime T) ≤ K) :
    let O := {r : ℝ | Real.exp r ≤ T}
    let ν := volume.restrict O
    ∃ Z : (r : ℝ) → rankThreeSobolevSpace n (Real.exp r),
      (∀ F : SmoothRankThreeFields n, Measurable (fun r ↦ ⟪Z r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ)) ∧
      (∀ r ∈ O, RankThreeDistributionSupported (Z r) {x | ‖x‖ = Real.sqrt n ∧
        |Real.log (Q.scale (Real.exp r) x)-Real.log s| ≤ Components.radius c C}) ∧
      (∀ r ∈ O, ∀ U : SmoothRankThreeFields n, ⟪Z r,rankThreeSobolevJet n (Real.exp r) U⟫_ℝ =
        ∫ x,normalTensorSobolevPair ρ (g (Real.exp r)) A (d (Real.exp r)) U.val x ∂round n) ∧
      MemLp (fun r ↦ ‖Z r‖) 2 ν ∧ (∫ r,‖Z r‖^2 ∂ν) ≤ K := by
  intro O ν
  let Y := commonWeakCurlTrajectory hn h T 1 hT₁ (by norm_num) hG
  let Z (r : ℝ) : rankThreeSobolevSpace n (Real.exp r) :=
    if hr : r ∈ O then roundWeakCurl hn (weakNormalChargeTensor hn h (hG (Real.exp r) ⟨Real.exp_pos _,hr⟩))
      (Real.exp_pos _) (hr.trans hT₁) else 0
  have hYP (r : ℝ) (hr : r ∈ O) (U : SmoothRankThreeFields n) :
      ⟪Z r,rankThreeSobolevJet n (Real.exp r) U⟫_ℝ =
      ∫ x,normalTensorSobolevPair ρ (g (Real.exp r)) A (d (Real.exp r)) U.val x ∂round n := by
    dsimp only [Z]
    rw [dite_eq_left hr]
    exact weakNormalCurl_pair hn h (hG _ ⟨Real.exp_pos _,hr⟩) _ _ U
  have hB (U : SmoothRankThreeFields n) :
      Measurable (fun r ↦ ⟪Z r,rankThreeSobolevJet n (Real.exp r) U⟫_ℝ) := by
    let f (t : ℝ) := ∫ x,normalTensorSobolevPair ρ (g t) A (d t) U.val x ∂round n
    have hf := normalTensorSobolevPair_integral_measurable h hg hd (smoothRankThree U)
    have he (r : ℝ) : ⟪Z r,rankThreeSobolevJet n (Real.exp r) U⟫_ℝ =
        if r ∈ O then f (Real.exp r) else 0 := by
      by_cases hr : r ∈ O
      · rw [ite_eq_left hr]
        exact hYP r hr U
      · simp only [Z,dite_eq_right hr,inner_zero_left,ite_eq_right hr]
    simp_rw [he]
    exact (hf.comp Real.measurable_exp).ite (measurableSet_le Real.measurable_exp measurable_const) measurable_const
  have hYC (r : ℝ) : ‖Z r‖ = ‖Y r‖ := by
    by_cases hr : r ∈ O
    · have hr' : Real.exp r ≤ T := hr
      simp only [Z,Y,dite_eq_left hr,dite_eq_left hr',commonWeakCurlTrajectory]
      exact roundWeakCurl_norm_time_eq _ _ _ _ _ (one_mul _).symm
    · have hr' : ¬ Real.exp r ≤ T := hr
      simp only [Z,Y,dite_eq_right hr,dite_eq_right hr',commonWeakCurlTrajectory,norm_zero]
  have hEq : (fun r ↦ ‖Y (Real.log (Real.exp r))‖^2) = (fun r ↦ ‖Z r‖^2) := by
    funext r
    exact (congrArg (fun q : ℝ ↦ ‖Y q‖^2) (Real.log_exp r)).trans (congrArg (fun q : ℝ ↦ q^2) (hYC r).symm)
  have hI : Integrable (fun r ↦ ‖Z r‖^2) ν := by
    have hi : Integrable (fun t ↦ ‖Y (Real.log t)‖^2) (ν.map Real.exp) := common_W16_logTime_map B.hT ▸ hZ.1
    have hi' := (Real.isOpenEmbedding_exp.measurableEmbedding.integrable_map_iff).1 hi
    change Integrable (fun r ↦ ‖Y (Real.log (Real.exp r))‖^2) ν at hi'
    rw [hEq] at hi'
    exact hi'
  refine ⟨Z,hB,?_,hYP,(memLp_two_iff_integrable_sq
    (rankThree_variable_norm_measurable Real.measurable_exp Real.exp_pos Z hB).aestronglyMeasurable).2 hI,?_⟩
  · intro r hr U hU
    have ht : Real.exp r ∈ Ioc 0 T := ⟨Real.exp_pos _,hr⟩
    rw [show Z r = roundWeakCurl hn (weakNormalChargeTensor hn h (hG _ ht)) ht.1 (ht.2.trans hT₁) by
      dsimp only [Z]; rw [dite_eq_left hr]]
    apply weakNormalCurl_support hn p h (hG _ ht) (hgS _ ht) (hdS _ ht) _ _ U
    intro x hx
    exact hU x ⟨hx.1,Components.support_radius B hx.2⟩
  · have he := hZ.2
    rw [common_W16_logTime_map B.hT,Real.isOpenEmbedding_exp.measurableEmbedding.integral_map] at he
    change (∫ r,‖Y (Real.log (Real.exp r))‖^2 ∂ν) ≤ K at he
    rw [hEq] at he
    exact he

end YauGap.Geometry
