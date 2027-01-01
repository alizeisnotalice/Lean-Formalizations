module
public import Gap.Recovery.ActualPhaseProjectionDual
public import Gap.Recovery.ActualPhaseSupportEnergy
public import Gap.Recovery.ActualPhaseCenterWeightSupport

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 3000000
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  {P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}

theorem actual_phase_projection_smoothing_cost
    (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    (hK : 0<K) (hj : j∈Finset.Icc 2 J)
    {W : ℕ→Amb (I k).dim→ℝ} (hW : ∀ i,Charge (W i))
    (hWrep : ∀ i,W i=ᵐ[weighted (I k).ρ] (P.Q i).weight)
    {i : ℕ} (hi : i∈P.indices) (hRange : Transport.Range (P.Q i) (1/8) 16 T)
    {t ε : ℝ} (ht : t∈Ioc 0 T) (ht₁ : t≤1) (hε : ε∈Ioc 0 1)
    (hsmall : ε*t≤1)
    (N : PhaseNormalSampling (I k).A)
    {a M : ℝ} (ha : 0<a) (hM : 0≤M)
    {m : Amb (I k).dim→ℝ} (hm : Measurable m) (hmB : ∀ x,|m x|≤M)
    (hmS : ∀ x,m x≠0→a<P.phaseWeight i t x)
    (Y : SmoothTangentRankThree (I k).dim) (hY : rankThreeCovariantHOne t Y.val≤1) :
    let hn : 0<(I k).dim := zero_lt_two.trans_le (I k).dim_ge
    let d := gradS ((amplitudeLevel i)⁻¹ • r.a k)
    |roundRankThreePair (I k).dim (phaseProjectedCharge (I k).ρ N m d)
        (Y.val-rankThreeRotationHeat hn (ε*t).toNNReal Y.val)|^2≤
      (60*Components.traceConstant 16*(M^2/(c j*(3/16:ℝ)^4)))*
        r.s k*ε^(49/100:ℝ)*phaseOriginalSupportEnergy P a i t := by
  intro hn d
  let n := (I k).dim
  let ρ := (I k).ρ
  let τ := weighted ρ
  let pair := (I k).pair
  let Z := Y.val-rankThreeRotationHeat hn (ε*t).toNNReal Y.val
  let S := phaseOriginalSupport P a i t
  let R := centralBand (1/8) 16 (r.s k) (P.Q i).scale t
  let b := c j*(3/16:ℝ)^4
  let H := M^2/b
  have hb : 0<b := mul_pos (hc j) (by norm_num)
  have hH : 0≤H := div_nonneg (sq_nonneg _) hb.le
  have hZ : ContDiff ℝ ∞ Z := (smoothTangentRankThree Y).1.sub
    (rankThreeRotationHeat_contDiff hn (ε*t).toNNReal (smoothTangentRankThree Y).1)
  have hd : Continuous d := (contDiff_gradS ((r.smooth k).2.1.const_smul (amplitudeLevel i)⁻¹)).continuous
  have hdT (x : Amb n) (hx : ‖x‖=Real.sqrt n) : ⟪d x,x⟫_ℝ=0 := proj_tangent hn hx _
  have hS : MeasurableSet S := phaseOriginalSupport_measurable (P:=P) a i t
  have hR : MeasurableSet R := Transport.band_measurable (P.Q i) (r.scale_pos k).le (1/8) 16 t
  have hRow := actual_phase_projected_pair_square hn (p k) pair N hm hM (fun x _=>hmB x) hd hdT hS
    (ae_of_all _ fun x hx=>hmS x hx) hZ.continuous
  change _≤(∫ x in S,ρ x*m x^2*‖Z x‖^2 ∂round n)*phaseOriginalSupportEnergy P a i t at hRow
  have hSupp := P.phase_window_support (recoveryWWindow K) (recovery_phase_windows_bounds hK).1 hj
  have hSinR : S⊆R := by
    intro x hx
    have hp : 0<(recoveryWWindow K).value (P.ctx i t x) := by
      simpa only [recoveryWWindow_eq,RecoveryRetainedSelection.phaseWeight] using ha.trans (show a<P.phaseWeight i t x from hx)
    exact (hSupp.1 i hi t x hp).2
  have hWlow : ∀ᵐ x ∂τ,x∈S→b≤(P.Q i).weight x := ae_of_all _ fun x hx=>
    hSupp.2 i hi t x (by
      simpa only [recoveryWWindow_eq,RecoveryRetainedSelection.phaseWeight] using ha.trans (show a<P.phaseWeight i t x from hx))
  obtain ⟨M',hM'⟩ := (hW i).bdd
  obtain ⟨CZ,hCZ⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn hZ.continuous.continuousOn
  let _ : IsProbabilityMeasure τ := pair.2.2.1.1
  have hGm : Measurable (fun x=>m x^2*‖Z x‖^2) := (hm.pow_const 2).mul (hZ.continuous.norm.measurable.pow_const 2)
  have hGi : Integrable (fun x=>m x^2*‖Z x‖^2) τ := by
    apply Integrable.of_bound hGm.aestronglyMeasurable (M^2*(max 0 CZ)^2)
    filter_upwards [pair.2.2.1.2.1] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hmB x) 2)
      (pow_le_pow_left₀ (norm_nonneg _) ((hCZ x (mem_sphere_zero_iff_norm.mpr hx)).trans (le_max_right _ _)) 2)
      (sq_nonneg _) (sq_nonneg _)
  have hWi : Integrable (fun x=>W i x*‖Z x‖^2) τ := by
    apply Integrable.of_bound ((hW i).meas.mul (hZ.continuous.norm.measurable.pow_const 2)).aestronglyMeasurable
      (max 0 M'*(max 0 CZ)^2)
    filter_upwards [pair.2.2.1.2.1] with x hx
    change ‖W i x*‖Z x‖^2‖≤_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤‖Z x‖^2 from sq_nonneg _)]
    exact mul_le_mul ((hM' x hx).trans (le_max_right _ _))
      (pow_le_pow_left₀ (norm_nonneg _) ((hCZ x (mem_sphere_zero_iff_norm.mpr hx)).trans (le_max_right _ _)) 2)
      (sq_nonneg _) (le_max_left _ _)
  have hWt : (fun x=>W i x*‖Z x‖^2)=ᵐ[τ] fun x=>(P.Q i).weight x*‖Z x‖^2 :=
    (hWrep i).mono fun x hx=>by dsimp only;rw [hx]
  have hInt : (∫ x in S,ρ x*m x^2*‖Z x‖^2 ∂round n)=∫ x in S,m x^2*‖Z x‖^2 ∂τ := by
    rw [← integral_indicator hS,← integral_indicator hS,weighted_integral_eq_mul pair]
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by by_cases hxS:x∈S <;> simp [hxS,mul_assoc,ρ]
  have hGate : (∫ x in S,m x^2*‖Z x‖^2 ∂τ)≤
      H*(∫ x in R,(P.Q i).weight x*‖Z x‖^2 ∂τ) := by
    rw [← integral_congr_ae (ae_restrict_of_ae hWt),← integral_indicator hS,← integral_indicator hR,← integral_const_mul]
    apply integral_mono_ae (hGi.indicator hS) ((hWi.indicator hR).const_mul _)
    filter_upwards [pair.2.2.1.2.1,hWrep i,hWlow] with x hx hEq hlow
    by_cases hxS:x∈S
    · rw [Set.indicator_of_mem hxS,Set.indicator_of_mem (hSinR hxS),← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hbW : b≤W i x := by rw [hEq];exact hlow hxS
      have hM2 := pow_le_pow_left₀ (abs_nonneg _) (hmB x) 2
      rw [sq_abs] at hM2
      have hB := mul_le_mul_of_nonneg_left hbW hH
      rw [show H*b=M^2 by unfold H;field_simp [hb.ne']] at hB
      exact hM2.trans hB
    · rw [Set.indicator_of_notMem hxS]
      by_cases hxR:x∈R
      · rw [Set.indicator_of_mem hxR];exact mul_nonneg hH (mul_nonneg ((hW i).pos x hx) (sq_nonneg _))
      · simp [hxR]
  have hTr := actual_phase_heat_difference_trace hRange ht hε hsmall (tangentRankThreeForget n Y)
    (smoothTangentRankThree Y).2
  change (∫ x in R,(P.Q i).weight x*‖Z x‖^2 ∂τ)≤_ at hTr
  rw [rankThreeSobolevJet_norm ht.1.le] at hTr
  have hY₂ : rankThreeCovariantHOne t Y.val^2≤1 := by
    have h := pow_le_pow_left₀ (show 0≤rankThreeCovariantHOne t Y.val from Real.sqrt_nonneg _) hY 2
    simpa only [one_pow] using h
  have hJ : rankThreeRoundH1 t Y.val^2≤10 :=
    (phase_rankThree_covariant_controls_rotation hn ht.1 ht₁ Y).1.trans
      ((mul_le_mul_of_nonneg_left hY₂ (by norm_num : (0:ℝ)≤10)).trans_eq (mul_one _))
  change rankThreeRoundH1 t (tangentRankThreeForget n Y).val^2≤10 at hJ
  have hConst : 0≤6*Components.traceConstant 16*r.s k*ε^(49/100:ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Components.traceConstant_nonneg (by norm_num))) (r.scale_pos k).le)
      (Real.rpow_nonneg hε.1.le _)
  have hTr' := hTr.trans (mul_le_mul_of_nonneg_left hJ hConst)
  rw [hInt] at hRow
  refine hRow.trans (mul_le_mul_of_nonneg_right (hGate.trans (mul_le_mul_of_nonneg_left hTr' hH))
    (phaseOriginalSupportEnergy_nonneg (P:=P) a i t) |>.trans_eq ?_)
  unfold H b
  ring

end YauGap.Recovery
