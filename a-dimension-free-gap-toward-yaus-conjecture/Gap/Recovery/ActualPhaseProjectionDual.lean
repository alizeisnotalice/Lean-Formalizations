module
public import Gap.Recovery.ActualPhaseResidualPair
public import Gap.Recovery.ActualPhaseHeatDifferenceTrace
public import Gap.Geometry.RankThreeStabilizer

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 3000000
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

/-- The original physical intrinsic dual norm for fully tangent tensor
tests, not a rank-one reduction or a volume L² norm. -/
def phaseProjectedDualNorm (t : ℝ) (U : Amb n→RankThree n) : ℝ :=
  sSup {v | ∃ Y : SmoothTangentRankThree n,rankThreeCovariantHOne t Y.val≤1 ∧
    v=|roundRankThreePair n U Y.val|}

theorem phaseProjectedDualNorm_nonneg (t : ℝ) (U : Amb n→RankThree n) :
    0≤phaseProjectedDualNorm t U :=
  Real.sSup_nonneg (fun v hv=>by obtain ⟨Y,hY,rfl⟩:=hv;positivity)

theorem phaseProjectedDualNorm_sq_le {t B : ℝ} (hB : 0≤B) {U : Amb n→RankThree n}
    (h : ∀ Y : SmoothTangentRankThree n,rankThreeCovariantHOne t Y.val≤1→
      |roundRankThreePair n U Y.val|^2≤B) :
    phaseProjectedDualNorm t U^2≤B := by
  have hSup : phaseProjectedDualNorm t U≤Real.sqrt B := by
    apply Real.sSup_le
    · rintro v ⟨Y,hY,rfl⟩
      exact (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
        ((h Y hY).trans_eq (Real.sq_sqrt hB).symm)
    · exact Real.sqrt_nonneg _
  exact (pow_le_pow_left₀ (phaseProjectedDualNorm_nonneg t U) hSup 2).trans_eq (Real.sq_sqrt hB)

theorem phase_rankThree_covariant_controls_rotation (hn : 0<n) {t : ℝ}
    (ht : 0<t) (ht₁ : t≤1) (Y : SmoothTangentRankThree n) :
    rankThreeRoundH1 t Y.val^2≤10*rankThreeCovariantHOne t Y.val^2 ∧
      (∫ x,‖Y.val x‖^2 ∂round n)≤t*rankThreeCovariantHOne t Y.val^2 := by
  have hY := (smoothTangentRankThree Y).1
  let G := ∫ x,rankThreeGradientSq Y.val x ∂round n
  let V := ∫ x,‖Y.val x‖^2 ∂round n
  have hG0 : 0≤G := integral_nonneg fun x=>by unfold rankThreeGradientSq;positivity
  have hV0 : 0≤V := integral_nonneg fun _=>sq_nonneg _
  have hGi : Integrable (fun x=>rankThreeGradientSq Y.val x) (round n) :=
    round_integrable_of_continuous (rankThreeGradientSq_continuous hY)
  have hVi : Integrable (fun x=>‖Y.val x‖^2) (round n) :=
    round_integrable_of_continuous (hY.continuous.norm.pow 2)
  have hCov : rankThreeCovariantHOne t Y.val^2=G+t⁻¹*V := by
    unfold rankThreeCovariantHOne
    rw [integral_add hGi (hVi.const_mul _),integral_const_mul,Real.sq_sqrt]
    exact add_nonneg hG0 (mul_nonneg (inv_nonneg.mpr ht.le) hV0)
  have hJi := round_integrable_of_continuous ((rankThreeJet_continuous hY).norm.pow 2)
  have hJet : (∫ x,‖rankThreeJet Y.val x‖^2 ∂round n)≤G+9*V := by
    change _≤(∫ x,rankThreeGradientSq Y.val x ∂round n)+9*(∫ x,‖Y.val x‖^2 ∂round n)
    rw [← integral_const_mul,← integral_add hGi (hVi.const_mul 9)]
    apply integral_mono_ae hJi (hGi.add (hVi.const_mul 9))
    filter_upwards [round_support n] with x hx
    change ‖rankThreeJet Y.val x‖^2≤rankThreeGradientSq Y.val x+9*‖Y.val x‖^2
    rw [rankThreeJet_normSq]
    exact rankThreeLieEnergy_upper hn hY (smoothTangentRankThree Y).2 hx
  rw [hCov,phase_rankThreeRoundH1_sq ht]
  have hVscale : V≤t⁻¹*V := le_mul_of_one_le_left hV0 ((one_le_inv₀ ht).mpr ht₁)
  refine ⟨?_,?_⟩
  · change _+t⁻¹*V≤_
    linarith only [hJet,hG0,hVscale]
  · rw [mul_add,← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]
    exact le_add_of_nonneg_left (mul_nonneg ht.le hG0)

/-- Cauchy–Schwarz for the actual projected tensor source against an
arbitrary smooth test, with its exact true stress energy on S. -/
theorem actual_phase_projected_pair_square (hn : 0<n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (N : PhaseNormalSampling A)
    {m : Amb n→ℝ} (hm : Measurable m)
    {M : ℝ} (hM : 0≤M) (hmB : ∀ x,‖x‖=Real.sqrt n→|m x|≤M)
    {d : Amb n→Amb n} (hd : Continuous d) (hdT : ∀ x,‖x‖=Real.sqrt n→⟪d x,x⟫_ℝ=0)
    {S : Set (Amb n)} (hS : MeasurableSet S) (hmS : ∀ᵐ x ∂round n,m x≠0→x∈S)
    {Z : Amb n→RankThree n} (hZ : Continuous Z) :
    |roundRankThreePair n (phaseProjectedCharge ρ N m d) Z|^2≤
      (∫ x in S,ρ x*m x^2*‖Z x‖^2 ∂round n)*
      (∫ x in S,ρ x*⟪A x (d x),d x⟫_ℝ ∂round n) := by
  let E := S.indicator (fun x=>ρ x*⟪A x (d x),d x⟫_ℝ)
  let v := S.indicator (fun x=>Real.sqrt (ρ x)*m x*‖Z x‖)
  let q x := ⟪phaseProjectedCharge ρ N m d x,Z x⟫_ℝ
  have hE : Integrable E (round n) := (round_integrable_of_continuous (h.1.continuous.mul
    ((h.2.1.continuous.clm_apply hd).inner hd))).indicator hS
  have hE0 : ∀ᵐ x ∂round n,0≤E x := (round_support n).mono fun x hx=>by
    by_cases hxS:x∈S
    · rw [show E x=ρ x*⟪A x (d x),d x⟫_ℝ from Set.indicator_of_mem hxS _]
      exact mul_nonneg (h.2.2.2 x hx).1.le ((h.2.2.2 x hx).2.1.2.2.1 _)
    · simp [E,hxS]
  have hq : AEStronglyMeasurable q (round n) :=
    (phase_actual_tensor_pair_measurable (phaseProjectedCharge_measurable h N hm hd.measurable)
      hZ.measurable).aestronglyMeasurable
  have hv : MemLp v 2 (round n) := by
    have hV := (Real.continuous_sqrt.comp h.1.continuous).measurable.mul hm |>.mul hZ.measurable.norm
    obtain ⟨B,hB⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn hZ.continuousOn
    apply (MemLp.of_bound hV.aestronglyMeasurable (Real.sqrt (max 0 p.upper)*M*max 0 B) ?_).indicator hS.nullMeasurableSet
    filter_upwards [round_support n] with x hx
    change ‖Real.sqrt (ρ x)*m x*‖Z x‖‖≤_
    rw [norm_mul,norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.norm_eq_abs]
    have h1 := Real.sqrt_le_sqrt ((p.le_upper x hx).trans (le_max_right 0 p.upper))
    exact mul_le_mul (mul_le_mul h1 (hmB x hx) (abs_nonneg _) (Real.sqrt_nonneg _))
      (by rw [Real.norm_of_nonneg (norm_nonneg _)];exact (hB x (mem_sphere_zero_iff_norm.mpr hx)).trans (le_max_right _ _))
      (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hM)
  have hvSq : ∀ᵐ x ∂round n,v x^2=S.indicator (fun x=>ρ x*m x^2*‖Z x‖^2) x :=
    (round_support n).mono fun x hx=>by
      by_cases hxS:x∈S
      · simp only [v,Set.indicator_of_mem hxS,mul_pow,Real.sq_sqrt (h.2.2.2 x hx).1.le]
      · simp [v,hxS]
  have hp : ∀ᵐ x ∂round n,q x^2≤v x^2*E x*1 := by
    filter_upwards [round_support n,hmS,hE0] with x hx hs he
    by_cases hm0:m x=0
    · simp only [q,phaseProjectedCharge,hm0,mul_zero,zero_smul,inner_zero_left,zero_pow (by decide : 2≠0)]
      positivity
    have hxS := hs hm0
    have hP := phaseProjectedCharge_normSq h N (m:=m) hx (hdT x hx)
    have hI := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (phaseProjectedCharge ρ N m d x) (Z x)) 2
    rw [sq_abs,mul_pow] at hI
    refine hI.trans ((mul_le_mul_of_nonneg_right hP (sq_nonneg _)).trans_eq ?_)
    simp only [v,E,Set.indicator_of_mem hxS,mul_pow,Real.sq_sqrt (h.2.2.2 x hx).1.le,mul_one]
    ring
  have hRes := phase_center_integrated_square zero_le_one hq hv hE hE0 hp
  rw [one_mul,integral_congr_ae hvSq,integral_indicator hS] at hRes
  unfold E at hRes
  rw [integral_indicator hS] at hRes
  exact hRes

end YauGap.Recovery
