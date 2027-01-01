module
public import Gap.Recovery.ActualPhaseProjectedWedge
public import Gap.Recovery.ActualPhaseProjectedDualReceiver

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 2000000
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

/-- Actual P25 tensor charges are L² for a bounded original multiplier,
including Borel representatives of a weak multiplier. -/
theorem phase_projected_charge_memLp (hn : 0<n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (N : PhaseNormalSampling A) {m : Amb n→ℝ} (hm : Measurable m) {M : ℝ} (hM : 0≤M)
    (hmB : ∀ᵐ x ∂round n,|m x|≤M) {d : Amb n→Amb n} (hd : Continuous d)
    (hdT : ∀ x,‖x‖=Real.sqrt n→⟪d x,x⟫_ℝ=0) :
    MemLp (phaseProjectedCharge ρ N m d) 2 (round n) := by
  have hC : Continuous (fun x=>⟪A x (d x),d x⟫_ℝ) := (h.2.1.continuous.clm_apply hd).inner hd
  obtain ⟨K,hK⟩ := norm_ae_bounded_round (round_support n) hC.continuousOn
  let R := max 0 p.upper*M*Real.sqrt (max 0 K)
  apply MemLp.of_bound (phaseProjectedCharge_measurable h N hm hd.measurable).aestronglyMeasurable R
  filter_upwards [round_support n,hmB,hK] with x hx hmx hk
  have hP := phaseProjectedCharge_normSq h N (m:=m) hx (hdT x hx)
  have hρ : |ρ x|≤max 0 p.upper := by
    rw [abs_of_nonneg (h.2.2.2 x hx).1.le]
    exact (p.le_upper x hx).trans (le_max_right _ _)
  have hE : ⟪A x (d x),d x⟫_ℝ≤max 0 K := (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs];exact hk.trans (le_max_right _ _))
  have hMρ : (ρ x*m x)^2≤(max 0 p.upper*M)^2 := by
    rw [←sq_abs,abs_mul]
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_le_mul hρ hmx (abs_nonneg _) (le_max_left _ _)) 2
  have hPSD := (h.2.2.2 x hx).2.1.2.2.1 (d x)
  have he : ‖phaseProjectedCharge ρ N m d x‖^2≤R^2 := by
    refine hP.trans ((mul_le_mul hMρ hE hPSD (sq_nonneg _)).trans_eq ?_)
    unfold R
    simp only [mul_pow,Real.sq_sqrt (le_max_left _ _)]
  exact (sq_le_sq₀ (norm_nonneg _) (by unfold R;positivity)).mp he

/-- The complete actual wedge of a differentiated phase is bounded by the
P25 dual norm at t; no appeal to an unrelated normal-line distribution.
Shorter time l does not increase the original dual cost. -/
theorem phase_projected_wedge_dual_bound (hn : 0<n) {t l : ℝ} (hl : 0<l) (hlt : l≤t)
    (N : PhaseNormalSampling A) {m : Amb n→ℝ} {d : Amb n→Amb n}
    (hU : MemLp (phaseProjectedCharge ρ N m d) 2 (round n))
    (Y : SmoothTangentRankThree n) :
    |∫ x,ρ x*⟪Y.val x,Geometry.wedgeRankThree (m x • d x) (complement A x)⟫_ℝ ∂round n|≤
     2*phaseProjectedDualNorm t (phaseProjectedCharge ρ N m d)*rankThreeCovariantHOne l Y.val := by
  let U := phaseProjectedCharge ρ N m d
  let Z := phaseSwap12Test Y
  have hY := (smoothTangentRankThree Y).1
  have hZ := (smoothTangentRankThree Z).1
  have hEq : (fun x=>ρ x*⟪Y.val x,Geometry.wedgeRankThree (m x • d x) (complement A x)⟫_ℝ)
      =ᵐ[round n] fun x=>⟪U x,Y.val x⟫_ℝ-⟪U x,Z.val x⟫_ℝ := by
    filter_upwards [round_support n] with x hx
    have hW : Geometry.wedgeRankThree (m x • d x) (complement A x)=
        m x • Geometry.wedgeRankThree (d x) (complement A x) :=
      (wedgeTensorFirstLinear (complement A x)).map_smul _ _
    rw [hW,←phase_projected_antisymmetrize N d hx,real_inner_smul_right,inner_sub_right]
    change _=⟪(ρ x*m x) • phasePhysicalProjectedField N d x,Y.val x⟫_ℝ-
      ⟪(ρ x*m x) • phasePhysicalProjectedField N d x,rankThreeSwap12 (Y.val x)⟫_ℝ
    rw [real_inner_smul_left,real_inner_smul_left,
      ←phase_swap12_inner (phasePhysicalProjectedField N d x) (Y.val x),
      real_inner_comm (phasePhysicalProjectedField N d x) (Y.val x),
      real_inner_comm (rankThreeSwap12 (phasePhysicalProjectedField N d x)) (Y.val x)]
    ring
  have hYi := memLp_roundSupport (round_support n) hY.continuous
  have hZi := memLp_roundSupport (round_support n) hZ.continuous
  have hUY : Integrable (fun x=>⟪U x,Y.val x⟫_ℝ) (round n) := by
    apply (L2.integrable_inner (𝕜 := ℝ) (hU.toLp U) (hYi.toLp Y.val)).congr
    filter_upwards [hU.coeFn_toLp,hYi.coeFn_toLp] with x hx hy
    rw [hx,hy]
  have hUZ : Integrable (fun x=>⟪U x,Z.val x⟫_ℝ) (round n) := by
    apply (L2.integrable_inner (𝕜 := ℝ) (hU.toLp U) (hZi.toLp Z.val)).congr
    filter_upwards [hU.coeFn_toLp,hZi.coeFn_toLp] with x hx hy
    rw [hx,hy]
  rw [integral_congr_ae hEq,integral_sub hUY hUZ]
  change |roundRankThreePair n U Y.val-roundRankThreePair n U Z.val|≤_
  have ht := hl.trans_le hlt
  have hYb := (phase_projected_dual_norm_bound hn ht hU Y).trans
    (mul_le_mul_of_nonneg_left (phase_rankThree_cost_shorter hl hlt Y) (phaseProjectedDualNorm_nonneg _ _))
  have hZb := phase_projected_dual_norm_bound hn ht hU Z
  rw [show rankThreeCovariantHOne t Z.val=rankThreeCovariantHOne t Y.val from phase_swap12_test_cost t Y] at hZb
  have hZb' := hZb.trans (mul_le_mul_of_nonneg_left (phase_rankThree_cost_shorter hl hlt Y) (phaseProjectedDualNorm_nonneg _ _))
  have hA : |roundRankThreePair n U Y.val-roundRankThreePair n U Z.val|≤
      |roundRankThreePair n U Y.val|+|roundRankThreePair n U Z.val| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (roundRankThreePair n U Y.val) (-roundRankThreePair n U Z.val)
  exact hA.trans ((add_le_add hYb hZb').trans_eq (by ring))

end YauGap.Recovery
