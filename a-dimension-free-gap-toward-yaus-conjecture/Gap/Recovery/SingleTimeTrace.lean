module

public import Gap.Recovery.RoundActualHeat
public import Gap.Recovery.RoundHeatBlocks

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Metric Selection Moving YauGap.Limit Heat
open scoped InnerProductSpace ContDiff Topology

/-- The dimension-independent scalar positive trace estimate with the
actual round heat. A genuine first time-integral bound supplies the
positive potential, including for bounded measurable sources. -/
theorem actual_round_positive_trace {n : ℕ} (hn : 0 < n)
    (f : Lp ℝ 2 (round n)) {Y : Amb n → ℝ} (hY : ContDiff ℝ ∞ Y)
    {M l B : ℝ} (hM : 0 ≤ M) (hl : 0 < l) (hB : 0 ≤ B)
    (hF : ∀ᵐ y ∂round n, 0 ≤ f y ∧ f y ≤ M)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t f x) ≤ B) :
    (∫ x, f x * Y x ^ 2 ∂round n) ≤ B / (1 - Real.exp (-1)) *
      ∫ x, l⁻¹ * Y x ^ 2 + ‖gradS Y x‖ ^ 2 ∂round n := by
  let K := kernel n
  let hK := actual_heat_kernel hn
  let hLap := joint_laplacian hn
  let hJoint := actual_roundHeat_jointContinuous hn
  have hFabs : ∀ᵐ y ∂round n, |f y| ≤ M :=
    hF.mono fun y hy => by rw [abs_of_nonneg hy.1]; exact hy.2
  obtain ⟨z, hz, hzRep⟩ := roundHeatOperator_Laplace_resolvent_ae hn hK hLap hJoint
    (inv_pos.mpr hl) f hM hFabs
  have hBound := roundHeatOperator_Laplace_bound hn hK hLap hJoint f hM hl hF hFirst
  have hExpArg (t : ℝ) : -l⁻¹ * t = -t / l := by rw [div_eq_mul_inv]; ring
  have hzBound : ∀ᵐ x ∂round n, 0 ≤ roundH2Value z x ∧
      roundH2Value z x ≤ B / (1 - Real.exp (-1)) := by
    filter_upwards [hzRep, hBound] with x hx hy
    rw [hx]
    simpa only [hExpArg] using hy
  have hExp : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (by norm_num))
  let t : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have ht (k : ℕ) : 0 < t k := by dsimp [t]; positivity
  let S : ℕ → Lp ℝ 2 (round n) →L[ℝ] Lp ℝ 2 (round n) := fun k => roundHeatL2 hK (ht k)
  have hApprox : Tendsto (fun k => S k f) atTop (𝓝 f) := by
    have htZero : Tendsto t atTop (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun k => (ht k).le⟩
    have hC := roundHeatOperator_continuousOn hn hK f (0 : ℝ) le_rfl
    have hC' : Tendsto (fun t => roundHeatOperator hK t f) (𝓝[Ici 0] 0)
        (𝓝 (roundHeatOperator hK 0 f)) := hC
    have hLim := hC'.comp htZero
    have hZero : roundHeatOperator hK 0 f = f := by simp [roundHeatOperator]
    rw [hZero] at hLim
    exact hLim.congr (fun k => by change roundHeatOperator hK (t k) f = S k f
                                  simp [roundHeatOperator, ht k, S])
  exact round_positive_trace_with_smoothing hn l⁻¹ _ (inv_nonneg.mpr hl.le) (div_nonneg hB hExp)
    z f hz (hF.mono fun _ h => h.1) hzBound hY S
    (fun k => roundHeatL2_symmetric hK (ht k))
    (fun k => roundHeatL2_commutes_smooth hn hK hLap (ht k))
    (fun k v => ⟨heatApply K (t k) v, roundHeatL2_smooth hK (ht k) v,
      roundHeatL2_eq_toLp hK (ht k) v⟩)
    (fun k _ => roundHeatL2_nonneg hK (ht k))
    (fun k _ => roundHeatL2_le_const hK (ht k) _) hApprox

/-- Scalar test version of (9.1) for a physical density `ρ V dω`. The
right side uses its integrated heat and the genuine round gradient. -/
theorem actual_round_weighted_positive_trace {n : ℕ} (hn : 0 < n)
    {ρ V Y : Amb n → ℝ} (hρ : Continuous ρ) (hV : Continuous V) (hY : ContDiff ℝ ∞ Y)
    {l B : ℝ} (hl : 0 < l) (hB : 0 ≤ B)
    (hρPos : ∀ᵐ x ∂round n, 0 ≤ ρ x) (hVPos : ∀ᵐ x ∂round n, 0 ≤ V x)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t (fun y => ρ y * V y) x) ≤ B) :
    (∫ x, Y x ^ 2 * V x ∂weighted ρ) ≤ B / (1 - Real.exp (-1)) *
      ∫ x, l⁻¹ * Y x ^ 2 + ‖gradS Y x‖ ^ 2 ∂round n := by
  let F : Amb n → ℝ := fun y => ρ y * V y
  have hFC : Continuous F := hρ.mul hV
  let hF := memLp_roundSupport (round_support n) hFC
  let f := hF.toLp F
  have hRep : f =ᵐ[round n] F := hF.coeFn_toLp
  obtain ⟨M₀, hM₀⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    hFC.continuousOn
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hPos : ∀ᵐ x ∂round n, 0 ≤ f x ∧ f x ≤ M := by
    filter_upwards [hρPos, hVPos, hRep, round_support n] with x hρx hVx hx hS
    have hxS : x ∈ sphere (0 : Amb n) (Real.sqrt n) := by
      simpa only [mem_sphere, dist_zero_right] using hS
    rw [hx]
    exact ⟨mul_nonneg hρx hVx, (le_abs_self _).trans
      ((by simpa only [Real.norm_eq_abs] using hM₀ x hxS : |F x| ≤ M₀).trans (le_max_left _ _))⟩
  have hFirst' : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t f x) ≤ B := by
    apply hFirst.mono
    intro x hx
    simp only [intervalIntegral.integral_of_le hl.le] at hx ⊢
    have he : (∫ t in Ioc (0 : ℝ) l, heatApply (kernel n) t f x) =
        ∫ t in Ioc (0 : ℝ) l, heatApply (kernel n) t F x := by
      apply integral_congr_ae
      exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
        congrFun (heatApply_congr_ae_of_ne_zero (kernel n) ht.1.ne' hRep) x
    rwa [he]
  have hTrace := actual_round_positive_trace hn f hY hM hl hB hPos hFirst'
  unfold weighted
  rw [integral_withDensity_eq_integral_toReal_smul hρ.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he : (fun x => (ENNReal.ofReal (ρ x)).toReal • (Y x ^ 2 * V x)) =ᵐ[round n]
      fun x => f x * Y x ^ 2 := by
    filter_upwards [hρPos, hRep] with x hρx hx
    rw [ENNReal.toReal_ofReal hρx, hx, smul_eq_mul]
    unfold F
    ring
  rw [integral_congr_ae he]
  exact hTrace

end YauGap.Recovery
