module

public import Gap.Angular.ActualSingleBandVector
public import Gap.Angular.ActualMovingDualBandApprox
public import Gap.Selection.RankOneWeakSource

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The actual moving partition acts on the physical rank-one source
through the original localized obstacle derivative budget. -/
theorem actual_single_moving_vector_dual
    (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32)
    (j : ℤ) (hsmall : (2:ℝ)^(j+3)*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    let S := centralBand ((2:ℝ)^(j-3)) ((2:ℝ)^(j+3)) s v t
    let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(192*Real.exp 1935000)
    let dW := obstacleWeightedGrad b p u
    RankOne.DualBound t (fun x ↦ (movingDualBandCutoff s (v t) j x*ρ x) • A x (dW x))
      (Real.sqrt (K*(2:ℝ)^j*s*(∫ x in S,obstacleRelativeEnergy b p A u x ∂weighted ρ))) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let S := centralBand ((2:ℝ)^(j-3)) ((2:ℝ)^(j+3)) s v t
  let χ := movingDualBandCutoff s (v t) j
  let dW := obstacleWeightedGrad b p u
  let E := ∫ x in S,obstacleRelativeEnergy b p A u x ∂weighted ρ
  let C := (2:ℝ)^(j+3)
  let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(24*Real.exp 1935000)
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
  have hv : Continuous (v t) := (actual_spatial_moving_scale hn p h hs hε hb hM u q hq hq₀ hu ht
    (by linarith only [ht,htU]) (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).2.2.1.continuous
  have hS : MeasurableSet S := (measurableSet_le measurable_const hv.measurable).inter
    (measurableSet_le hv.measurable measurable_const)
  have hχm : Measurable χ := (movingDualBandBump_smooth j).continuous.measurable.comp
    (((Real.measurable_log.comp hv.measurable).sub_const _).div_const _)
  have hχB (x : Amb n) : |χ x| ≤ 1 := by
    change |movingDualBandBump j _| ≤ 1
    rw [abs_of_nonneg (movingDualBandBump_bounds j _).1]
    exact (movingDualBandBump_bounds j _).2
  have hOut (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (hxS : x ∉ S) : χ x = 0 := by
    by_contra hxχ
    have hv₀ := (actual_moving_log_scale hn p h hs hε hb hM u q hq hq₀ hu ht htU hx).1
    obtain ⟨hL,hR⟩ := movingDualBandCutoff_support hs j hv₀ hxχ
    apply hxS
    refine ⟨?_,?_⟩
    · exact (mul_le_mul_of_nonneg_right (zpow_right_mono₀ (by norm_num) (by omega : j-3 ≤ j-1)) hs.le).trans hL
    · exact hR.trans (mul_le_mul_of_nonneg_right (zpow_right_mono₀ (by norm_num) (by omega : j+1 ≤ j+3)) hs.le)
  have hE : 0 ≤ E := integral_nonneg_of_ae
    (ae_restrict_of_ae (obstacleRelativeEnergy_nonneg p h u b))
  have hC : 0 < C := zpow_pos (by norm_num) _
  have hD : 0 ≤ K*C*s*E := by unfold K; positivity
  dsimp only
  intro Y hY hTY
  let I := ∫ x in S,χ x*⟪A x (dW x),Y x⟫_ℝ ∂weighted ρ
  have hI := actual_single_localized_vector_source_cost hn p h hs hε hb hM u q hq hq₀ hu ht htU
    (zpow_pos (by norm_num) (j-3)) (zpow_right_mono₀ (by norm_num) (by omega : j-3 ≤ j+3))
    hsmall hY hTY hχm hχB
  change I^2 ≤ K*C*s*E*(RankOne.hOne t Y)^2 at hI
  have hPair : (∫ x,⟪(χ x*ρ x) • A x (dW x),Y x⟫_ℝ ∂round n) = I := by
    symm
    unfold I
    rw [← integral_indicator hS]
    have hInd : S.indicator (fun x ↦ χ x*⟪A x (dW x),Y x⟫_ℝ) =ᵐ[weighted ρ]
        fun x ↦ χ x*⟪A x (dW x),Y x⟫_ℝ := h.2.2.1.2.1.mono fun x hx ↦ by
      by_cases hxS : x ∈ S
      · rw [Set.indicator_of_mem hxS]
      · rw [Set.indicator_of_notMem hxS]
        change 0 = χ x*⟪A x (dW x),Y x⟫_ℝ
        rw [hOut x hx hxS,zero_mul]
    rw [integral_congr_ae hInd,weighted_integral_eq_mul h]
    apply integral_congr_ae
    exact ae_of_all _ fun _ ↦ by dsimp only; rw [real_inner_smul_left]; ring
  have hRoot : |I| ≤ Real.sqrt (K*C*s*E)*RankOne.hOne t Y := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [sq_abs,mul_pow,Real.sq_sqrt hD]
    exact hI
  have hC' : C = 8*(2:ℝ)^j := by unfold C; rw [zpow_add₀ (by norm_num),mul_comm]; norm_num
  change |∫ x,⟪(χ x*ρ x) • A x (dW x),Y x⟫_ℝ ∂round n| ≤ _
  rw [hPair]
  exact hRoot.trans_eq (by congr 2; rw [hC']; unfold K; ring)

end YauGap.Geometry
