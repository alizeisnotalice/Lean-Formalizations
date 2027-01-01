module

public import Gap.Endpoint.WeakCutoffHeatBudget
public import Gap.Endpoint.BandHeatPrimitive
public import Gap.Endpoint.ActualActivationSupport
public import Gap.Endpoint.CommonSpatialJets
public import Gap.Angular.ActualObstacleMultiplier

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Geometry Moving Selection Transport
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- The actual weak positive obstacle profile is bounded and has the
one-sided physical Laplacian needed in the first step of (P:19). -/
theorem commonObstacle_weak_quartic_bounds (O : CommonObstacle hn p h s)
    (hs : 0 < s) (hε : O.ε ≤ 1)
    (hX : ∀ᵐ y ∂weighted ρ, |weightedH2X p h.1.continuous s O.q y| ≤ O.M) :
    let Φ := cappedQuartic O.b (O.M+1)
    let z := weakProfile O.u Φ
    let L := weakProfileLaplacian O.u Φ
    ∀ᵐ x ∂round n, z x = O.weight x ∧ z x ∈ Icc 0 (O.M^4) ∧
      s*(-L x) ≤ (8*O.M/O.ε)*O.M^3*ρ x := by
  let μ := round n
  let τ := weighted ρ
  let U := roundH2Value O.u
  let Φ := cappedQuartic O.b (O.M+1)
  let V := weightedH2Value p O.u
  let C := (8*O.M/O.ε)*O.M^3
  have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hV : V =ᵐ[μ] U := hAC.ae_le (p.volumeToWeighted_ae U)
  have hBound : ∀ᵐ x ∂μ, U x ≤ O.M := by
    have hUV : ∀ᵐ x ∂μ, V x ≤ O.M := hAC.ae_le (commonObstacle_weight_bounds O hs.le)
    filter_upwards [hV,hUV] with x hx hy
    exact hx ▸ hy
  have hSrc : ∀ᵐ x ∂μ, obstacleVolumeExpression O.b s p h O.u x ≤
      (8*O.M/O.ε)*(O.weight x)^(3/4:ℝ) :=
    hAC.ae_le (obstacle_volume_expression_upper p h hs.le O.ε_pos hε O.b_nonneg O.M_nonneg
      O.u O.q O.source_bound hX O.obstacle_eq)
  filter_upwards [hBound,hV,hSrc,obstacleVolumeExpression_ae_round O.b s p h O.u,round_support n]
    with x hx hv hSrcX heq hxS
  let a := max (U x-O.b) 0
  have ha : 0 ≤ a := le_max_right _ _
  have haM : a ≤ O.M := max_le (by linarith only [hx,O.b_nonneg]) O.M_nonneg
  have hJet := cappedQuartic_jet_eq (b := O.b) (x := U x) (show U x < O.M+1 by linarith only [hx])
  have hWeight : O.weight x = a^4 := by
    change max (V x-O.b) 0 ^ 4 = a^4
    rw [hv]
  change Φ (U x) = O.weight x ∧ Φ (U x) ∈ Icc 0 (O.M^4) ∧
    s*(-(-roundComposedWeakLaplacian O.u Φ x)) ≤ C*ρ x
  rw [show Φ (U x) = a^4 from hJet.1,hWeight]
  refine ⟨rfl,⟨pow_nonneg ha 4,pow_le_pow_left₀ ha haM 4⟩,?_⟩
  have hPow : (O.weight x)^(3/4:ℝ) = a^3 := by
    rw [hWeight,← Real.rpow_natCast,← Real.rpow_mul ha]
    norm_num
  have hLap : roundComposedWeakLaplacian O.u Φ x = obstacleRoundExpression O.b O.u x := by
    unfold roundComposedWeakLaplacian
    simp only [Φ,show roundH2Value O.u x = U x from rfl,hJet.2.1,hJet.2.2]
    rfl
  rw [neg_neg,hLap]
  have hρ := (h.2.2.2 x hxS).1
  have hLe := hSrcX.trans (show (8*O.M/O.ε)*(O.weight x)^(3/4:ℝ) ≤ C by
    rw [hPow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha haM 3)
      (div_nonneg (mul_nonneg (by norm_num) O.M_nonneg) O.ε_pos.le))
  rw [heq] at hLe
  exact (div_le_iff₀ hρ).mp (by rw [mul_div_right_comm]; exact hLe)

/-- On the actual common time band, the one-sided quartic source of a
constituent of the common weight is paid by the same heat primitive row
of (M:9). The finite-list coefficient is that of this fixed constituent. -/
theorem common_obstacle_heat_budget (Q : CommonPhysicalSources hn p h s ι)
    {i : ι} (hi : i ∈ Q.indices) (hε : (Q.component i).ε ≤ 1)
    (hX : ∀ᵐ y ∂weighted ρ, |weightedH2X p h.1.continuous s (Q.component i).q y| ≤ (Q.component i).M)
    {c C T t G : ℝ} (B : Transport.Range Q c C T) (ht : t ∈ Ioc 0 T)
    {ζ : Amb n → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hG : 0 ≤ G)
    (hζB : ∀ᵐ y ∂round n, ζ y ∈ Icc 0 1)
    (hζS : ∀ᵐ y ∂round n, ζ y ≠ 0 → y ∈ centralBand c C s Q.scale t)
    (hJets : ∀ᵐ y ∂round n, 2*|lapS ζ y|+14*‖gradS ζ y‖^2 ≤ G/t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let O := Q.component i
    let Φ := cappedQuartic O.b (O.M+1)
    let z := weakProfile O.u Φ
    let dz := weakProfileGradient O.u Φ
    let Lz := weakProfileLaplacian O.u Φ
    positiveHeatPrimitive n t (fun y => (ζ y)^2*‖dz y‖^2+2*(ζ y)^2*z y*|Lz y|) x ≤
      ENNReal.ofReal ((O.M^4)^2+(32*O.M^4/(O.ε*Q.c i))*massConstant C+(O.M^4)^2*G) := by
  let O := Q.component i
  let μ := round n
  let Φ := cappedQuartic O.b (O.M+1)
  let z := weakProfile O.u Φ
  let Lz := weakProfileLaplacian O.u Φ
  let H := (32*O.M^4/(O.ε*Q.c i))
  let K := (8*O.M/O.ε)*O.M^3
  let P y := 4*(ζ y)^2*z y*max (-Lz y) 0
  let S := centralBand c C s Q.scale t
  have hΦ := cappedQuartic_contDiff O.b (O.M+1)
  have hΦC := cappedQuartic_support O.b (O.M+1)
  have hBound := commonObstacle_weak_quartic_bounds O B.hs hε hX
  have hM := O.M_nonneg
  have hH : 0 ≤ H := by unfold H; positivity [O.ε_pos, Q.positive i hi]
  have hK : 0 ≤ K := by unfold K; positivity [O.ε_pos]
  have hLz : Integrable Lz μ := (composedWeakLaplacian_integrable O.u hΦ hΦC).neg
  have hMax : Integrable (fun y => max (-Lz y) 0) μ := by
    apply hLz.abs.mono' ((continuous_id.neg.max continuous_const).comp_aestronglyMeasurable hLz.aestronglyMeasurable)
    exact Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _)
  have hz : AEStronglyMeasurable z μ := hΦ.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have hP : Integrable P μ := by
    apply hMax.bdd_mul ((hζ.continuous.pow 2 |>.const_mul 4).aestronglyMeasurable.mul hz) (c := 4*O.M^4)
    filter_upwards [hζB,hBound] with y hy hBy
    change ‖4*(ζ y)^2*z y‖ ≤ 4*O.M^4
    have hZ : z y ∈ Icc 0 (O.M^4) := hBy.2.1
    rw [Real.norm_of_nonneg (by positivity [hZ.1])]
    calc
      _ = 4*((ζ y)^2*z y) := by ring
      _ ≤ 4*O.M^4 := mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left hZ.1 (pow_le_one₀ hy.1 hy.2)).trans hZ.2) (by norm_num)
  have hDom : P ≤ᵐ[μ] (H/s) • commonBandVolumeDensity Q S := by
    filter_upwards [hBound,hζB,hζS,round_support n] with y hy hζy hMem hyS
    have hρ := (h.2.2.2 y hyS).1
    have hz0 : 0 ≤ z y := hy.2.1.1
    have hLp : max (-Lz y) 0 ≤ K*ρ y/s := max_le
      ((le_div_iff₀ B.hs).mpr (by simpa only [mul_comm] using hy.2.2))
      (div_nonneg (mul_nonneg hK hρ.le) B.hs.le)
    change 4*(ζ y)^2*z y*max (-Lz y) 0 ≤ (H/s)*commonBandVolumeDensity Q S y
    by_cases hζ0 : ζ y = 0
    · simp only [hζ0,zero_pow (by norm_num : 2 ≠ 0),mul_zero,zero_mul]
      apply mul_nonneg (div_nonneg hH B.hs.le)
      by_cases hy' : y ∈ S
      · rw [commonBandVolumeDensity,indicator_of_mem hy']
        exact mul_nonneg hρ.le ((Q.weight_bounded B.hs.le).1 y)
      · rw [commonBandVolumeDensity,indicator_of_notMem hy']
    · rw [commonBandVolumeDensity,indicator_of_mem (hMem hζ0)]
      have hW : Q.c i*z y ≤ Q.weight y := by
        have hw := Q.weight_ge_component hi y
          (a := max (weightedH2Value p O.u y-O.b) 0) (le_max_right _ _) 
        by_cases hb : O.b ≤ weightedH2Value p O.u y
        · have ha : O.b+max (weightedH2Value p O.u y-O.b) 0 ≤ weightedH2Value p O.u y := by
            rw [max_eq_left (sub_nonneg.mpr hb)]
            linarith
          simpa only [show z y = max (weightedH2Value p O.u y-O.b) 0 ^ 4 from hy.1] using hw ha
        · have he : z y = 0 := by
            rw [show z y = max (weightedH2Value p O.u y-O.b) 0 ^ 4 from hy.1,
              max_eq_right (sub_nonpos.mpr (le_of_not_ge hb)),zero_pow (by norm_num : 4 ≠ 0)]
          rw [he,mul_zero]
          exact (Q.weight_bounded B.hs.le).1 y
      calc
        _ ≤ 4*(ζ y)^2*z y*(K*ρ y/s) := mul_le_mul_of_nonneg_left hLp (by positivity)
        _ ≤ 4*z y*(K*ρ y/s) := by
          have hy₁ : (ζ y)^2 ≤ 1 := pow_le_one₀ hζy.1 hζy.2
          have hterm : 0 ≤ 4*z y*(K*ρ y/s) := by
            exact mul_nonneg (mul_nonneg (by norm_num) hz0) (div_nonneg (mul_nonneg hK hρ.le) B.hs.le)
          have hh := mul_le_mul_of_nonneg_right hy₁ hterm
          nlinarith only [hh]
        _ = (H/s)*(ρ y*(Q.c i*z y)) := by
          unfold H K
          field_simp [B.hs.ne',O.ε_pos.ne',(Q.positive i hi).ne']
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hρ.le)
          (div_nonneg hH B.hs.le)
  have hRow := Q.band_volume_primitive_bound B ht hH hP hDom hx
  apply weak_squared_cutoff_heat_budget hn O.u hΦ hΦC hζ ht.1 (pow_nonneg hM 4) hG
    (mul_nonneg hH (by have := B.hc.trans_le B.hcc; unfold massConstant; positivity))
    (hBound.mono fun _ hy => hy.2.1) hζB hJets hx hRow

end YauGap.Endpoint
