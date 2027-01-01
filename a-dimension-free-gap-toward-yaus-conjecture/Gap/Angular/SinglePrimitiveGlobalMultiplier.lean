module

public import Gap.Angular.ActualSingleCutoffMultiplier
public import Gap.Angular.ActualSingleSmoothBand
public import Gap.Moving.ActualCentralProfileBand
public import Gap.Angular.AmbientBandLocalization
public import Gap.Angular.RankThreeBandJet

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The actual single-obstacle central profile derivative is a uniformly
bounded multiplier on physical rank-three tests, including probes with no
support restriction. -/
theorem actual_single_primitive_cutoff_global_multiplier {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) :
    ∃ M₀ ≥ 0, ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
      (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
      {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
      (u q : RoundDomain n) (hq : ∀ᵐ z ∂weighted ρ, |weightedH2Value p q z| ≤ M)
      (hq₀ : weightedH2Value p q ≠ 0)
      (hu : ∀ᵐ z ∂weighted ρ, max
        (obstacleY p h ε u z - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) z)
        (obstacleZ p h s ε u z - obstacleZ p h s ε q z) = 0)
      {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (htU : 2*t ≤ ε^2/32),
      (1536*C)*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1 →
      ∀ F : SmoothRankThreeFields n, TangentRankThree F.val →
      let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
      let V x := scalePrimitive v t x/s
      let dH x := deriv (actualCentralProfile c C) (V x) • (s⁻¹ • scalePrimitiveGradient v t x)
      (∫ x,‖F.val x‖^2*‖dH x‖^2 ∂round n) ≤ M₀*‖rankThreeSobolevJet n t F‖^2 := by
  let c' := c/1536
  let C' := 1536*C
  have hC : 0 < C := hc.trans_le hcC
  have hc' : 0 < c' := by positivity
  have hci : c' < c/768 := by unfold c'; linarith only [hc]
  have hCi : 768*C < C' := by unfold C'; linarith only [hC]
  have hcc' : c' ≤ C' := by unfold c' C'; linarith only [hc,hcC]
  have hOrd : c/768 ≤ 768*C := by linarith only [hc,hcC]
  let f := actualCentralProfile c C
  have hf : ContDiff ℝ ∞ f := movingCentralProfile_smooth _ _ _ _
  have ha : c/192 < c/96 := by linarith only [hc]
  have hb' : 4*C < 8*C := by linarith only [hC]
  have hfB (r : ℝ) : f r ∈ Icc 0 1 := movingCentralProfile_bounds _ _ _ _ _
  have hfC : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_Icc (a := c/192) (b := 8*C))
    intro r hr
    by_cases h₁ : r ≤ c/192
    · exact movingCentralProfile_zero ha hb' (Or.inl h₁)
    · exact movingCentralProfile_zero ha hb' (Or.inr (le_of_not_ge fun h₂ ↦ hr ⟨(lt_of_not_ge h₁).le,h₂⟩))
  obtain ⟨B,hB,hDeriv⟩ := exists_abs_bound_of_compact_support
    ((show ContDiff ℝ ((∞ : ℕ∞ω)+1) f by simpa using hf).deriv').continuous hfC.deriv
  obtain ⟨G,hG,hCut⟩ := exists_actual_single_smooth_band_cutoff (c := 3*c/4096) (C := 1152*C)
    (by positivity) (by linarith only [hc]) hOrd (by linarith only [hC])
  let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(24*Real.exp 1935000)
  let M₀ := B^2*(8*C'^2*K+408*C'^2)*(2+G)
  have hM₀ : 0 ≤ M₀ := by unfold M₀ K; positivity
  refine ⟨M₀,hM₀,?_⟩
  intro n ρ A hn p h s ε b M hs hε hb hM u q hq hq₀ hu t ht ht₁ htU hsmall F hFT
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  obtain ⟨χ₀,hχ₀,hχ₀B,hχ₀R⟩ := hCut hn p h hs hε hb hM u q hq hq₀ hu ht htU
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr
    (Real.sqrt_nonneg _)
  have hv := (actual_spatial_moving_scale hn p h hs hε hb hM u q hq hq₀ hu ht
    (by linarith only [ht,htU]) (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).2.2.1.continuous
  have hL : c' < 3*c/4096 := by unfold c'; linarith only [hc]
  have hR : 1152*C < C' := by unfold C'; linarith only [hC]
  obtain ⟨χ,ζ,hχ,hζ,hEq,hζ₀,hχS,hζS,hId,hGrad⟩ :=
    ambient_localization_of_round_band hv (mul_lt_mul_of_pos_right hL hs) (mul_lt_mul_of_pos_right hR hs)
      hχ₀ (fun x hx hOut ↦ by by_contra hnz; exact hOut ((hχ₀R x hx).2.1 hnz))
  let V x := scalePrimitive v t x/s
  let dH x := deriv f (V x) • (s⁻¹ • scalePrimitiveGradient v t x)
  let m x := (t⁻¹*χ x^2+2*‖gradS χ x‖^2)*‖F.val x‖^2+2*χ x^2*rankThreeGradientSq F.val x
  let e x := t⁻¹*‖F.val x‖^2+rankThreeGradientSq F.val x
  have hsmall₀ : (768*C)*(2^52:ℝ)*t^48 ≤ 1 := by
    have hExp := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1920000)
    have hP := mul_le_mul_of_nonneg_left hExp
      (show 0 ≤ (768*C)*(2^52:ℝ)*t^48 by positivity)
    nlinarith only [hP,hsmall,show 0 ≤ (768*C)*(2^52:ℝ)*t^48 by positivity]
  have hEqA : (∫ x,‖F.val x‖^2*‖dH x‖^2 ∂round n) =
      ∫ x,χ x^2*‖F.val x‖^2*‖dH x‖^2 ∂round n := by
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    by_cases hS : x ∈ centralBand (c/768) (768*C) s v t
    · have h1 : χ x = 1 := (hEq x hx).trans ((hχ₀R x hx).1 hS)
      rw [h1,one_pow,one_mul]
    · have hZ : f (V x) = 0 := le_antisymm (le_of_not_gt fun hp ↦ hS
        ((actual_central_profile_band hn p h hs hε hb hM u q hq hq₀ hu ht htU hc hcC hsmall₀ hx).2 hp)) (hfB _).1
      have hMin : IsLocalMin f (V x) :=
        Eventually.of_forall (fun r ↦ by rw [hZ]; exact (hfB r).1)
      have hDz : dH x = 0 := by unfold dH; rw [hMin.deriv_eq_zero,zero_smul]
      rw [hDz,norm_zero,zero_pow two_ne_zero,mul_zero,mul_zero]
  have hCont : Continuous m :=
    ((((hχ.continuous.pow 2).const_mul _).add
      (((contDiff_gradS hχ).continuous.norm.pow 2).const_mul _)).mul ((smoothRankThree F).continuous.norm.pow 2)).add
      ((((hχ.continuous.pow 2).const_mul _).mul (rankThreeGradientSq_continuous (smoothRankThree F))))
  have hMi : Integrable m (round n) := round_integrable_of_continuous hCont
  have hEi : Integrable e (round n) := round_integrable_of_continuous
    ((((smoothRankThree F).continuous.norm.pow 2).const_mul _).add (rankThreeGradientSq_continuous (smoothRankThree F)))
  have hUp : (∫ x,m x ∂round n) ≤ (2+G)*(∫ x,e x ∂round n) := by
    rw [← integral_const_mul]
    refine integral_mono_ae hMi (hEi.const_mul _) ?_
    filter_upwards [round_support n] with x hx
    have hχB : χ x ∈ Icc 0 1 := by rw [hEq x hx]; exact hχ₀B x
    have hχsq : χ x^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hχB.1 hχB.2 2
    have hχG : 14*‖gradS χ x‖^2 ≤ G/t := by
      rw [gradS_congr_round hn hχ hχ₀ hEq hx]
      exact (le_add_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg _))).trans ((hχ₀R x hx).2.2)
    have hχA : t⁻¹*χ x^2+2*‖gradS χ x‖^2 ≤ (2+G)*t⁻¹ := by
      have hSq := mul_le_mul_of_nonneg_left hχsq (inv_nonneg.mpr ht.le)
      have hG₁ : 0 ≤ G/t := div_nonneg hG ht.le
      have hRi : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.le
      have hS := sq_nonneg ‖gradS χ x‖
      rw [div_eq_mul_inv] at hχG hG₁
      nlinarith only [hSq,hχG,hG₁,hRi,hS]
    have hF₁ : 0 ≤ rankThreeGradientSq F.val x := by unfold rankThreeGradientSq; positivity
    have hχC : 2*χ x^2 ≤ 2+G := by linarith only [hG,hχsq]
    have hSum := add_le_add (mul_le_mul_of_nonneg_right hχA (sq_nonneg ‖F.val x‖))
      (mul_le_mul_of_nonneg_right hχC hF₁)
    exact hSum.trans_eq (by unfold e; ring)
  have hEst := actual_single_central_rankThree_cutoff_multiplier hn p h hs hε hb hM u q hq hq₀ hu
    hc' hcc' ht ht₁ htU hsmall hf hDeriv hχ (smoothRankThree F) hFT hχS
  have hK : 0 ≤ B^2*(8*C'^2*K+408*C'^2) := by unfold K; positivity
  change (∫ x,‖F.val x‖^2*‖dH x‖^2 ∂round n) ≤ M₀*‖rankThreeSobolevJet n t F‖^2
  rw [hEqA]
  have hK₁ : 0 ≤ 2+G := by positivity
  exact hEst.trans ((mul_le_mul_of_nonneg_left
    (hUp.trans (mul_le_mul_of_nonneg_left (rankThree_covariant_energy_le_jet hn ht ht₁ F hFT) hK₁)) hK).trans_eq
      (by unfold M₀; ring))

end YauGap.Geometry
