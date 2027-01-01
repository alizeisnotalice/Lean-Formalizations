module

public import Gap.Angular.ActualSingleMellinAverage
public import Gap.Angular.SingleMellinBandBudget
public import Gap.Angular.ActualCentralCurlTrajectory
public import Gap.Angular.ActualHighCurlTrajectory
public import Gap.Angular.ActualCentralVectorTrajectory
public import Gap.Angular.ActualHighVectorTrajectory

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

/-- Actual single-obstacle (W16) for every finite truncation of the
partition. The angular curl and current use the same Bellman weight, the
same primitive central factor, the original high cutoff and the exact
Pareto heat average. The bound is uniform in the finite partition. -/
theorem actual_single_W16_finite {ε b M c C : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb : 0 < b) (hM : 0 ≤ M) (hc : 0 < c) (hcC : c ≤ C) :
    ∃ K₀ > 0, ∀ {n : ℕ} (hn : 0 < n) (hn₂ : 2 ≤ n)
      {ρ : Amb n → ℝ} {A : Amb n → End n} (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
      {s : ℝ} (hs : 0 < s) (u q y : RoundDomain n)
      (hq : ∀ᵐ z ∂weighted ρ, |weightedH2Value p q z| ≤ M)
      (hXq : ∀ᵐ z ∂weighted ρ, |weightedH2X p h.1.continuous s q z| ≤ M)
      (hq₀ : weightedH2Value p q ≠ 0)
      (hu : ∀ᵐ z ∂weighted ρ, max
        (obstacleY p h ε u z - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) z)
        (obstacleZ p h s ε u z - obstacleZ p h s ε q z) = 0),
      weightedH2Value p q = weightedH2X p h.1.continuous s y →
      ∀ {T : ℝ}, 0 < T → T ≤ 1 → 2*T ≤ ε^2/32 → 4*T^(11/12:ℝ) ≤ ε^2/32 →
      (1536*C)*Real.exp 1920000*(2^52:ℝ)*T^48 ≤ 1 →
      let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
      let W := obstacleWeight b (weightedH2Value p u)
      let dW := obstacleWeightedGrad b p u
      let O := {r : ℝ | Real.exp r ≤ T}
      let ν := volume.restrict O
      let S r := centralBand (c/1536) (1536*C) s v (Real.exp r)
      let V r x := scalePrimitive v (Real.exp r) x/s
      let H r x := actualCentralProfile c C (V r x)
      let dH r x := deriv (actualCentralProfile c C) (V r x) • (s⁻¹ • scalePrimitiveGradient v (Real.exp r) x)
      let H' r x := 1-sharpHighMovingCutoff s (Real.exp r) (v (Real.exp r)) x
      let dH' r x := -gradS (sharpHighMovingCutoff s (Real.exp r) (v (Real.exp r))) x
      let I r := ∫ x in S r,W x*⟪A x (dH r x),dH r x⟫_ℝ ∂weighted ρ
      let E₀ := singleMellinEnergy p h s T b M u q y
      let U (j : ℤ) := {r : ℝ | Real.exp r ≤ T ∧ (2:ℝ)^(j+3)*Real.exp 1920000*(2^52:ℝ)*(Real.exp r)^48 ≤ 1}
      Integrable I ν →
      ∃ Z₃ Z₁ : (r : ℝ) → rankThreeSobolevSpace n (Real.exp r),
      ∃ Y₃ Y₁ : ℤ → (r : ℝ) → rankThreeSobolevSpace n (Real.exp r),
        (∀ F : SmoothRankThreeFields n, Measurable (fun r ↦ ⟪Z₃ r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ)) ∧
        (∀ F : SmoothRankThreeFields n, Measurable (fun r ↦ ⟪Z₁ r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ)) ∧
        (∀ (j : ℤ) (F : SmoothRankThreeFields n), Measurable (fun r ↦ ⟪Y₃ j r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ)) ∧
        (∀ (j : ℤ) (F : SmoothRankThreeFields n), Measurable (fun r ↦ ⟪Y₁ j r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ)) ∧
        (∀ r ∈ O, RankOne.IsWeakVector hn (Z₁ r)) ∧
        (∀ j r, r ∈ U j → RankOne.IsWeakVector hn (Y₁ j r)) ∧
        (∀ r ∈ O, ∀ F : SmoothRankThreeFields n, ⟪rankThreeSobolevJet n (Real.exp r) F,Z₃ r⟫_ℝ =
          ∫ x,normalTensorSobolevPair ρ (W*H r) A (fun z ↦ H r z • dW z+W z • dH r z) F.val x ∂round n) ∧
        (∀ r ∈ O, ∀ F : RankOne.SmoothTangent n, ⟪Z₁ r,rankThreeSobolevJet n (Real.exp r) (RankOne.smoothEmbed n F)⟫_ℝ =
          ∫ x,⟪ρ x • A x (H r x • dW x+W x • dH r x),F.val x⟫_ℝ ∂round n) ∧
        (∀ j r, r ∈ U j → ∀ F : SmoothRankThreeFields n, ⟪rankThreeSobolevJet n (Real.exp r) F,Y₃ j r⟫_ℝ =
          ∫ x,movingDualBandCutoff s (v (Real.exp r)) j x*normalTensorSobolevPair ρ (W*H' r) A
            (fun z ↦ H' r z • dW z+W z • dH' r z) F.val x ∂round n) ∧
        (∀ j r, r ∈ U j → ∀ F : RankOne.SmoothTangent n, ⟪Y₁ j r,rankThreeSobolevJet n (Real.exp r) (RankOne.smoothEmbed n F)⟫_ℝ =
          ∫ x,⟪(movingDualBandCutoff s (v (Real.exp r)) j x*ρ x) • A x
            (H' r x • dW x+W x • dH' r x),F.val x⟫_ℝ ∂round n) ∧
        (∀ j r, r ∉ U j → Y₃ j r = 0 ∧ Y₁ j r = 0) ∧
        ∀ F : Finset ℤ,
          let g z := (96/z^97)*(∫ r,∑ j ∈ F,
            (|⟪Y₃ j r,rankThreeDistributionPrimitive hn (Real.exp_pos r) (singleMellinCap_nonneg r z) (Z₃ r)⟫_ℝ|+
             |⟪Y₁ j r,rankThreeDistributionPrimitive hn (Real.exp_pos r) (singleMellinCap_nonneg r z) (Z₁ r)⟫_ℝ|) ∂ν)
          (∀ z > 1, Integrable (fun r ↦ ∑ j ∈ F,
            (|⟪Y₃ j r,rankThreeDistributionPrimitive hn (Real.exp_pos r) (singleMellinCap_nonneg r z) (Z₃ r)⟫_ℝ|+
             |⟪Y₁ j r,rankThreeDistributionPrimitive hn (Real.exp_pos r) (singleMellinCap_nonneg r z) (Z₁ r)⟫_ℝ|)) ν) ∧
          IntegrableOn g (Ioi 1) ∧ ∫ z in Ioi 1,g z ≤
            K₀*Real.sqrt (E₀+s*(∫ x,W x ∂weighted ρ))*Real.sqrt (E₀+s*∫ r,I r ∂ν) := by
  classical
  obtain ⟨D₃,hD₃,hY₃⟩ := actual_high_band_curl_trajectory hε hε₁ hb hM
  obtain ⟨D₁,hD₁,hY₁⟩ := actual_high_band_vector_trajectory hε hε₁ hb hM
  obtain ⟨E₃,hE₃,hZ₃⟩ := actual_central_curl_trajectory hε hε₁ hb hM hc hcC
  obtain ⟨E₁,hE₁,hZ₁⟩ := actual_central_vector_trajectory hε hε₁ hb hM hc hcC
  let D := D₃+D₁
  let E := E₃+E₁
  let L := commonBandLength (c/1536) (1536*C)
  let L' := commonBandLength 1 64
  let B := max (Real.log 2) (Components.radius (c/768) (768*C))
  have hC := hc.trans_le hcC
  have hL : 0 ≤ L := commonBandLength_nonneg (by positivity) (by linarith only [hc,hcC])
  have hL' : 0 ≤ L' := commonBandLength_nonneg (by norm_num) (by norm_num)
  have hD : 0 ≤ D := add_nonneg hD₃ hD₁
  have hE : 0 ≤ E := add_nonneg hE₃ hE₁
  have hB : 0 ≤ B := (Real.log_pos (by norm_num : (1:ℝ) < 2)).le.trans (le_max_left _ _)
  obtain ⟨K₁,hK₁,hAvg⟩ := actual_single_mellin_averaged_distributions hB hD
  let K₀ := 2*K₁*Real.sqrt (1+L')*Real.sqrt ((1+E)*(1+L))
  refine ⟨K₀,by unfold K₀; positivity,?_⟩
  intro n hn hn₂ ρ A p h s hs u q y hq hXq hq₀ hu hEq T hT hT₁ hTU hTime hsmall
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let W := obstacleWeight b (weightedH2Value p u)
  let dW := obstacleWeightedGrad b p u
  let O := {r : ℝ | Real.exp r ≤ T}
  let ν := volume.restrict O
  let S r := centralBand (c/1536) (1536*C) s v (Real.exp r)
  let V r x := scalePrimitive v (Real.exp r) x/s
  let H r x := actualCentralProfile c C (V r x)
  let dH r x := deriv (actualCentralProfile c C) (V r x) • (s⁻¹ • scalePrimitiveGradient v (Real.exp r) x)
  let I r := ∫ x in S r,W x*⟪A x (dH r x),dH r x⟫_ℝ ∂weighted ρ
  let J := singleMellinLocalEnergy (A := A) p s b M u q y v (c/1536) (1536*C)
  let E₀ := singleMellinEnergy p h s T b M u q y
  let U (j : ℤ) := {r : ℝ | Real.exp r ≤ T ∧ (2:ℝ)^(j+3)*Real.exp 1920000*(2^52:ℝ)*(Real.exp r)^48 ≤ 1}
  dsimp only
  intro hIi
  change Integrable I ν at hIi
  obtain ⟨Z₃,hZ₃m,hZ₃B,hZ₃s,hZ₃P,hZ₃o⟩ := hZ₃ hn hn₂ p h hs u q y hq hXq hq₀ hu hT hT₁ hTU hsmall
  obtain ⟨Z₁,hZ₁m,hZ₁B,hZ₁s,hZ₁P,hZ₁o⟩ := hZ₁ hn hn₂ p h hs u q y hq hXq hq₀ hu hT hT₁ hTU hsmall
  choose Y₃ hY₃m hY₃B hY₃s hY₃P hY₃o using hY₃ hn hn₂ p h hs u q y hq hXq hq₀ hu hT hT₁ hTU
  choose Y₁ hY₁m hY₁B hY₁s hY₁P hY₁o using hY₁ hn hn₂ p h hs u q y hq hXq hq₀ hu hT hT₁ hTU
  refine ⟨Z₃,Z₁,Y₃,Y₁,hZ₃B,hZ₁B,hY₃B,hY₁B,(fun r hr ↦ (hZ₁s r hr).2.1),(fun j r hr ↦ (hY₁s j r hr).2.1),
    hZ₃P,hZ₁P,hY₃P,hY₁P,fun j r hr ↦ ⟨hY₃o j r hr,hY₁o j r hr⟩,?_⟩
  intro F
  have hE₀ : 0 ≤ E₀ := singleMellinEnergy_nonneg p h hs.le hT.le b M u q y
  have hI₀ (r : ℝ) : 0 ≤ I r := integral_nonneg_of_ae (ae_restrict_of_ae (h.2.2.1.2.1.mono fun x hx ↦
    mul_nonneg (obstacleWeight_nonneg _ _ _) ((h.2.2.2 x hx).2.1.2.2.1 _)))
  have hJ₀ (r : ℝ) : 0 ≤ J r := singleMellinLocalEnergy_nonneg p h hs.le b M u q y v _ _ r
  have hIv : 0 ≤ ∫ r,I r ∂ν := integral_nonneg hI₀
  have hJB := actual_single_curl_cost_time hn p h hs hε hb.le hM u q y hq hq₀ hu hEq hT hTU
    (show 0 < c/1536 by positivity) (show c/1536 ≤ 1536*C by linarith only [hc,hcC])
  have hIZ : Integrable (fun r ↦ E*(J r+s*I r)) ν := (hJB.1.add (hIi.const_mul _)).const_mul _
  have hMZ : (∫ r,E*(J r+s*I r) ∂ν) ≤ (1+E)*(1+L)*(E₀+s*∫ r,I r ∂ν) := by
    have hJi : Integrable J ν := hJB.1
    have hh : (∫ r,J r ∂ν) ≤ L*E₀ := hJB.2
    rw [integral_const_mul,integral_add hJi (hIi.const_mul _),integral_const_mul]
    have h₁ := mul_le_mul_of_nonneg_left hh hE
    nlinarith only [h₁,show 0 ≤ L*E₀ by positivity,show 0 ≤ E*E₀ by positivity,
      show 0 ≤ s*(∫ r,I r ∂ν) by positivity,show 0 ≤ L*s*(∫ r,I r ∂ν) by positivity,
      show 0 ≤ E*L*s*(∫ r,I r ∂ν) by positivity,hE₀]
  have hO : MeasurableSet O := measurableSet_le Real.measurable_exp measurable_const
  have hZbound (Z : (r : ℝ) → rankThreeSobolevSpace n (Real.exp r)) (hZm : Measurable (fun r ↦ ‖Z r‖^2))
      (hZ : ∀ r ∈ O, ‖Z r‖^2 ≤ E*(J r+s*I r)) :
      MemLp (fun r ↦ ‖Z r‖) 2 ν ∧ (∫ r,‖Z r‖^2 ∂ν) ≤ (1+E)*(1+L)*(E₀+s*∫ r,I r ∂ν) := by
    have hZsq : Integrable (fun r ↦ ‖Z r‖^2) ν := hIZ.mono' hZm.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem hO] with r hr
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hZ r hr)
    have hZNm : Measurable (fun r ↦ ‖Z r‖) := by
      have hh : Measurable (fun r ↦ Real.sqrt (‖Z r‖^2)) := Real.continuous_sqrt.measurable.comp hZm
      simpa only [Real.sqrt_sq (norm_nonneg _)] using hh
    exact ⟨(memLp_two_iff_integrable_sq hZNm.aestronglyMeasurable).2 hZsq,
      (integral_mono_ae hZsq hIZ ((ae_restrict_mem hO).mono hZ)).trans hMZ⟩
  have hZ₃N := hZbound Z₃ hZ₃m (fun r hr ↦ (hZ₃s r hr).1.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE₁) (add_nonneg (hJ₀ r) (mul_nonneg hs.le (hI₀ r)))))
  have hZ₁N := hZbound Z₁ hZ₁m (fun r hr ↦ (hZ₁s r hr).1.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hE₃) (add_nonneg (hJ₀ r) (mul_nonneg hs.le (hI₀ r)))))
  have hZS (Z : (r : ℝ) → rankThreeSobolevSpace n (Real.exp r))
      (hZS : ∀ r ∈ O, RankThreeDistributionSupported (Z r)
        {x | ‖x‖ = Real.sqrt n ∧ x ∈ centralBand (c/768) (768*C) s v (Real.exp r)}) :
      ∀ r ∈ O, RankThreeDistributionSupported (Z r) {x | ‖x‖ = Real.sqrt n ∧ |Real.log (v (Real.exp r) x)-Real.log s| ≤ B} := by
    intro r hr G hG
    exact hZS r hr G (fun x hx ↦ hG x ⟨hx.1,(single_centralBand_log_radius hs
      (show 0 < c/768 by positivity) (by linarith only [hc,hcC]) hx.2).trans (le_max_right _ _)⟩)
  have hYS (Y : ℤ → (r : ℝ) → rankThreeSobolevSpace n (Real.exp r))
      (hY : ∀ j r, r ∈ U j → RankThreeDistributionSupported (Y j r)
        {x | ‖x‖ = Real.sqrt n ∧ |Real.log (v (Real.exp r) x)-Real.log s-(j:ℝ)*Real.log 2| ≤ Real.log 2})
      (hOut : ∀ j r, r ∉ U j → Y j r = 0) :
      ∀ j ∈ F, ∀ r ∈ O, RankThreeDistributionSupported (Y j r)
        {x | ‖x‖ = Real.sqrt n ∧ |Real.log (v (Real.exp r) x)-Real.log s-(j:ℝ)*Real.log 2| ≤ B} := by
    intro j hj r hr G hG
    by_cases hU : r ∈ U j
    · exact hY j r hU G (fun x hx ↦ hG x ⟨hx.1,hx.2.trans (le_max_left _ _)⟩)
    · rw [hOut j r hU,inner_zero_left]
  let J₁ (j : ℤ) := singleMellinLocalEnergy (A := A) p s b M u q y v ((2:ℝ)^(j-3)) ((2:ℝ)^(j+3))
  let m (j : ℤ) (r : ℝ) := ∫ x in (v (Real.exp r) ⁻¹' Icc ((2:ℝ)^(j-3)*s) ((2:ℝ)^(j+3)*s)) ∩
      (v (Real.exp r) ⁻¹' Icc (s/(Real.exp r)^18) (2*(s/(Real.exp r)^18))),W x ∂weighted ρ
  let K := ∫ x,W x ∂weighted ρ
  have hK : 0 ≤ K := integral_nonneg (obstacleWeight_nonneg _ _)
  have hWInt : Integrable W (weighted ρ) := by
    have huB : ∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ M := by
      filter_upwards [obstacle_solution_below hn p h hs.le hε.le hu,hq] with x hx hy
      exact hx.trans ((le_abs_self _).trans hy)
    let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
    have hWma : AEStronglyMeasurable W (weighted ρ) := ((continuous_posPow 4).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (weightedH2Value p u)).sub (show AEStronglyMeasurable (fun _ : Amb n ↦ b) (weighted ρ) from aestronglyMeasurable_const)))
    refine memLp_one_iff_integrable.mp (MemLp.of_bound hWma (M^4) ?_)
    filter_upwards [huB] with x hx
    rw [Real.norm_of_nonneg (obstacleWeight_nonneg _ _ _)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith only [hb,hx]) hM) _
  have hMb (j : ℤ) (r : ℝ) : 0 ≤ m j r ∧ m j r ≤ K :=
    ⟨integral_nonneg (obstacleWeight_nonneg _ _),setIntegral_le_integral hWInt (ae_of_all _ (obstacleWeight_nonneg _ _))⟩
  have hJ₁ (j : ℤ) (r : ℝ) : 0 ≤ J₁ j r := singleMellinLocalEnergy_nonneg p h hs.le b M u q y v _ _ r
  have hDx {Y : ℤ → (r : ℝ) → rankThreeSobolevSpace n (Real.exp r)} {U₀ : ℝ} (hU₀ : U₀ ≤ D)
      (hY : ∀ j r, r ∈ U j → ‖Y j r‖^2 ≤ U₀*((1+(2:ℝ)^j)*J₁ j r+(2:ℝ)^j*s/Real.exp r*m j r))
      (hOut : ∀ j r, r ∉ U j → Y j r = 0) (j : ℤ) (r : ℝ) :
      ‖Y j r‖^2 ≤ D*((1+(2:ℝ)^j)*J₁ j r+(2:ℝ)^j*s/Real.exp r*m j r) := by
    have hp : 0 ≤ (1+(2:ℝ)^j)*J₁ j r+(2:ℝ)^j*s/Real.exp r*m j r := by positivity [hJ₁ j r,(hMb j r).1]
    by_cases hr : r ∈ U j
    · exact (hY j r hr).trans (mul_le_mul_of_nonneg_right hU₀ hp)
    · rw [hOut j r hr,norm_zero,zero_pow two_ne_zero]
      exact mul_nonneg hD hp
  have hJt (j : ℤ) := actual_single_dyadic_mellin_budget hn p h hs hε hb.le hM u q y hq hq₀ hu hEq hT hTU j
  have hApply (Z : (r : ℝ) → rankThreeSobolevSpace n (Real.exp r)) (Y : ℤ → (r : ℝ) → rankThreeSobolevSpace n (Real.exp r))
      (hZm : ∀ G : SmoothRankThreeFields n, Measurable (fun r ↦ ⟪Z r,rankThreeSobolevJet n (Real.exp r) G⟫_ℝ))
      (hYm : ∀ j, ∀ G : SmoothRankThreeFields n, Measurable (fun r ↦ ⟪Y j r,rankThreeSobolevJet n (Real.exp r) G⟫_ℝ))
      (hZs : ∀ r ∈ O, RankThreeDistributionSupported (Z r) {x | ‖x‖ = Real.sqrt n ∧ |Real.log (v (Real.exp r) x)-Real.log s| ≤ B})
      (hYs : ∀ j ∈ F, ∀ r ∈ O, RankThreeDistributionSupported (Y j r)
        {x | ‖x‖ = Real.sqrt n ∧ |Real.log (v (Real.exp r) x)-Real.log s-(j:ℝ)*Real.log 2| ≤ B})
      (hZn : MemLp (fun r ↦ ‖Z r‖) 2 ν)
      (hZN : (∫ r,‖Z r‖^2 ∂ν) ≤ (1+E)*(1+L)*(E₀+s*∫ r,I r ∂ν))
      (hYb : ∀ j r, ‖Y j r‖^2 ≤ D*((1+(2:ℝ)^j)*J₁ j r+(2:ℝ)^j*s/Real.exp r*m j r)) :
      let g z := (96/z^97)*(∫ r,∑ j ∈ F,|⟪Y j r,rankThreeDistributionPrimitive hn (Real.exp_pos r) (singleMellinCap_nonneg r z) (Z r)⟫_ℝ| ∂ν);
      (∀ z > 1, Integrable (fun r ↦ ∑ j ∈ F,|⟪Y j r,rankThreeDistributionPrimitive hn (Real.exp_pos r) (singleMellinCap_nonneg r z) (Z r)⟫_ℝ|) ν) ∧
      IntegrableOn g (Ioi 1) ∧ (∫ z in Ioi 1,g z) ≤
        (K₀/2)*Real.sqrt (E₀+s*K)*Real.sqrt (E₀+s*∫ r,I r ∂ν) := by
    have hBnd := hAvg hn p h hs hε hb.le hM u q hq hq₀ hu hT hT₁ hTime F Z Y hZm
      (fun j _ ↦ hYm j) hZs hYs hZn J₁ W (L'*E₀) K (mul_nonneg hL' hE₀) hK
      (fun j _ ↦ (hJt j).1) (fun j _ ↦ (hJt j).2) (fun j _ r _ ↦ hJ₁ j r)
      (fun j _ r _ ↦ ⟨(hMb j r).1,(hMb j r).2,hYb j r⟩)
    refine ⟨hBnd.1,hBnd.2.1,hBnd.2.2.trans ?_⟩
    have hK' : L'*E₀+s*K ≤ (1+L')*(E₀+s*K) := by
      nlinarith only [hE₀,mul_nonneg hs.le hK,mul_nonneg hL' (mul_nonneg hs.le hK)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hZN) hK₁.le) (Real.sqrt_le_sqrt hK')
      (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
    rw [Real.sqrt_mul (show 0 ≤ 1+L' by positivity),Real.sqrt_mul (show 0 ≤ (1+E)*(1+L) by positivity)]
    unfold K₀
    ring
  have hF₃ := hApply Z₃ Y₃ hZ₃B hY₃B (hZS Z₃ (fun r hr ↦ (hZ₃s r hr).2))
    (hYS Y₃ (fun j r hr ↦ (hY₃s j r hr).2) hY₃o) hZ₃N.1 hZ₃N.2
    (hDx (le_add_of_nonneg_right hD₁) (fun j r hr ↦ (hY₃s j r hr).1) hY₃o)
  have hF₁ := hApply Z₁ Y₁ hZ₁B hY₁B (hZS Z₁ (fun r hr ↦ (hZ₁s r hr).2.2))
    (hYS Y₁ (fun j r hr ↦ (hY₁s j r hr).2.2) hY₁o) hZ₁N.1 hZ₁N.2
    (hDx (le_add_of_nonneg_left hD₃) (fun j r hr ↦ (hY₁s j r hr).1) hY₁o)
  dsimp only at hF₃ hF₁ ⊢
  have hFm := (hF₃.2.1.add hF₁.2.1)
  let g₃ z r := ∑ j ∈ F,|⟪Y₃ j r,rankThreeDistributionPrimitive hn (Real.exp_pos r) (singleMellinCap_nonneg r z) (Z₃ r)⟫_ℝ|
  let g₁ z r := ∑ j ∈ F,|⟪Y₁ j r,rankThreeDistributionPrimitive hn (Real.exp_pos r) (singleMellinCap_nonneg r z) (Z₁ r)⟫_ℝ|
  have hInner (z : ℝ) (hz : 1 < z) : Integrable (g₃ z) ν ∧ Integrable (g₁ z) ν :=
    ⟨hF₃.1 z hz,hF₁.1 z hz⟩
  have hEqz (z : ℝ) (hz : 1 < z) :
    (96/z^97)*(∫ r,∑ j ∈ F,
      (|⟪Y₃ j r,rankThreeDistributionPrimitive hn (Real.exp_pos r) (singleMellinCap_nonneg r z) (Z₃ r)⟫_ℝ|+
       |⟪Y₁ j r,rankThreeDistributionPrimitive hn (Real.exp_pos r) (singleMellinCap_nonneg r z) (Z₁ r)⟫_ℝ|) ∂ν) =
    (96/z^97)*(∫ r,g₃ z r ∂ν)+(96/z^97)*(∫ r,g₁ z r ∂ν) := by
    simp_rw [Finset.sum_add_distrib]
    change (96/z^97)*(∫ r,g₃ z r+g₁ z r ∂ν) = _
    rw [integral_add (hInner z hz).1 (hInner z hz).2]
    ring
  have he := (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono hEqz
  have he' := Filter.EventuallyEq.symm he
  refine ⟨fun z hz ↦ ?_,hFm.congr he',?_⟩
  · simp_rw [Finset.sum_add_distrib]
    exact (hInner z hz).1.add (hInner z hz).2
  · rw [integral_congr_ae he,integral_add hF₃.2.1 hF₁.2.1]
    exact (add_le_add hF₃.2.2 hF₁.2.2).trans_eq (by ring)

end YauGap.Geometry
