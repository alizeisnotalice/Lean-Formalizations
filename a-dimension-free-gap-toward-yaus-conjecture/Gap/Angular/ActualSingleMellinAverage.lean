module

public import Gap.Angular.ActualSingleMellinDual
public import Gap.Angular.BorelRankThreePrimitive
public import Gap.Angular.MovingDualTransitionAbsorption
public import Gap.Angular.MovingDualAverage

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

/-- The original short heat endpoint on logarithmic time, extended by zero
for nonpositive Pareto parameters so the operator is defined globally. -/
def singleMellinCap (r z : ℝ) : ℝ := min (max 0 z*Real.exp r) ((Real.exp r)^(11/12:ℝ))

theorem singleMellinCap_nonneg (r z : ℝ) : 0 ≤ singleMellinCap r z :=
  le_min (mul_nonneg (le_max_left _ _) (Real.exp_nonneg _)) (Real.rpow_nonneg (Real.exp_nonneg _) _)

theorem singleMellinCap_measurable : Measurable (Function.uncurry singleMellinCap) :=
  (((measurable_const.max measurable_snd).mul (Real.measurable_exp.comp measurable_fst)).min
    ((Real.measurable_exp.comp measurable_fst).pow_const (11/12:ℝ)))

/-- The actual single moving heat and Pareto law give a single absolute
cross-pairing bound for a central trajectory and any finite family of
physical dyadic source trajectories. The localized energies are budgeted
before applying heat. Both tensor ranks use this same result. -/
theorem actual_single_mellin_averaged_distributions {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C > 0, ∀ {n : ℕ} (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
      (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
      {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
      (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
      (hq₀ : weightedH2Value p q ≠ 0)
      (hu : ∀ᵐ y ∂weighted ρ, max
        (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
        (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
      {T : ℝ}, 0 < T → T ≤ 1 → 4*T^(11/12:ℝ) ≤ ε^2/32 →
      let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
      let O := {r : ℝ | Real.exp r ≤ T}
      let ν := volume.restrict O
      ∀ (I : Finset ℤ) (Z : (r : ℝ) → rankThreeSobolevSpace n (Real.exp r))
        (Y : ℤ → (r : ℝ) → rankThreeSobolevSpace n (Real.exp r)),
      (∀ F : SmoothRankThreeFields n, Measurable (fun r ↦ ⟪Z r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ)) →
      (∀ j ∈ I, ∀ F : SmoothRankThreeFields n, Measurable (fun r ↦ ⟪Y j r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ)) →
      (∀ r ∈ O, RankThreeDistributionSupported (Z r) {x | ‖x‖ = Real.sqrt n ∧ |Real.log (v (Real.exp r) x)-Real.log s| ≤ B}) →
      (∀ j ∈ I, ∀ r ∈ O, RankThreeDistributionSupported (Y j r) {x | ‖x‖ = Real.sqrt n ∧
        |Real.log (v (Real.exp r) x)-Real.log s-(j:ℝ)*Real.log 2| ≤ B}) →
      MemLp (fun r ↦ ‖Z r‖) 2 ν →
      ∀ (J : ℤ → ℝ → ℝ) (W : Amb n → ℝ) (KJ KW : ℝ),
      0 ≤ KJ → 0 ≤ KW → (∀ j ∈ I, Integrable (J j) ν) → (∀ j ∈ I, ∫ r,J j r ∂ν ≤ KJ) →
      (∀ j ∈ I, ∀ r ∈ O, 0 ≤ J j r) →
      (∀ j ∈ I, ∀ r ∈ O,
        let t := Real.exp r
        let S := v t ⁻¹' Icc ((2:ℝ)^(j-3)*s) ((2:ℝ)^(j+3)*s)
        let E := v t ⁻¹' Icc (s/t^18) (2*(s/t^18))
        let m := ∫ x in S∩E,W x ∂weighted ρ
        0 ≤ m ∧ m ≤ KW ∧ ‖Y j r‖^2 ≤ D*((1+(2:ℝ)^j)*J j r+(2:ℝ)^j*s/t*m)) →
      let g z := (96/z^97)*(∫ r,∑ j ∈ I,
        |⟪Y j r,rankThreeDistributionPrimitive hn (Real.exp_pos r) (singleMellinCap_nonneg r z) (Z r)⟫_ℝ| ∂ν)
      (∀ z > 1, Integrable (fun r ↦ ∑ j ∈ I,
        |⟪Y j r,rankThreeDistributionPrimitive hn (Real.exp_pos r) (singleMellinCap_nonneg r z) (Z r)⟫_ℝ|) ν) ∧
      IntegrableOn g (Ioi 1) ∧ (∫ z in Ioi 1,g z) ≤
        C*Real.sqrt (∫ r,‖Z r‖^2 ∂ν)*Real.sqrt (KJ+s*KW) := by
  obtain ⟨A₀,a,hA₀,ha,hW12⟩ := actual_single_mellin_endpoint_dual
  let B₀ := 2*(max 0 B+4)+2
  have hB₀ : 0 ≤ B₀ := by unfold B₀; positivity
  obtain ⟨L,hL,hAbsorb⟩ := moving_dual_transition_absorption (B := B₀) ha hD hA₀.le
  obtain ⟨C,hC,hAvg⟩ := moving_dual_mellin_average (a := a/2) (by positivity) hB₀
  let C₀ := C*(1+L)*Real.sqrt 2
  refine ⟨C₀,by unfold C₀; positivity,?_⟩
  intro n hn ρ A p h s ε b M hs hε hb hM u q hq hq₀ hu T hT hT₁ hTime
  dsimp only
  intro I Z Y hZm hYm hZs hYs hZn J W KJ KW hKJ hKW hJInt hJB hJ₀ hCost
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let O := {r : ℝ | Real.exp r ≤ T}
  let ν := volume.restrict O
  let F (j : ℤ) (z r : ℝ) :=
    ⟪Y j r,rankThreeDistributionPrimitive hn (Real.exp_pos r) (singleMellinCap_nonneg r z) (Z r)⟫_ℝ
  have hFm (j : ℤ) (hj : j ∈ I) : Measurable (Function.uncurry (F j)) := by
    have hLm : Measurable (fun z : ℝ × ℝ ↦ singleMellinCap z.2 z.1) := singleMellinCap_measurable.comp measurable_swap
    exact rankThreePrimitive_pair_borel hn hLm (fun z ↦ singleMellinCap_nonneg z.2 z.1)
      (fun z ↦ Real.exp_pos z.2) (fun z ↦ Y j z.2) (fun z ↦ Z z.2)
        (fun G ↦ (hYm j hj G).comp measurable_snd) (fun G ↦ (hZm G).comp measurable_snd)
  let Q j r := Real.sqrt (J j r)+Real.sqrt (s*KW)*Real.exp r
  have hO : MeasurableSet O := measurableSet_le Real.measurable_exp measurable_const
  have hOE : O = Iic (Real.log T) := by
    ext r; change Real.exp r ≤ T ↔ r ≤ Real.log T
    exact ⟨fun hr ↦ (Real.exp_le_exp).mp (by rwa [Real.exp_log hT]),
      fun hr ↦ (Real.exp_le_exp.mpr hr).trans_eq (Real.exp_log hT)⟩
  have hExpI : Integrable (fun r : ℝ ↦ (Real.exp r)^2) ν := by
    have h := integrableOn_exp_mul_Iic (a := 2) (by norm_num) (Real.log T)
    rw [← hOE] at h
    exact h.congr (ae_of_all _ fun r ↦ by
      change Real.exp (2*r) = (Real.exp r)^2
      rw [pow_two,← Real.exp_add]; congr 1; ring)
  have hExpB : (∫ r,(Real.exp r)^2 ∂ν) ≤ 1 := by
    have hExp : Integrable Real.exp ν := by unfold ν; rw [hOE]; exact integrableOn_exp_Iic _
    have hLe := integral_mono_ae hExpI hExp (by
      filter_upwards [ae_restrict_mem (μ := volume) hO] with r hr
      exact pow_le_of_le_one (Real.exp_nonneg r) (hr.trans hT₁) (by norm_num : (2:ℕ) ≠ 0))
    unfold ν at hLe
    rw [hOE,integral_exp_Iic,Real.exp_log hT] at hLe
    simpa only [ν,hOE] using hLe.trans hT₁
  have hQ₁ (j : ℤ) (hj : j ∈ I) : MemLp (fun r ↦ Real.sqrt (J j r)) 2 ν := by
    refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable (hJInt j hj).aestronglyMeasurable)).2
      ((hJInt j hj).congr ?_)
    filter_upwards [ae_restrict_mem (μ := volume) hO] with r hr
    exact (Real.sq_sqrt (hJ₀ j hj r hr)).symm
  have hQ₂ : MemLp (fun r ↦ Real.sqrt (s*KW)*Real.exp r) 2 ν :=
    ((memLp_two_iff_integrable_sq Real.continuous_exp.aestronglyMeasurable).2 hExpI).const_mul _
  have hQP (j : ℤ) (hj : j ∈ I) : MemLp (Q j) 2 ν := (hQ₁ j hj).add hQ₂
  have hQB (j : ℤ) (hj : j ∈ I) : (∫ r,(Q j r)^2 ∂ν) ≤ 2*(KJ+s*KW) := by
    have hQR : Integrable (fun r ↦ 2*(J j r+s*KW*(Real.exp r)^2)) ν := ((hJInt j hj).add (hExpI.const_mul _)).const_mul _
    have hLe := integral_mono_ae ((memLp_two_iff_integrable_sq (hQP j hj).aestronglyMeasurable).mp (hQP j hj)) hQR (by
      filter_upwards [ae_restrict_mem (μ := volume) hO] with r hr
      unfold Q
      have h₁ := Real.sq_sqrt (hJ₀ j hj r hr)
      have h₂ := Real.sq_sqrt (mul_nonneg hs.le hKW)
      nlinarith only [sq_nonneg (Real.sqrt (J j r)-Real.sqrt (s*KW)*Real.exp r),h₁,
        congrArg (fun z : ℝ ↦ z*(Real.exp r)^2) h₂])
    rw [integral_const_mul,integral_add (hJInt j hj) (hExpI.const_mul _),integral_const_mul] at hLe
    nlinarith only [hLe,hJB j hj,mul_le_of_le_one_right (mul_nonneg hs.le hKW) hExpB]
  have hPair (j : ℤ) (hj : j ∈ I) (z : ℝ) (hz : 1 < z) : ∀ᵐ r ∂ν,
      |F j z r| ≤ L*(1+z)*Real.sqrt (1+(2:ℝ)^j)*
        Real.exp (-(a/2)*(max 0 (|(j:ℝ)| * Real.log 2-B₀-144*Real.log (1+z)))^2)* (‖Z r‖*Q j r) := by
    filter_upwards [ae_restrict_mem (μ := volume) hO] with r hr
    let t := Real.exp r
    let z' := min z (t^(-(1/12:ℝ)))
    have ht : 0 < t := Real.exp_pos _
    have ht₁ := hr.trans hT₁
    have hz' : 0 < z' := lt_min (zero_lt_one.trans hz) (Real.rpow_pos_of_pos ht _)
    have hL' : singleMellinCap r z = z'*t := by
      unfold singleMellinCap z'
      change min (max 0 z*t) (t^(11/12:ℝ)) = min z (t^(-(1/12:ℝ)))*t
      rw [max_eq_right (zero_lt_one.trans hz).le,min_mul_of_nonneg _ _ ht.le]
      congr 1
      calc
        t^(11/12:ℝ) = t^(-(1/12:ℝ)+(1:ℝ)) := by norm_num
        _ = t^(-(1/12:ℝ))*t := by rw [Real.rpow_add ht,Real.rpow_one]
    have hCap : 0 < singleMellinCap r z := hL'.symm ▸ mul_pos hz' ht
    have htLT : t ≤ t^(11/12:ℝ) := by
      calc
        t = t^(1:ℝ) := (Real.rpow_one t).symm
        _ ≤ t^(11/12:ℝ) := Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by norm_num)
    have hTime' : 2*(t+singleMellinCap r z) ≤ ε^2/32 := by
      have hM : singleMellinCap r z ≤ t^(11/12:ℝ) := min_le_right _ _
      have hp := Real.rpow_le_rpow ht.le hr (by norm_num : (0:ℝ) ≤ 11/12)
      linarith only [hM,htLT,hp,hTime]
    have hW := hW12 hn p h hs hε hb hM u q hq hq₀ hu ht hCap hTime' hL'.le B j (Y j r) (Z r)
      (hYs j hj r hr) (hZs r hr)
    have hJr := hJ₀ j hj r hr
    obtain ⟨hM₀,hMW,hY⟩ := hCost j hj r hr
    have hE := hAbsorb (v t) W (weighted ρ) hs ht ht₁ hz'.le (min_le_left _ _) (min_le_right _ _)
      hJr hKW (norm_nonneg (Y j r)) (norm_nonneg (Z r)) j hM₀ hMW hY hW
    exact hE.trans_eq (by unfold Q; ring)
  have hMajor (j : ℤ) (hj : j ∈ I) (z : ℝ) (hz : 1 < z) : ∀ᵐ r ∂ν,
      |F j z r| ≤ (1+z)*Real.sqrt (1+(2:ℝ)^j)*
        Real.exp (-(a/2)*(max 0 (|(j:ℝ)| * Real.log 2-B₀-144*Real.log (1+z)))^2)*
        (|(1+L)*‖Z r‖| * |Q j r|) := by
    filter_upwards [hPair j hj z hz] with r hr
    let K := (1+z)*Real.sqrt (1+(2:ℝ)^j)*
      Real.exp (-(a/2)*(max 0 (|(j:ℝ)| * Real.log 2-B₀-144*Real.log (1+z)))^2)
    have hz₀ := zero_lt_one.trans hz
    have hK : 0 ≤ K := by unfold K; positivity
    have hQ : 0 ≤ Q j r := by unfold Q; positivity
    have hLZ : 0 ≤ (1+L)*‖Z r‖ := by positivity
    change |F j z r| ≤ K*(|(1+L)*‖Z r‖| * |Q j r|)
    rw [abs_of_nonneg hLZ,abs_of_nonneg hQ]
    have hR : |F j z r| ≤ L*(K*(‖Z r‖*Q j r)) := hr.trans_eq (by unfold K; ring)
    calc
      _ ≤ L*(K*(‖Z r‖*Q j r)) := hR
      _ ≤ (1+L)*(K*(‖Z r‖*Q j r)) := mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity)
      _ = _ := by ring
  have hAvg' := hAvg ν I (fun r ↦ (1+L)*‖Z r‖) Q (2*(KJ+s*KW)) (by positivity)
    (hZn.const_mul _) hQP hQB F hFm hMajor
  refine ⟨hAvg'.1,hAvg'.2.1,hAvg'.2.2.trans_eq ?_⟩
  simp_rw [mul_pow,integral_const_mul,Real.sqrt_mul (show 0 ≤ (1+L)^2 by positivity),Real.sqrt_sq (show 0 ≤ 1+L by positivity),Real.sqrt_mul (show 0 ≤ (2:ℝ) by norm_num)]
  unfold C₀
  ring

end YauGap.Geometry
