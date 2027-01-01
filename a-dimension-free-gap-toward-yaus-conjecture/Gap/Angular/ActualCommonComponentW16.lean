module

public import Gap.Angular.ActualCommonHighCurlTrajectory
public import Gap.Angular.CommonRetainedCurlSum
public import Gap.Angular.CommonDyadicMellinBudget
public import Gap.Angular.CommonFullMellin
public import Gap.Angular.W16PhysicalPair

open MeasureTheory Filter Set InnerProductSpace
open scoped InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Endpoint YauGap.Recovery

set_option maxHeartbeats 1500000 in
/-- The whole retained common rank-three endpoint for a component.
Its normalized cost exposes the single inverse square root of the
component coefficient before the finite positive sum. -/
theorem actual_common_component_W16 {ε b M B₀ : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb : 0 < b) (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀) :
    ∃ C > 0, ∀ {n : ℕ} (hn : 0 < n) (hn₂ : 2 ≤ n)
      {ρ : Amb n → ℝ} {A : Amb n → End n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A}
      {s : ℝ} {ι : Type*} (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
      {i : ι} (hi : i ∈ Q.indices), Q.c i ≤ 1 →
      let O := Q.component i
      O.ε = ε → O.b = b → O.M = M → weightedH2Value p O.q ≠ 0 →
      (∀ᵐ x ∂weighted ρ, |weightedH2X p h.1.continuous s O.q x| ≤ O.M) →
      ∀ (y : RoundDomain n), weightedH2Value p O.q = weightedH2X p h.1.continuous s y →
      ∀ {T : ℝ}, 0 < T → T ≤ 1 → 2*T ≤ Q.U → 4*T^(11/12:ℝ) ≤ Q.U →
      (2^57:ℝ)*Real.exp 1920000*T^30 ≤ 1 →
      let v := Q.scale
      let W := O.weight
      let dW := obstacleWeightedGrad O.b p O.u
      let S := {r : ℝ | Real.exp r ≤ T}
      let ν := volume.restrict S
      let H r x := 1-sharpHighMovingCutoff s (Real.exp r) (v (Real.exp r)) x
      let dH r x := -gradS (sharpHighMovingCutoff s (Real.exp r) (v (Real.exp r))) x
      ∀ (Z : (r : ℝ) → rankThreeSobolevSpace n (Real.exp r)),
      (∀ F : SmoothRankThreeFields n, Measurable (fun r ↦ ⟪Z r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ)) →
      (∀ r ∈ S, RankThreeDistributionSupported (Z r)
        {x | ‖x‖ = Real.sqrt n ∧ |Real.log (v (Real.exp r) x)-Real.log s| ≤ max B₀ (Real.log 2)}) →
      MemLp (fun r ↦ ‖Z r‖) 2 ν →
      ∃ F : ℝ → ℝ → ℝ, Measurable (Function.uncurry F) ∧
        (∀ r ∈ S, ∃ hV : VolumeHOne (W*H r) (fun x ↦ H r x • dW x+W x • dH r x),
          ∀ {G : Amb n → ℝ} {dG : Amb n → Amb n} (hG : VolumeHOne G dG),
          (∀ U : SmoothRankThreeFields n, ⟪Z r,rankThreeSobolevJet n (Real.exp r) U⟫_ℝ =
            ∫ x,normalTensorSobolevPair ρ G A dG U.val x ∂round n) →
          ∀ z, F z r = angularRankThreePair (rotationTimeMixture hn 0 (singleMellinCap r z))
            (angularCurlSource h (volumeHOneAngularJet hG))
            (angularCurlSource h (volumeHOneAngularJet hV))) ∧
        let μ := volume.restrict (Ioi (1:ℝ))
        let g r := |∫ z,(96/z^97)*F z r ∂μ|
        let K := commonBandLength 1 64*commonComponentGlobalCurlBudget Q T (fun _ ↦ y) i +
          s*(∫ x,W x ∂weighted ρ)
        let B := C*(Real.sqrt (Q.c i))⁻¹*Real.sqrt (∫ r,‖Z r‖^2 ∂ν)*Real.sqrt K
        Integrable (fun z : ℝ×ℝ ↦ (96/z.1^97)*|F z.1 z.2|) (μ.prod ν) ∧
        (∫ z : ℝ×ℝ,(96/z.1^97)*|F z.1 z.2| ∂μ.prod ν) ≤ B ∧
        Integrable g ν ∧ (∫ r,g r ∂ν) ≤ B := by
  obtain ⟨D,hD,hTraj⟩ := actual_common_high_band_curl_trajectory hε hε₁ hb hM
  have hB : 0 ≤ max B₀ (Real.log 2) := hB₀.trans (le_max_left _ _)
  obtain ⟨C,hC,hMellin⟩ := actual_common_mellin_full_distribution hB hD
  refine ⟨C,hC,?_⟩
  intro n hn hn₂ ρ A p h s ι Q hs i hi hc₁
  let O := Q.component i
  change O.ε = ε → O.b = b → O.M = M → weightedH2Value p O.q ≠ 0 →
    (∀ᵐ x ∂weighted ρ, |weightedH2X p h.1.continuous s O.q x| ≤ O.M) → _
  intro hOε hOb hOM hq₀ hXq y hEq T hT hT₁ hTU hTime hShort v W dW S ν H dH Z hZ hZS hZn
  classical
  have hpos := Q.positive i hi
  let a := Real.sqrt (Q.c i)
  have ha : 0 < a := Real.sqrt_pos.mpr hpos
  have ha₂ : a^2 = Q.c i := Real.sq_sqrt hpos.le
  have hW : VolumeHOne W dW := common_component_HOne O hs
  have huB : ∀ᵐ x ∂weighted ρ, weightedH2Value p O.u x ≤ M := by
    filter_upwards [obstacle_solution_below hn p h hs.le O.ε_pos.le O.obstacle_eq,O.source_bound]
      with x hx hy
    exact hx.trans (((le_abs_self _).trans hy).trans_eq hOM)
  have hWB : ∀ᵐ x ∂round n, |W x| ≤ M^4 :=
    (Measure.absolutelyContinuous_of_le_smul p.le_weighted) (huB.mono fun x hx ↦ by
      change |obstacleWeight O.b (weightedH2Value p O.u) x| ≤ M^4
      rw [abs_of_nonneg (obstacleWeight_nonneg _ _ _)]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith only [hx,O.b_nonneg]) hM) _)
  have hWi : Integrable W (weighted ρ) := by
    rw [← hOM] at huB
    exact obstacleWeight_integrable p h O.u O.b O.M huB
  have hTrajs (j : ℤ) := hTraj hn hn₂ Q hs hi hc₁ hOε hOb hOM hq₀ hXq y hT hT₁ hTU j
  dsimp only at hTrajs
  choose Y₀ hYm hYw hYN hYP hOut using hTrajs
  let Y j r := a • Y₀ j r
  let U (j : ℤ) : Set ℝ := {r : ℝ | Real.exp r ≤ T ∧
    (2:ℝ)^(j+3)*Real.exp 1920000*(2^52:ℝ)*(Real.exp r)^48 ≤ 1}
  have hYS (j : ℤ) (r : ℝ) (_hr : r ∈ S) :
      RankThreeDistributionSupported (Y j r) {x | ‖x‖ = Real.sqrt n ∧
        |Real.log (v (Real.exp r) x)-Real.log s-(j:ℝ)*Real.log 2| ≤ max B₀ (Real.log 2)} := by
    intro F hF
    change ⟪a • Y₀ j r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ = 0
    rw [real_inner_smul_left (Y₀ j r) (rankThreeSobolevJet n (Real.exp r) F) a]
    by_cases hj : r ∈ U j
    · rw [(hYN j r hj).2 F (fun x hx ↦ hF x ⟨hx.1,hx.2.trans (le_max_right _ _)⟩),mul_zero]
    · rw [hOut j r hj,inner_zero_left,mul_zero]
  have hY (j : ℤ) (F : SmoothRankThreeFields n) :
      Measurable (fun r ↦ ⟪Y j r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ) := by
    convert (hYw j F).const_mul a using 1
    funext r
    exact real_inner_smul_left (Y₀ j r) (rankThreeSobolevJet n (Real.exp r) F) a
  have hFull (r : ℝ) (hr : r ∈ S) := by
    have ht := Real.exp_pos r
    have hrt : Real.exp r ≤ T := hr
    have hshort : (2^57:ℝ)*Real.exp 1920000*(Real.exp r)^30 ≤ 1 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hrt 30) (by positivity)).trans hShort
    exact common_retained_curl_tsum Q hs ht (by linarith only [hrt,hTU]) hshort W dW hW
      (pow_nonneg hM 4) hWB (fun j ↦ Y₀ j r)
      (fun j hj F ↦ hYP j r ⟨hr,hj⟩ F) (fun j hj ↦ hOut j r (fun he ↦ hj he.2))
  have hFin (r : ℝ) : ∃ I : Finset ℤ, ∀ j ∉ I, Y j r = 0 := by
    by_cases hr : r ∈ S
    · obtain ⟨I,hI⟩ := (hFull r hr).2.1
      exact ⟨I,fun j hj ↦ by simp [Y,hI j hj]⟩
    · exact ⟨∅,fun j _ ↦ by simp [Y,hOut j r (fun he ↦ hr he.1)]⟩
  let P (j : ℤ) r := centralBand ((2:ℝ)^(j-3)) ((2:ℝ)^(j+3)) s v (Real.exp r)
  let J (j : ℤ) r := commonComponentBandCurlBudget Q ((2:ℝ)^(j-3)) ((2:ℝ)^(j+3)) (fun _ ↦ y) i (Real.exp r)
  let KJ := commonBandLength 1 64*commonComponentGlobalCurlBudget Q T (fun _ ↦ y) i
  let KW := ∫ x,W x ∂weighted ρ
  have hE : 0 ≤ᵐ[weighted ρ] componentCurlEnergy O := by
    filter_upwards [obstacleRelativeEnergy_nonneg p h O.u O.b,h.2.2.1.2.1] with x hx hr
    exact add_nonneg hx (mul_nonneg (by positivity) ((h.2.2.2 x hr).2.1.2.2.1 _))
  have hKJ : 0 ≤ KJ := by
    unfold KJ commonComponentGlobalCurlBudget
    positivity [commonBandLength_nonneg (c := 1) (C := 64) (by norm_num) (by norm_num),
      integral_nonneg_of_ae hE]
  have hKW : 0 ≤ KW := integral_nonneg fun _ ↦ obstacleWeight_nonneg _ _ _
  have hJ (j : ℤ) : Integrable (J j) ν ∧ (∫ r,J j r ∂ν) ≤ KJ :=
    actual_common_dyadic_component_time hs hT hTU (fun _ ↦ y) i hEq j
  have hJ₀ (j : ℤ) (r : ℝ) : 0 ≤ J j r := by
    unfold J commonComponentBandCurlBudget
    exact add_nonneg
      (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
        (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
          (integral_nonneg fun _ ↦ sq_nonneg _)))
      (mul_nonneg hs.le (integral_nonneg_of_ae (ae_restrict_of_ae hE)))
  have hCut (j : ℤ) (r : ℝ) (hr : r ∈ S) :
      let t := Real.exp r
      let E := v t ⁻¹' Icc (s/t^18) (2*(s/t^18))
      let m := ∫ x in P j r∩E,W x ∂weighted ρ
      0 ≤ m ∧ m ≤ KW ∧ (‖Y j r‖^2) ≤ D*((1+(2:ℝ)^j)*J j r+(2:ℝ)^j*s/t*m) := by
    intro t E m
    have hm : 0 ≤ m := integral_nonneg fun _ ↦ obstacleWeight_nonneg _ _ _
    have hmB : m ≤ KW := setIntegral_le_integral hWi (ae_of_all _ fun _ ↦ obstacleWeight_nonneg _ _ _)
    refine ⟨hm,hmB,?_⟩
    have hRight : 0 ≤ D*((1+(2:ℝ)^j)*J j r+(2:ℝ)^j*s/t*m) := by positivity [hJ₀ j r]
    by_cases hu : r ∈ U j
    · have hBnd : ‖Y₀ j r‖^2 ≤ D*((1+(2:ℝ)^j)*J j r+(2:ℝ)^j*s/t*m)/Q.c i := (hYN j r hu).1
      change ‖a • Y₀ j r‖^2 ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_pow,ha₂]
      exact (mul_le_mul_of_nonneg_left hBnd hpos.le).trans_eq (by field_simp)
    · simpa only [Y,hOut j r hu,smul_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using hRight
  obtain ⟨hF,hFI,hFB,hG,hGB⟩ := hMellin hn Q hs hT hT₁ hTime Z Y hZ hY hFin hZS hYS hZn
    J W KJ KW hKJ hKW (fun j ↦ (hJ j).1) (fun j ↦ (hJ j).2) (fun j r _ ↦ hJ₀ j r) hCut
  let f z r := ⟪∑' j,Y j r,rankThreeDistributionPrimitive hn (Real.exp_pos r)
    (singleMellinCap_nonneg r z) (Z r)⟫_ℝ
  let F z r := a⁻¹*f z r
  have hF₀ (z r : ℝ) : F z r = ⟪∑' j,Y₀ j r,rankThreeDistributionPrimitive hn (Real.exp_pos r)
      (singleMellinCap_nonneg r z) (Z r)⟫_ℝ := by
    unfold F f Y
    rw [tsum_const_smul'',real_inner_smul_left,← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]
  refine ⟨F,hF.const_mul _,?_,?_⟩
  · intro r hr
    obtain ⟨hV,_,hVPair⟩ := hFull r hr
    refine ⟨hV,?_⟩
    intro G dG hG hZPair z
    rw [hF₀]
    symm
    exact angularRankThreePair_dual_primitive hn (Real.exp_pos r) (singleMellinCap_nonneg r z) _ _
      (Z r) (∑' j,Y₀ j r) (fun U ↦ (hZPair U).trans (angularCurlSource_test h hG U).symm)
      (fun U ↦ (hVPair U).trans (angularCurlSource_test h hV U).symm)
  · let μ := volume.restrict (Ioi (1:ℝ))
    have hFI' : Integrable (fun z : ℝ×ℝ ↦ (96/z.1^97)*|F z.1 z.2|) (μ.prod ν) :=
      (hFI.const_mul a⁻¹).congr (ae_of_all _ fun z ↦ by
        dsimp only [F]
        rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr ha.le)]
        ring)
    refine ⟨hFI',?_,?_⟩
    · have he (z : ℝ×ℝ) : (96/z.1^97)*|F z.1 z.2| = a⁻¹*((96/z.1^97)*|f z.1 z.2|) := by
        dsimp only [F]
        rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr ha.le)]
        ring
      simp_rw [he]
      rw [integral_const_mul,integral_prod _ hFI]
      simpa only [integral_const_mul] using
        (mul_le_mul_of_nonneg_left hFB (inv_nonneg.mpr ha.le)).trans_eq (by ring)
    · let g r := |∫ z in Ioi (1:ℝ),(96/z^97)*f z r|
      have he (r : ℝ) : |∫ z in Ioi (1:ℝ),(96/z^97)*F z r| = a⁻¹*g r := by
        unfold F g
        simp_rw [mul_left_comm (96 / _^97) a⁻¹]
        rw [integral_const_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr ha.le)]
      change Integrable (fun r ↦ |∫ z in Ioi (1:ℝ),(96/z^97)*F z r|) ν ∧ _
      simp_rw [he]
      refine ⟨hG.const_mul _,?_⟩
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hGB (inv_nonneg.mpr ha.le)).trans_eq (by ring)

end YauGap.Geometry
