module

public import Gap.Angular.ActualCommonHighVectorTrajectory
public import Gap.Angular.CommonRetainedVectorSum
public import Gap.Angular.CommonDyadicMellinBudget
public import Gap.Angular.CommonFullMellin
public import Gap.Angular.W16PhysicalPair

open MeasureTheory Filter Set InnerProductSpace
open scoped InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Endpoint YauGap.Recovery

/-- The actual common rank-one high endpoint, with no finite dyadic
truncation, paired with a central weak current in the same rotation heat. -/
theorem actual_common_vector_W16 {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    ∃ C > 0, ∀ {n : ℕ} (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
      {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
      {T : ℝ}, 0 < T → T ≤ 1 → 2*T ≤ Q.U → 4*T^(11/12:ℝ) ≤ Q.U →
      (2^57:ℝ)*Real.exp 1920000*T^30 ≤ 1 →
      let v := Q.scale
      let W := Q.weight
      let dW := Transport.commonGradient Q
      let O := {r : ℝ | Real.exp r ≤ T}
      let ν := volume.restrict O
      let H r x := 1-sharpHighMovingCutoff s (Real.exp r) (v (Real.exp r)) x
      let dH r x := -gradS (sharpHighMovingCutoff s (Real.exp r) (v (Real.exp r))) x
      ∀ (Z : (r : ℝ) → rankThreeSobolevSpace n (Real.exp r)),
      (∀ F : SmoothRankThreeFields n, Measurable (fun r ↦ ⟪Z r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ)) →
      (∀ r ∈ O, RankThreeDistributionSupported (Z r)
        {x | ‖x‖ = Real.sqrt n ∧ |Real.log (v (Real.exp r) x)-Real.log s| ≤ max B₀ (Real.log 2)}) →
      MemLp (fun r ↦ ‖Z r‖) 2 ν →
      ∃ F : ℝ → ℝ → ℝ, Measurable (Function.uncurry F) ∧
        (∀ r ∈ O, ∃ hV : VolumeHOne (W*H r) (fun x ↦ H r x • dW x+W x • dH r x),
          ∀ {G : Amb n → ℝ} {dG : Amb n → Amb n} (hG : VolumeHOne G dG),
          RankOne.IsWeakVector hn (Z r) →
          (∀ U : RankOne.SmoothTangent n, ⟪Z r,rankThreeSobolevJet n (Real.exp r) (RankOne.smoothEmbed n U)⟫_ℝ =
            ∫ x,⟪ρ x • A x (dG x),U.val x⟫_ℝ ∂round n) →
          ∀ z, F z r = angularVectorPair (rotationTimeMixture hn 0 (singleMellinCap r z))
            (angularCurrentSource h (volumeHOneAngularJet hG))
            (angularCurrentSource h (volumeHOneAngularJet hV))) ∧
        let μ := volume.restrict (Ioi (1:ℝ))
        let g r := |∫ z,(96/z^97)*F z r ∂μ|
        let K := s*commonBandLength 1 64*(∫ x,commonFisherBase Q x ∂weighted ρ) + s*(∫ x,W x ∂weighted ρ)
        let B := C*Real.sqrt (∫ r,‖Z r‖^2 ∂ν)*Real.sqrt K
        Integrable (fun z : ℝ×ℝ ↦ (96/z.1^97)*|F z.1 z.2|) (μ.prod ν) ∧
        (∫ z : ℝ×ℝ,(96/z.1^97)*|F z.1 z.2| ∂μ.prod ν) ≤ B ∧
        Integrable g ν ∧ (∫ r,g r ∂ν) ≤ B := by
  obtain ⟨D,hD,hTraj⟩ := actual_common_high_band_vector_trajectory
  have hB : 0 ≤ max B₀ (Real.log 2) := hB₀.trans (le_max_left _ _)
  obtain ⟨C,hC,hMellin⟩ := actual_common_mellin_full_distribution hB hD
  refine ⟨C,hC,?_⟩
  intro n hn ρ A p h s ι Q hs T hT hT₁ hTU hTime hShort v W dW O ν H dH Z hZ hZS hZn
  classical
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  have hW := actual_common_weight_HOne Q hs.le
  let M := ∑ i ∈ Q.indices,Q.c i*(Q.component i).M^4
  have hM : 0 ≤ M := Finset.sum_nonneg fun i hi ↦ mul_nonneg (Q.positive i hi).le
    (pow_nonneg (Q.component i).M_nonneg _)
  have hW₀ := (Q.weight_bounded hs.le).1
  have hWB : ∀ᵐ x ∂round n, |W x| ≤ M := (Measure.absolutelyContinuous_of_le_smul p.le_weighted)
    ((Q.weight_bounded hs.le).2.2.mono fun x hx ↦ by rwa [abs_of_nonneg (hW₀ x)])
  have hWi : Integrable W (weighted ρ) := by
    exact Integrable.of_bound (Q.weight_bounded hs.le).2.1 M
      ((Q.weight_bounded hs.le).2.2.mono fun x hx ↦ by rwa [Real.norm_of_nonneg (hW₀ x)])
  have hTrajs (j : ℤ) := hTraj hn Q hs hT hTU j
  dsimp only at hTrajs
  choose Y hYm hYw hYN hYP hOut using hTrajs
  let U (j : ℤ) : Set ℝ := {r : ℝ | Real.exp r ≤ T ∧
    (2:ℝ)^(j+3)*Real.exp 1920000*(2^52:ℝ)*(Real.exp r)^48 ≤ 1}
  have hYS (j : ℤ) (r : ℝ) (_hr : r ∈ O) :
      RankThreeDistributionSupported (Y j r) {x | ‖x‖ = Real.sqrt n ∧
        |Real.log (v (Real.exp r) x)-Real.log s-(j:ℝ)*Real.log 2| ≤ max B₀ (Real.log 2)} := by
    by_cases hj : r ∈ U j
    · intro F hF
      exact (hYN j r hj).2.2 F (fun x hx ↦ hF x ⟨hx.1,hx.2.trans (le_max_right _ _)⟩)
    · intro F _
      rw [hOut j r hj,inner_zero_left]
  have hFull (r : ℝ) (hr : r ∈ O) := by
    have ht := Real.exp_pos r
    have hrt : Real.exp r ≤ T := hr
    have hshort : (2^57:ℝ)*Real.exp 1920000*(Real.exp r)^30 ≤ 1 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hrt 30) (by positivity)).trans hShort
    exact common_retained_vector_tsum Q hs ht (by linarith only [hrt,hTU]) hshort W dW hW hM hWB
      (fun j ↦ Y j r) (fun j hj ↦ (hYN j r ⟨hr,hj⟩).2.1)
      (fun j hj F ↦ hYP j r ⟨hr,hj⟩ F) (fun j hj ↦ hOut j r (fun he ↦ hj he.2))
  have hFin (r : ℝ) : ∃ I : Finset ℤ, ∀ j ∉ I, Y j r = 0 := by
    by_cases hr : r ∈ O
    · exact (hFull r hr).2.1
    · exact ⟨∅,fun j _ ↦ hOut j r (fun he ↦ hr he.1)⟩
  let S (j : ℤ) r := centralBand ((2:ℝ)^(j-3)) ((2:ℝ)^(j+3)) s v (Real.exp r)
  let J (j : ℤ) r := s*(∫ x in S j r,commonFisherBase Q x ∂weighted ρ)
  let KJ := s*commonBandLength 1 64*(∫ x,commonFisherBase Q x ∂weighted ρ)
  let KW := ∫ x,W x ∂weighted ρ
  have hBase₀ : 0 ≤ᵐ[weighted ρ] commonFisherBase Q := h.2.2.1.2.1.mono fun x hx ↦
    add_nonneg (hW₀ x) (div_nonneg ((h.2.2.2 x hx).2.1.2.2.1 _) (hW₀ x))
  have hKJ : 0 ≤ KJ := mul_nonneg
    (mul_nonneg hs.le (commonBandLength_nonneg (by norm_num) (by norm_num))) (integral_nonneg_of_ae hBase₀)
  have hKW : 0 ≤ KW := integral_nonneg hW₀
  have hBase := (common_fisher_base_budget Q hs).1
  have hJ (j : ℤ) : Integrable (J j) ν ∧ (∫ r,J j r ∂ν) ≤ KJ := by
    obtain ⟨he,hb⟩ := common_dyadic_band_log_integral hs hT hTU h.2.2.1.2.1 hBase hBase₀ j
    refine ⟨he.const_mul _,?_⟩
    unfold J
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hb hs.le).trans_eq (by unfold KJ; ring)
  have hJ₀ (j : ℤ) (r : ℝ) : 0 ≤ J j r :=
    mul_nonneg hs.le (integral_nonneg_of_ae (ae_restrict_of_ae hBase₀))
  have hCut (j : ℤ) (r : ℝ) (hr : r ∈ O) :
      let t := Real.exp r
      let E := v t ⁻¹' Icc (s/t^18) (2*(s/t^18))
      let m := ∫ x in S j r∩E,W x ∂weighted ρ
      0 ≤ m ∧ m ≤ KW ∧ (‖Y j r‖^2) ≤ D*((1+(2:ℝ)^j)*J j r+(2:ℝ)^j*s/t*m) := by
    intro t E m
    have hm : 0 ≤ m := integral_nonneg hW₀
    have hmB : m ≤ KW := setIntegral_le_integral hWi (ae_of_all _ hW₀)
    refine ⟨hm,hmB,?_⟩
    have hRight : 0 ≤ D*((1+(2:ℝ)^j)*J j r+(2:ℝ)^j*s/t*m) := by positivity [hJ₀ j r]
    by_cases hu : r ∈ U j
    · refine (hYN j r hu).1.trans ?_
      change D*(2:ℝ)^j*(J j r+s/t*m) ≤ D*((1+(2:ℝ)^j)*J j r+(2:ℝ)^j*s/t*m)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hD
      calc
        _ ≤ (2:ℝ)^j*(J j r+s/t*m)+J j r := le_add_of_nonneg_right (hJ₀ j r)
        _ = _ := by ring
    · simpa only [hOut j r hu,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using hRight
  obtain ⟨hF,hFI,hFB,hG,hGB⟩ := hMellin hn Q hs hT hT₁ hTime Z Y hZ hYw hFin hZS hYS hZn
    J W KJ KW hKJ hKW (fun j ↦ (hJ j).1) (fun j ↦ (hJ j).2) (fun j r _ ↦ hJ₀ j r) hCut
  let F z r := ⟪∑' j,Y j r,rankThreeDistributionPrimitive hn (Real.exp_pos r)
    (singleMellinCap_nonneg r z) (Z r)⟫_ℝ
  refine ⟨F,hF,?_,hFI,?_,hG,hGB⟩
  · intro r hr
    obtain ⟨hV,_,hVPair,hVWeak⟩ := hFull r hr
    refine ⟨hV,?_⟩
    intro G dG hG hZWeak hZPair z
    symm
    exact angularVectorPair_dual_primitive hn (Real.exp_pos r) (singleMellinCap_nonneg r z) _ _
      (Z r) (∑' j,Y j r) (angularCurrentSource_tangent h hG) (angularCurrentSource_tangent h hV)
      hZWeak hVWeak (fun U ↦ (hZPair U).trans (angularCurrentSource_test h hG U).symm)
      (fun U ↦ (hVPair U).trans (angularCurrentSource_test h hV U).symm)
  · rw [integral_prod _ hFI]
    simpa only [integral_const_mul] using hFB

end YauGap.Geometry
