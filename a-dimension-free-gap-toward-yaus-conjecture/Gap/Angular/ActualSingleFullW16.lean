module

public import Gap.Angular.ActualSingleW16
public import Gap.Angular.W16TrajectorySum
public import Gap.Angular.ActualHighSourceUnpartition
public import Gap.Angular.W16PhysicalPair
public import Gap.Angular.W16MellinJensen
public import Gap.Angular.ActualW16ProfileEnergy

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

/-- The unpartitioned physical (W16) in the exact capped Pareto heat law.
This bounds the integral of the absolute values before the Pareto average
and keeps the two actual weak sources of (W20). -/
theorem actual_single_W16 {ε b M c C : ℝ}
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
      (1536*C)*Real.exp 1920000*(2^52:ℝ)*T^48 ≤ 1 → (2^57:ℝ)*Real.exp 1920000*T^30 ≤ 1 →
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
      ∃ F₃ F₁ : ℝ → ℝ → ℝ,
        Measurable (Function.uncurry F₃) ∧ Measurable (Function.uncurry F₁) ∧
        (∀ r ∈ O, ∃ hG : VolumeHOne (W*H r) (fun x ↦ H r x • dW x+W x • dH r x),
          ∃ hV : VolumeHOne (W*H' r) (fun x ↦ H' r x • dW x+W x • dH' r x),
            ∀ z : ℝ,
            let μ := rotationTimeMixture hn 0 (singleMellinCap r z)
            F₃ z r = angularRankThreePair μ (angularCurlSource h (volumeHOneAngularJet hG))
              (angularCurlSource h (volumeHOneAngularJet hV)) ∧
            F₁ z r = angularVectorPair μ (angularCurrentSource h (volumeHOneAngularJet hG))
              (angularCurrentSource h (volumeHOneAngularJet hV))) ∧
        let g z := (96/z^97)*(∫ r,|F₃ z r|+|F₁ z r| ∂ν)
        let g₀ r := |∫ z in Ioi 1,(96/z^97)*F₃ z r|+|∫ z in Ioi 1,(96/z^97)*F₁ z r|
        IntegrableOn g (Ioi 1) ∧ (∫ z in Ioi 1,g z ≤
          K₀*Real.sqrt (E₀+s*(∫ x,W x ∂weighted ρ))*Real.sqrt (E₀+s*∫ r,I r ∂ν)) ∧
        Integrable g₀ ν ∧ (∫ r,g₀ r ∂ν) ≤
          K₀*Real.sqrt (E₀+s*(∫ x,W x ∂weighted ρ))*Real.sqrt (E₀+s*∫ r,I r ∂ν) := by
  classical
  obtain ⟨K₀,hK₀,hFinite⟩ := actual_single_W16_finite hε hε₁ hb hM hc hcC
  obtain ⟨_,_,hCentral⟩ := actual_single_primitive_curl_dual hε hε₁ hb hM hc hcC
  obtain ⟨_,_,hHigh⟩ := actual_high_band_curl_dual hε hε₁ hb hM
  refine ⟨K₀,hK₀,?_⟩
  intro n hn hn₂ ρ A p h s hs u q y hq hXq hq₀ hu hEq T hT hT₁ hTU hTime hsmall hshort
  dsimp only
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
  let K := K₀*Real.sqrt (E₀+s*(∫ x,W x ∂weighted ρ))*Real.sqrt (E₀+s*∫ r,I r ∂ν)
  have hSmall₀ : (768*C)*(2^52:ℝ)*T^48 ≤ 1 := by
    have hC := hc.trans_le hcC
    calc
      _ ≤ ((768*C)*(2^52:ℝ)*T^48)*Real.exp 1920000 :=
        le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by norm_num))
      _ ≤ (1536*C)*Real.exp 1920000*(2^52:ℝ)*T^48 := by
        have h := mul_le_mul_of_nonneg_right (show (768*C) ≤ 1536*C by linarith)
          (show 0 ≤ Real.exp 1920000*(2^52:ℝ)*T^48 by positivity)
        exact le_of_eq_of_le (by ring) (h.trans_eq (by ring))
      _ ≤ 1 := hsmall
  have hIi : Integrable I ν :=
    (actual_W16_profile_energy_integrable hn p h hs hε hb.le hM u q hq hq₀ hu hT hTU hc hcC hSmall₀).1
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨Z₃,Z₁,Y₃,Y₁,hZ₃B,hZ₁B,hY₃B,hY₁B,hZ₁W,hY₁W,hZ₃P,hZ₁P,hY₃P,hY₁P,hOut,hBs⟩ :=
    hFinite hn hn₂ p h hs u q y hq hXq hq₀ hu hEq hT hT₁ hTU hTime hsmall hIi
  have hFull (r : ℝ) (hr : r ∈ O) := by
    have ht := Real.exp_pos r
    have hrt : Real.exp r ≤ T := hr
    have hTr : 2*Real.exp r ≤ ε^2/32 := by linarith only [hrt,hTU]
    have hShr := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hrt 30)
      (show 0 ≤ (2^57:ℝ)*Real.exp 1920000 by positivity)).trans hshort
    exact actual_high_sources_unpartition hn p h hs hε hb.le hM u q hq hq₀ hu ht hTr hShr
      (fun j ↦ Y₃ j r) (fun j ↦ Y₁ j r)
      (fun j hj ↦ hY₁W j r ⟨hr,hj⟩)
      (fun j hj ↦ hY₃P j r ⟨hr,hj⟩)
      (fun j hj ↦ hY₁P j r ⟨hr,hj⟩)
      (fun j hj ↦ hOut j r (fun h ↦ hj h.2))
  have hSupp (r : ℝ) : ∃ B : Finset ℤ, ∀ j ∉ B, Y₃ j r = 0 ∧ Y₁ j r = 0 := by
    by_cases hr : r ∈ O
    · obtain ⟨B,hB,_,_,_⟩ := hFull r hr
      exact ⟨B,hB⟩
    · exact ⟨∅,fun j _ ↦ hOut j r (fun h ↦ hr h.1)⟩
  let F₃ z r := ⟪∑' j,Y₃ j r,rankThreeDistributionPrimitive hn (Real.exp_pos r) (singleMellinCap_nonneg r z) (Z₃ r)⟫_ℝ
  let F₁ z r := ⟪∑' j,Y₁ j r,rankThreeDistributionPrimitive hn (Real.exp_pos r) (singleMellinCap_nonneg r z) (Z₁ r)⟫_ℝ
  have hL : Measurable (fun z : ℝ × ℝ ↦ singleMellinCap z.2 z.1) := singleMellinCap_measurable.comp measurable_swap
  have hF (Y : ℤ → (r : ℝ) → rankThreeSobolevSpace n (Real.exp r)) (Z : (r : ℝ) → rankThreeSobolevSpace n (Real.exp r))
      (hY : ∀ j F, Measurable (fun r ↦ ⟪Y j r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ))
      (hZ : ∀ F, Measurable (fun r ↦ ⟪Z r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ))
      (hSupp : ∀ r, ∃ B : Finset ℤ, ∀ j ∉ B, Y j r = 0) :
      Measurable (fun z : ℝ × ℝ ↦ ⟪∑' j,Y j z.2,rankThreeDistributionPrimitive hn (Real.exp_pos z.2)
        (singleMellinCap_nonneg z.2 z.1) (Z z.2)⟫_ℝ) :=
    rankThreePrimitive_pair_borel hn hL (fun z ↦ singleMellinCap_nonneg z.2 z.1) (fun z ↦ Real.exp_pos z.2)
      (fun z ↦ ∑' j,Y j z.2) (fun z ↦ Z z.2)
      (fun F ↦ (rankThreeTrajectory_tsum_borel Y hY hSupp F).comp measurable_snd) (fun F ↦ (hZ F).comp measurable_snd)
  refine ⟨F₃,F₁,hF Y₃ Z₃ hY₃B hZ₃B (fun r ↦ (hSupp r).imp (fun _ h j hj ↦ (h j hj).1)),
    hF Y₁ Z₁ hY₁B hZ₁B (fun r ↦ (hSupp r).imp (fun _ h j hj ↦ (h j hj).2)),?_,?_⟩
  · intro r hr
    have ht := Real.exp_pos r
    have hrt : Real.exp r ≤ T := hr
    have hTr : 2*Real.exp r ≤ ε^2/32 := by linarith only [hrt,hTU]
    have hsm : (1536*C)*Real.exp 1920000*(2^52:ℝ)*(Real.exp r)^48 ≤ 1 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hrt 48) (by have hC := hc.trans_le hcC; positivity)).trans hsmall
    have hss : (2:ℝ)^((0:ℤ)+3)*Real.exp 1920000*(2^52:ℝ)*(Real.exp r)^48 ≤ 1 := by
      have hh := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hrt 30)
        (show 0 ≤ (2^57:ℝ)*Real.exp 1920000 by positivity)).trans hshort
      have hPow := pow_le_pow_of_le_one ht.le (hrt.trans hT₁) (show 30 ≤ (48:ℕ) by norm_num)
      norm_num
      linarith [mul_le_mul_of_nonneg_right hPow (show 0 ≤ (2^57:ℝ)*Real.exp 1920000 by positivity),
        mul_nonneg (Real.exp_nonneg 1920000) (pow_nonneg ht.le 48)]
    have hGc := (hCentral hn hn₂ p h hs u q y hq hXq hq₀ hu ht (hrt.trans hT₁) hTr hsm).choose
    have hVc := (hHigh hn hn₂ p h hs u q y hq hXq hq₀ hu ht (hrt.trans hT₁) hTr 0 hss).1
    refine ⟨hGc,hVc,?_⟩
    intro z
    obtain ⟨B,hB,hP₃,hP₁,hW₁⟩ := hFull r hr
    have hS₃ : (∑' j,Y₃ j r) = ∑ j ∈ B,Y₃ j r := tsum_eq_sum (fun j hj ↦ (hB j hj).1)
    have hS₁ : (∑' j,Y₁ j r) = ∑ j ∈ B,Y₁ j r := tsum_eq_sum (fun j hj ↦ (hB j hj).2)
    have hp := weak_angular_W16_pair hn h hGc hVc ht (singleMellinCap_nonneg r z)
      (Z₃ r) (Z₁ r) (∑ j ∈ B,Y₃ j r) (∑ j ∈ B,Y₁ j r) (hZ₁W r hr) hW₁
      (hZ₃P r hr) (fun F ↦ (real_inner_comm _ _).trans (hP₃ F)) (hZ₁P r hr) hP₁
    exact ⟨by unfold F₃; rw [hS₃]; exact hp.1.symm,by unfold F₁; rw [hS₁]; exact hp.2.symm⟩
  · obtain ⟨hJoint,hInt,hBound⟩ := weak_rankThree_full_mellin_bound hn ν (L := fun z r ↦ singleMellinCap r z) hL (fun z r ↦ singleMellinCap_nonneg r z)
      Y₃ Y₁ Z₃ Z₁ hY₃B hY₁B hZ₃B hZ₁B hSupp hK hBs
    have hF₃ := hF Y₃ Z₃ hY₃B hZ₃B (fun r ↦ (hSupp r).imp (fun _ h j hj ↦ (h j hj).1))
    have hF₁ := hF Y₁ Z₁ hY₁B hZ₁B (fun r ↦ (hSupp r).imp (fun _ h j hj ↦ (h j hj).2))
    obtain ⟨hI,hJ⟩ := w16_mellin_jensen ν (f₃ := F₃) (f₁ := F₁) hF₃ hF₁ hJoint
    exact ⟨hInt,hBound,hI,hJ.trans hBound⟩

end YauGap.Geometry
