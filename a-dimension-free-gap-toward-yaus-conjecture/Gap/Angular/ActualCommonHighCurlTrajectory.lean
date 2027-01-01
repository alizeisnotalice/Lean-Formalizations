module

public import Gap.Angular.CommonHighBandBorel

public import Gap.Angular.ActualSingleCurlTrajectory
public import Gap.Angular.BorelVariableCurl
public import Gap.Angular.ActualCommonHighCutoffBorel
public import Gap.Angular.ActualCommonHighBandCurl

open MeasureTheory Filter Set InnerProductSpace Metric
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

set_option maxHeartbeats 1100000 in
/-- Jointly measurable dyadic negative curl trajectories for the actual
common high cutoff and each individual component. -/
theorem actual_common_high_band_curl_trajectory {ε b M : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb : 0 < b) (hM : 0 ≤ M) :
    ∃ D ≥ 0, ∀ {n : ℕ} (hn : 0 < n) (hn₂ : 2 ≤ n)
      {ρ : Amb n → ℝ} {A : Amb n → End n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A}
      {s : ℝ} {ι : Type*} (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
      {i : ι} (hi : i ∈ Q.indices), Q.c i ≤ 1 →
      let O := Q.component i
      O.ε = ε → O.b = b → O.M = M →
      weightedH2Value p O.q ≠ 0 →
      (∀ᵐ x ∂weighted ρ, |weightedH2X p h.1.continuous s O.q x| ≤ O.M) →
      ∀ y : RoundDomain n,
      let W := O.weight
      let dW := obstacleWeightedGrad O.b p O.u
      let Z := componentCorrected O y
      let E := componentCurlEnergy O
      let v := Q.scale
      ∀ {T : ℝ}, 0 < T → T ≤ 1 → 2*T ≤ Q.U →
      ∀ j : ℤ, let U := {r : ℝ | Real.exp r ≤ T ∧
        (2:ℝ)^(j+3)*Real.exp 1920000*(2^52:ℝ)*(Real.exp r)^48 ≤ 1}
      let S r := centralBand ((2:ℝ)^(j-3)) ((2:ℝ)^(j+3)) s v (Real.exp r)
      let J r := (∫ x in S r,hsSq (Z x) ∂round n)+
        s^2*Real.exp r*(∫ x in S r,‖roundH2Gradient y x‖^2 ∂round n)+s*(∫ x in S r,E x ∂weighted ρ)
      let P r := v (Real.exp r) ⁻¹' Icc (s/(Real.exp r)^18) (2*(s/(Real.exp r)^18))
      let I r := (2:ℝ)^j*s/Real.exp r*(∫ x in S r∩P r,W x ∂weighted ρ)
      let H r x := 1-sharpHighMovingCutoff s (Real.exp r) (v (Real.exp r)) x
      let dH r x := -gradS (sharpHighMovingCutoff s (Real.exp r) (v (Real.exp r))) x
      let B r := {x | ‖x‖ = Real.sqrt n ∧
        |Real.log (v (Real.exp r) x)-Real.log s-(j:ℝ)*Real.log 2| ≤ Real.log 2}
      ∃ Y : (r : ℝ) → rankThreeSobolevSpace n (Real.exp r), Measurable (fun r ↦ ‖Y r‖^2) ∧
        (∀ F : SmoothRankThreeFields n, Measurable (fun r ↦ ⟪Y r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ)) ∧
        (∀ r ∈ U, ‖Y r‖^2 ≤ D*((1+(2:ℝ)^j)*J r+I r)/Q.c i ∧ RankThreeDistributionSupported (Y r) (B r)) ∧
        (∀ r ∈ U, ∀ F : SmoothRankThreeFields n, ⟪rankThreeSobolevJet n (Real.exp r) F,Y r⟫_ℝ =
          ∫ x,movingDualBandCutoff s (v (Real.exp r)) j x*normalTensorSobolevPair ρ (W*H r) A
              (fun z ↦ H r z • dW z+W z • dH r z) F.val x ∂round n) ∧
        ∀ r ∉ U, Y r = 0 := by
  obtain ⟨D,hD,hData⟩ := actual_common_high_band_component_curl_dual hε hε₁ hb hM
  refine ⟨D,hD,?_⟩
  intro n hn hn₂ ρ A p h s ι Q hs i hi hc₁
  let O := Q.component i
  change O.ε = ε → O.b = b → O.M = M → weightedH2Value p O.q ≠ 0 →
    (∀ᵐ x ∂weighted ρ, |weightedH2X p h.1.continuous s O.q x| ≤ O.M) → _
  intro hOε hOb hOM hq₀ hXq y
  intro W dW Z E v T hT hT₁ hTU j U S J P I H dH B
  have hCoef := Q.positive i hi
  let χ r x := movingDualBandCutoff s (v (Real.exp r)) j x
  let N r := Real.sqrt (D*((1+(2:ℝ)^j)*J r+I r)/Q.c i)
  have hW : VolumeHOne W dW := common_component_HOne O hs
  obtain ⟨H₀,dH₀,hH₀,hdH₀,hHd⟩ := actual_common_high_cutoff_borel Q hs
  let W₀ := hW.1.aestronglyMeasurable.mk W
  let dW₀ := hW.2.1.aestronglyMeasurable.mk dW
  let G r x := W₀ x*H₀ (Real.exp r) x
  let dG r x := H₀ (Real.exp r) x • dW₀ x+W₀ x • dH₀ (Real.exp r) x
  have hGm : Measurable (Function.uncurry G) :=
    (hW.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_snd).mul
      (hH₀.comp ((Real.measurable_exp.comp measurable_fst).prodMk measurable_snd))
  have hdGm : Measurable (Function.uncurry dG) :=
    ((hH₀.comp ((Real.measurable_exp.comp measurable_fst).prodMk measurable_snd)).smul
      (hW.2.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_snd)).add
    ((hW.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_snd).smul
      (hdH₀.comp ((Real.measurable_exp.comp measurable_fst).prodMk measurable_snd)))
  have hGid (r : ℝ) (hr : r ∈ U) :
      ∀ᵐ x ∂round n, (W*H r) x = G r x ∧ H r x • dW x+W x • dH r x = dG r x := by
    have ht := Real.exp_pos r
    have hrt : Real.exp r ≤ T := hr.1
    have hI : Real.exp r ∈ Ioo 0 Q.U := ⟨ht,by linarith only [ht,hrt,hTU]⟩
    filter_upwards [round_support n,hW.1.aestronglyMeasurable.ae_eq_mk,hW.2.1.aestronglyMeasurable.ae_eq_mk] with x hx hxW hxd
    obtain ⟨ha,hb⟩ := hHd _ hI x hx
    change W x*H r x = W₀ x*H₀ (Real.exp r) x ∧
      H r x • dW x+W x • dH r x = H₀ (Real.exp r) x • dW₀ x+W₀ x • dH₀ (Real.exp r) x
    change H₀ (Real.exp r) x = H r x at ha
    change dH₀ (Real.exp r) x = dH r x at hb
    change W x = W₀ x at hxW
    change dW x = dW₀ x at hxd
    rw [ha,hb,hxW,hxd]
    exact ⟨rfl,rfl⟩

  have hχB (r : ℝ) (x : Amb n) : ‖χ r x‖ ≤ 1 := movingDualBandCutoff_norm_le s (v (Real.exp r)) j x
  have hχm : Measurable (Function.uncurry χ) := commonHighBandCutoff_borel Q hs j
  have hU : MeasurableSet U := commonHighBandTime_measurable T j
  have hSupport (r : ℝ) (hr : r ∈ U) :
      ∀ᵐ x ∂round n, x ∉ B r → χ r x = 0 ∨ (G r x = 0 ∧ dG r x = 0) := by
    filter_upwards [round_support n] with x hx hxB
    apply Or.inl
    apply movingDualBandBump_zero
    intro hx'
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hEq : |Real.log (v (Real.exp r) x)-Real.log s-(j:ℝ)*Real.log 2| ≤ Real.log 2 := by
      rw [abs_le]
      have h₁ := (lt_div_iff₀ hlog).mp hx'.1
      have h₂ := (div_lt_iff₀ hlog).mp hx'.2
      constructor <;> nlinarith only [h₁,h₂]
    exact hxB ⟨hx,hEq⟩
  have hLocal (r : ℝ) (hr : r ∈ U) :=
    hData hn hn₂ Q hs hi hc₁ hOε hOb hOM hq₀ hXq y (Real.exp_pos r) (hr.1.trans hT₁)
      (by linarith only [hr.1,hTU]) j hr.2
  have hGG (r : ℝ) (hr : r ∈ U) : VolumeHOne (G r) (dG r) :=
    volumeHOne_congr_ae (hLocal r hr).1 ((hGid r hr).mono fun _ h ↦ h.1) ((hGid r hr).mono fun _ h ↦ h.2)
  have hPair (r : ℝ) (hr : r ∈ U) (F : SmoothRankThreeFields n) :
      (∫ x,χ r x*normalTensorSobolevPair ρ (G r) A (dG r) F.val x ∂round n) =
        ∫ x,movingDualBandCutoff s (v (Real.exp r)) j x*normalTensorSobolevPair ρ (W*H r) A
          (fun z ↦ H r z • dW z+W z • dH r z) F.val x ∂round n := by
    apply integral_congr_ae
    filter_upwards [hGid r hr] with x hx
    rw [normalTensorSobolevPair_coeffs,normalTensorSobolevPair_coeffs,← hx.1,← hx.2]
  have hJ (r : ℝ) : 0 ≤ J r := by
    have hE : 0 ≤ ∫ x in S r,E x ∂weighted ρ := by
      apply integral_nonneg_of_ae
      refine ae_restrict_of_ae ?_
      filter_upwards [obstacleRelativeEnergy_nonneg p h O.u O.b,h.2.2.1.2.1] with x hx hxR
      exact add_nonneg hx (mul_nonneg (by positivity) ((h.2.2.2 x hxR).2.1.2.2.1 _))
    exact add_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) (integral_nonneg fun _ ↦ sq_nonneg _)))
        (mul_nonneg hs.le hE)
  have hI (r : ℝ) : 0 ≤ I r := by
    have hW₀ : 0 ≤ ∫ x in S r∩P r,W x ∂weighted ρ := integral_nonneg fun _ ↦ obstacleWeight_nonneg _ _ _
    unfold I
    positivity
  have hBound (r : ℝ) (hr : r ∈ U) (F : SmoothRankThreeFields n) :
      |∫ x,χ r x*normalTensorSobolevPair ρ (G r) A (dG r) F.val x ∂round n| ≤
        N r*‖rankThreeSobolevJet n (Real.exp r) F‖ := by
    rw [hPair r hr F]
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,sq_abs,show (N r)^2 = D*((1+(2:ℝ)^j)*J r+I r)/Q.c i by
      unfold N; exact Real.sq_sqrt (by positivity [hJ r,hI r])]
    rw [← sq_abs]
    exact (hLocal r hr).2 F
  obtain ⟨Y,hYm,hWeak,hYN,hYPair,hOutside⟩ := variable_weighted_normalCurl_trajectory hn h hGm hdGm hχm hχB
    Real.measurable_exp Real.exp_pos hU hGG hSupport N (fun _ _ ↦ Real.sqrt_nonneg _) hBound
  refine ⟨Y,hYm,hWeak,(fun r hr ↦ ⟨?_,(hYN r hr).2⟩),?_,hOutside⟩
  · have hsq := pow_le_pow_left₀ (norm_nonneg _) (hYN r hr).1 2
    dsimp only [N] at hsq
    have hK : 0 ≤ D*((1+(2:ℝ)^j)*J r+I r)/Q.c i := by positivity [hJ r,hI r]
    rwa [Real.sq_sqrt hK] at hsq
  · intro r hr F
    exact (hYPair r hr F).trans (hPair r hr F)

end YauGap.Geometry
