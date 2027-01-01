module

public import Gap.Angular.ActualSingleCurlTrajectory
public import Gap.Angular.RoundCurrentJet
public import Gap.Angular.ActualHighBandVector
public import Gap.Angular.ActualHighCutoffBorel
public import Gap.Angular.ActualHighBandCurl

open MeasureTheory Filter Set InnerProductSpace Metric
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

/-- The actual high-cutoff dyadic current on log time has measurable fixed-test
pairings and its physical support, with the exact transition mass. -/
theorem actual_high_band_vector_trajectory {ε b M : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb : 0 < b) (hM : 0 ≤ M) :
    ∃ D ≥ 0, ∀ {n : ℕ} (hn : 0 < n) (hn₂ : 2 ≤ n)
      {ρ : Amb n → ℝ} {A : Amb n → End n} (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
      {s : ℝ} (hs : 0 < s) (u q y : RoundDomain n)
      (hq : ∀ᵐ z ∂weighted ρ, |weightedH2Value p q z| ≤ M)
      (hXq : ∀ᵐ z ∂weighted ρ, |weightedH2X p h.1.continuous s q z| ≤ M)
      (hq₀ : weightedH2Value p q ≠ 0)
      (hu : ∀ᵐ z ∂weighted ρ, max
        (obstacleY p h ε u z - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) z)
        (obstacleZ p h s ε u z - obstacleZ p h s ε q z) = 0),
      let W := obstacleWeight b (weightedH2Value p u)
      let dW := obstacleWeightedGrad b p u
      let Z x := s • roundH2Hess y x+weightedH2Value p q x • (ρ x • complement A x)
      let E x := obstacleRelativeEnergy b p A u x+b⁻¹^2*M^4*⟪A x (roundH2Gradient q x),roundH2Gradient q x⟫_ℝ
      let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
      ∀ {T : ℝ}, 0 < T → T ≤ 1 → 2*T ≤ ε^2/32 →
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
        (∀ r ∈ U, ‖Y r‖^2 ≤ D*((1+(2:ℝ)^j)*J r+I r) ∧ RankOne.IsWeakVector hn (Y r) ∧ RankThreeDistributionSupported (Y r) (B r)) ∧
        (∀ r ∈ U, ∀ F : RankOne.SmoothTangent n, ⟪Y r,rankThreeSobolevJet n (Real.exp r) (RankOne.smoothEmbed n F)⟫_ℝ =
          ∫ x,⟪(movingDualBandCutoff s (v (Real.exp r)) j x*ρ x) • A x
              (H r x • dW x+W x • dH r x),F.val x⟫_ℝ ∂round n) ∧
        ∀ r ∉ U, Y r = 0 := by
  obtain ⟨D,hD,hVec⟩ := actual_high_band_vector_dual
  obtain ⟨_,_,hData⟩ := actual_high_band_curl_dual hε hε₁ hb hM
  refine ⟨2*D,by positivity,?_⟩
  intro n hn hn₂ ρ A p h s hs u q y hq hXq hq₀ hu
  dsimp only
  intro T hT hT₁ hTU j
  let W := obstacleWeight b (weightedH2Value p u)
  let dW := obstacleWeightedGrad b p u
  let Z x := s • roundH2Hess y x+weightedH2Value p q x • (ρ x • complement A x)
  let E x := obstacleRelativeEnergy b p A u x+b⁻¹^2*M^4*⟪A x (roundH2Gradient q x),roundH2Gradient q x⟫_ℝ
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let U := {r : ℝ | Real.exp r ≤ T ∧
    (2:ℝ)^(j+3)*Real.exp 1920000*(2^52:ℝ)*(Real.exp r)^48 ≤ 1}
  let S r := centralBand ((2:ℝ)^(j-3)) ((2:ℝ)^(j+3)) s v (Real.exp r)
  let J r := (∫ x in S r,hsSq (Z x) ∂round n)+
    s^2*Real.exp r*(∫ x in S r,‖roundH2Gradient y x‖^2 ∂round n)+s*(∫ x in S r,E x ∂weighted ρ)
  let P r := v (Real.exp r) ⁻¹' Icc (s/(Real.exp r)^18) (2*(s/(Real.exp r)^18))
  let I r := (2:ℝ)^j*s/Real.exp r*(∫ x in S r∩P r,W x ∂weighted ρ)
  let H r x := 1-sharpHighMovingCutoff s (Real.exp r) (v (Real.exp r)) x
  let dH r x := -gradS (sharpHighMovingCutoff s (Real.exp r) (v (Real.exp r))) x
  let B r := {x | ‖x‖ = Real.sqrt n ∧ |Real.log (v (Real.exp r) x)-Real.log s-(j:ℝ)*Real.log 2| ≤ Real.log 2}
  let v₀ (r : ℝ) (x : Amb n) := if Real.exp r ∈ Ioo 0 (ε^2/32) then v (Real.exp r) x else 0
  let χ r x := movingDualBandCutoff s (v₀ r) j x
  let N r := Real.sqrt (D*((1+(2:ℝ)^j)*J r+I r))
  have huB : ∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ M := by
    filter_upwards [obstacle_solution_below hn p h hs.le hε.le hu,hq] with x hx hy
    exact hx.trans ((le_abs_self _).trans hy)
  have hW : VolumeHOne W dW := obstacle_volumeHOne_actual p u b M huB
  obtain ⟨H₀,dH₀,hH₀,hdH₀,hHd⟩ := actual_high_cutoff_borel hn p h hs hε hb.le hM u q hq hq₀ hu
  let W₀ := hW.1.aestronglyMeasurable.mk W
  let dW₀ := hW.2.1.aestronglyMeasurable.mk dW
  let dG r x := H₀ (Real.exp r) x • dW₀ x+W₀ x • dH₀ (Real.exp r) x
  have hdGm : Measurable (Function.uncurry dG) :=
    ((hH₀.comp ((Real.measurable_exp.comp measurable_fst).prodMk measurable_snd)).smul
      (hW.2.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_snd)).add
    ((hW.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_snd).smul
      (hdH₀.comp ((Real.measurable_exp.comp measurable_fst).prodMk measurable_snd)))
  have hGid (r : ℝ) (hr : r ∈ U) :
      ∀ᵐ x ∂round n, H r x • dW x+W x • dH r x = dG r x := by
    have ht := Real.exp_pos r
    have hrt : Real.exp r ≤ T := hr.1
    have hI : Real.exp r ∈ Ioo 0 (ε^2/32) := ⟨ht,by linarith only [ht,hrt,hTU]⟩
    filter_upwards [round_support n,hW.1.aestronglyMeasurable.ae_eq_mk,hW.2.1.aestronglyMeasurable.ae_eq_mk] with x hx hxW hxd
    obtain ⟨ha,hb⟩ := hHd _ hI x hx
    change H r x • dW x+W x • dH r x = H₀ (Real.exp r) x • dW₀ x+W₀ x • dH₀ (Real.exp r) x
    change H₀ (Real.exp r) x = H r x at ha
    change dH₀ (Real.exp r) x = dH r x at hb
    change W x = W₀ x at hxW
    change dW x = dW₀ x at hxd
    rw [ha,hb,hxW,hxd]

  have hχB (r : ℝ) (x : Amb n) : ‖χ r x‖ ≤ 1 := by
    change ‖movingDualBandBump j _‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (movingDualBandBump_bounds j _).1]
    exact (movingDualBandBump_bounds j _).2
  have hv₀ : Measurable (Function.uncurry v₀) :=
    (actual_single_scale_strip_borel hn p h (b := b) hs hε hM u q hq hu).comp
      ((Real.measurable_exp.comp measurable_fst).prodMk measurable_snd)
  have hχm : Measurable (Function.uncurry χ) := (movingDualBandBump_smooth j).continuous.measurable.comp
    (((Real.measurable_log.comp hv₀).sub_const _).div_const _)
  have hU : MeasurableSet U := (measurableSet_le Real.measurable_exp measurable_const).inter
    (measurableSet_le ((Real.measurable_exp.pow_const (48:ℕ)).const_mul _) measurable_const)
  have hχE (r : ℝ) (hr : r ∈ U) (x : Amb n) : χ r x = movingDualBandCutoff s (v (Real.exp r)) j x := by
    have ht := Real.exp_pos r
    have hrt : Real.exp r ≤ T := hr.1
    have hcond : Real.exp r ∈ Ioo 0 (ε^2/32) := ⟨ht,by linarith only [ht,hrt,hTU]⟩
    have he : v₀ r = v (Real.exp r) := funext fun _ ↦ if_pos hcond
    change movingDualBandCutoff s (v₀ r) j x = _
    rw [he]
  have hSupport (r : ℝ) (hr : r ∈ U) :
      ∀ᵐ x ∂round n, x ∉ B r → χ r x = 0 ∨ (H r x • dW x+W x • dH r x) = 0 := by
    filter_upwards [round_support n] with x hx hxB
    apply Or.inl
    rw [hχE r hr]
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
    hData hn hn₂ p h hs u q y hq hXq hq₀ hu (Real.exp_pos r) (hr.1.trans hT₁)
      (by linarith only [hr.1,hTU]) j hr.2
  have hd' (r : ℝ) (hr : r ∈ U) : MemLp (fun x ↦ H r x • dW x+W x • dH r x) 2 (round n) :=
    (hLocal r hr).1.2.1
  have hJ (r : ℝ) : 0 ≤ J r := by
    have hE : 0 ≤ ∫ x in S r,E x ∂weighted ρ := by
      apply integral_nonneg_of_ae
      refine ae_restrict_of_ae ?_
      filter_upwards [obstacleRelativeEnergy_nonneg p h u b,h.2.2.1.2.1] with x hx hxR
      exact add_nonneg hx (mul_nonneg (by positivity) ((h.2.2.2 x hxR).2.1.2.2.1 _))
    exact add_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) (integral_nonneg fun _ ↦ sq_nonneg _)))
        (mul_nonneg hs.le hE)
  have hI (r : ℝ) : 0 ≤ I r := by
    have hW₀ : 0 ≤ ∫ x in S r∩P r,W x ∂weighted ρ := integral_nonneg fun _ ↦ obstacleWeight_nonneg _ _ _
    unfold I
    positivity
  have hM₀ (r : ℝ) : 0 ≤ (1+(2:ℝ)^j)*J r+I r := by positivity [hJ r,hI r]
  have hBound (r : ℝ) (hr : r ∈ U) :
      RankOne.DualBound (Real.exp r) (fun x ↦ (χ r x*ρ x) • A x (H r x • dW x+W x • dH r x)) (N r) := by
    have ht := Real.exp_pos r
    have hrt : Real.exp r ≤ T := hr.1
    have hSrc := hVec hn p h hs hε hb.le hM u q hq hq₀ hu ht (by linarith only [hrt,hTU]) j hr.2
    have hJv : 0 ≤ ∫ x in S r,obstacleRelativeEnergy b p A u x ∂weighted ρ := integral_nonneg_of_ae
      (ae_restrict_of_ae (obstacleRelativeEnergy_nonneg p h u b))
    have hVE : (∫ x in S r,obstacleRelativeEnergy b p A u x ∂weighted ρ) ≤ ∫ x in S r,E x ∂weighted ρ := by
      have huM := huB
      let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
      have hWₑ := (obstacleRelativeEnergy_integrable p h u b M huM).restrict (s := S r)
      have hQₑ := ((roundGraph_stressEnergy_integrable p h q).const_mul (b⁻¹^2*M^4)).restrict (s := S r)
      refine integral_mono_ae hWₑ (hWₑ.add hQₑ) ?_
      filter_upwards [ae_restrict_of_ae (s := S r) h.2.2.1.2.1] with x hx
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) ((h.2.2.2 x hx).2.1.2.2.1 _))
    have hJv' : s*(∫ x in S r,obstacleRelativeEnergy b p A u x ∂weighted ρ) ≤ J r := by
      exact (mul_le_mul_of_nonneg_left hVE hs.le).trans (le_add_of_nonneg_left (add_nonneg
        (integral_nonneg fun _ ↦ sq_nonneg _) (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))))
    have hB : (2:ℝ)^j*s*(∫ x in S r,obstacleRelativeEnergy b p A u x ∂weighted ρ) ≤ (1+(2:ℝ)^j)*J r := by
      have h := mul_le_mul_of_nonneg_left hJv' (show 0 ≤ (2:ℝ)^j by positivity)
      nlinarith only [h,hJ r]
    intro F hF hFT
    have hAt := hSrc F hF hFT
    change |roundVectorPair n (fun x ↦ (movingDualBandCutoff s (v (Real.exp r)) j x*ρ x) •
      A x (H r x • dW x+W x • dH r x)) F| ≤ _ at hAt
    change |roundVectorPair n (fun x ↦ (χ r x*ρ x) • A x (H r x • dW x+W x • dH r x)) F| ≤ _
    simp_rw [hχE r hr]
    exact hAt.trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add_left hB (I r)) hD)) (by exact Real.sqrt_nonneg _))
  obtain ⟨Y,hYm,hWeak,hYN,hYPair,hOutside⟩ := current_trajectory_of_gradient hn h hdGm hχm hχB
    Real.measurable_exp Real.exp_pos hU hGid hd' hSupport N (fun _ _ ↦ Real.sqrt_nonneg _) hBound
  refine ⟨Y,hYm,hWeak,(fun r hr ↦ ⟨?_,(hYN r hr).2⟩),?_,hOutside⟩
  · have hsq := pow_le_pow_left₀ (norm_nonneg _) (hYN r hr).1 2
    dsimp only [N] at hsq
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hD (hM₀ r)),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hsq
    exact hsq.trans_eq (by ring)
  · intro r hr F
    simpa only [hχE r hr] using hYPair r hr F

end YauGap.Geometry
