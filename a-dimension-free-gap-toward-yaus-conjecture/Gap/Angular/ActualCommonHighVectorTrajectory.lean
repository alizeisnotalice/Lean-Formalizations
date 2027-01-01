module

public import Gap.Angular.CommonHighBandBorel

public import Gap.Angular.ActualSingleCurlTrajectory
public import Gap.Angular.RoundCurrentJet
public import Gap.Angular.ActualCommonHighBandVector
public import Gap.Angular.ActualCommonHighCutoffBorel
public import Gap.Angular.ActualCommonWeightHOne

open MeasureTheory Filter Set InnerProductSpace Metric
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

set_option maxHeartbeats 3500000 in
/-- The actual common high-cutoff rank-one endpoint as measurable
localized trajectories on the physical time interval. -/
theorem actual_common_high_band_vector_trajectory :
    ∃ D ≥ 0, ∀ {n : ℕ} (hn : 0 < n)
      {ρ : Amb n → ℝ} {A : Amb n → End n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A}
      {s : ℝ} {ι : Type*} (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
      {T : ℝ}, 0 < T → 2*T ≤ Q.U →
      let W := Q.weight
      let dW := Transport.commonGradient Q
      let v := Q.scale
      ∀ j : ℤ, let U := {r : ℝ | Real.exp r ≤ T ∧
        (2:ℝ)^(j+3)*Real.exp 1920000*(2^52:ℝ)*(Real.exp r)^48 ≤ 1}
      let S r := centralBand ((2:ℝ)^(j-3)) ((2:ℝ)^(j+3)) s v (Real.exp r)
      let J r := s*(∫ x in S r,commonFisherBase Q x ∂weighted ρ)
      let P r := v (Real.exp r) ⁻¹' Icc (s/(Real.exp r)^18) (2*(s/(Real.exp r)^18))
      let I r := s/Real.exp r*(∫ x in S r∩P r,W x ∂weighted ρ)
      let H r x := 1-sharpHighMovingCutoff s (Real.exp r) (v (Real.exp r)) x
      let dH r x := -gradS (sharpHighMovingCutoff s (Real.exp r) (v (Real.exp r))) x
      let B r := {x | ‖x‖ = Real.sqrt n ∧
        |Real.log (v (Real.exp r) x)-Real.log s-(j:ℝ)*Real.log 2| ≤ Real.log 2}
      ∃ Y : (r : ℝ) → rankThreeSobolevSpace n (Real.exp r), Measurable (fun r ↦ ‖Y r‖^2) ∧
        (∀ F : SmoothRankThreeFields n, Measurable (fun r ↦ ⟪Y r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ)) ∧
        (∀ r ∈ U, ‖Y r‖^2 ≤ D*(2:ℝ)^j*(J r+I r) ∧ RankOne.IsWeakVector hn (Y r) ∧ RankThreeDistributionSupported (Y r) (B r)) ∧
        (∀ r ∈ U, ∀ F : RankOne.SmoothTangent n, ⟪Y r,rankThreeSobolevJet n (Real.exp r) (RankOne.smoothEmbed n F)⟫_ℝ =
          ∫ x,⟪(movingDualBandCutoff s (v (Real.exp r)) j x*ρ x) • A x
              (H r x • dW x+W x • dH r x),F.val x⟫_ℝ ∂round n) ∧
        ∀ r ∉ U, Y r = 0 := by
  obtain ⟨D,hD,hVec⟩ := actual_common_high_band_vector_dual
  obtain ⟨L,hL⟩ := smoothTransition_lipschitz
  refine ⟨2*D,by positivity,?_⟩
  intro n hn ρ A p h s ι Q hs T hT hTU
  intro W dW v j U S J P I H dH B
  let χ r x := movingDualBandCutoff s (v (Real.exp r)) j x
  let N r := Real.sqrt (D*(2:ℝ)^j*(J r+I r))
  have hW : VolumeHOne W dW := actual_common_weight_HOne Q hs.le
  obtain ⟨H₀,dH₀,hH₀,hdH₀,hHd⟩ := actual_common_high_cutoff_borel Q hs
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
    have hI : Real.exp r ∈ Ioo 0 Q.U := ⟨ht,by linarith only [ht,hrt,hTU]⟩
    filter_upwards [round_support n,hW.1.aestronglyMeasurable.ae_eq_mk,hW.2.1.aestronglyMeasurable.ae_eq_mk] with x hx hxW hxd
    obtain ⟨ha,hb⟩ := hHd _ hI x hx
    change H r x • dW x+W x • dH r x = H₀ (Real.exp r) x • dW₀ x+W₀ x • dH₀ (Real.exp r) x
    change H₀ (Real.exp r) x = H r x at ha
    change dH₀ (Real.exp r) x = dH r x at hb
    change W x = W₀ x at hxW
    change dW x = dW₀ x at hxd
    rw [ha,hb,hxW,hxd]

  have hχB (r : ℝ) (x : Amb n) : ‖χ r x‖ ≤ 1 := movingDualBandCutoff_norm_le s (v (Real.exp r)) j x
  have hχm : Measurable (Function.uncurry χ) := commonHighBandCutoff_borel Q hs j
  have hU : MeasurableSet U := commonHighBandTime_measurable T j
  have hSupport (r : ℝ) (hr : r ∈ U) :
      ∀ᵐ x ∂round n, x ∉ B r → χ r x = 0 ∨ (H r x • dW x+W x • dH r x) = 0 := by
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
  have hW₀ := (Q.weight_bounded hs.le).1
  have hJ (r : ℝ) : 0 ≤ J r := by
    unfold J
    apply mul_nonneg hs.le
    exact integral_nonneg_of_ae (ae_restrict_of_ae
      (h.2.2.1.2.1.mono fun x hx ↦ add_nonneg (hW₀ x)
        (div_nonneg ((h.2.2.2 x hx).2.1.2.2.1 _) (hW₀ x))))
  have hI (r : ℝ) : 0 ≤ I r := by unfold I; exact mul_nonneg (div_nonneg hs.le (Real.exp_nonneg _)) (integral_nonneg hW₀)
  have hd' (r : ℝ) (hr : r ∈ U) : MemLp (fun x ↦ H r x • dW x+W x • dH r x) 2 (round n) := by
    have hrt : Real.exp r ≤ T := hr.1
    have hH := (actual_common_high_cutoff_bounded_jet Q hs (Real.exp_pos r)
      (by linarith only [hrt,hTU]) hL).1
    let B₀ := ∑ i ∈ Q.indices,Q.c i*(Q.component i).M^4
    have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun i hi ↦ mul_nonneg (Q.positive i hi).le (pow_nonneg (Q.component i).M_nonneg _)
    have hWB : ∀ᵐ x ∂round n, |W x| ≤ B₀ := (Measure.absolutelyContinuous_of_le_smul p.le_weighted)
      ((Q.weight_bounded hs.le).2.2.mono fun x hx ↦ by rwa [abs_of_nonneg (hW₀ x)])
    have hHB : ∀ᵐ x ∂round n, |H r x| ≤ 1 := ae_of_all _ fun x ↦ by
      have he := sharpHighScalarCutoff_mem_Icc (s/(Real.exp r)^18) (v (Real.exp r) x)
      change |1-sharpHighScalarCutoff (s/(Real.exp r)^18) (v (Real.exp r) x)| ≤ 1
      rw [abs_of_nonneg (sub_nonneg.mpr he.2)]
      exact sub_le_self _ he.1
    exact (volumeHOne_mul_bounded hW hH hB₀ zero_le_one hWB hHB).2.1
  have hM₀ (r : ℝ) : 0 ≤ (2:ℝ)^j*(J r+I r) := by positivity [hJ r,hI r]
  have hBound (r : ℝ) (hr : r ∈ U) :
      RankOne.DualBound (Real.exp r) (fun x ↦ (χ r x*ρ x) • A x (H r x • dW x+W x • dH r x)) (N r) := by
    have hrt : Real.exp r ≤ T := hr.1
    exact hVec hn Q hs (Real.exp_pos r) (by linarith only [hrt,hTU]) j hr.2
  obtain ⟨Y,hYm,hWeak,hYN,hYPair,hOutside⟩ := current_trajectory_of_gradient hn h hdGm hχm hχB
    Real.measurable_exp Real.exp_pos hU hGid hd' hSupport N (fun _ _ ↦ Real.sqrt_nonneg _) hBound
  refine ⟨Y,hYm,hWeak,(fun r hr ↦ ⟨?_,(hYN r hr).2⟩),?_,hOutside⟩
  · have hsq := pow_le_pow_left₀ (norm_nonneg _) (hYN r hr).1 2
    dsimp only [N] at hsq
    rw [mul_pow,Real.sq_sqrt (by positivity [hJ r,hI r]),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hsq
    exact hsq.trans_eq (by ring)
  · intro r hr F
    exact hYPair r hr F

end YauGap.Geometry
