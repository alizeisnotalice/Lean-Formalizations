module

public import Gap.Angular.ActualSinglePrimitiveCurl
public import Gap.Angular.BorelVariableCurl
public import Gap.Angular.ActualSingleCurlTimeBudget
public import Gap.Moving.ActualPrimitiveMeasurable

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

/-- Borel distributional trajectory for the actual central source in (W16),
with its original physical support and the precise derivative cost of its
primitive cutoff. -/
theorem actual_central_curl_trajectory {ε b M c C : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb : 0 < b) (hM : 0 ≤ M) (hc : 0 < c) (hcC : c ≤ C) :
    ∃ D ≥ 0, ∀ {n : ℕ} (hn : 0 < n) (hn₂ : 2 ≤ n)
      {ρ : Amb n → ℝ} {A : Amb n → End n} (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
      {s : ℝ} (hs : 0 < s) (u q y : RoundDomain n)
      (hq : ∀ᵐ z ∂weighted ρ, |weightedH2Value p q z| ≤ M)
      (hXq : ∀ᵐ z ∂weighted ρ, |weightedH2X p h.1.continuous s q z| ≤ M)
      (hq₀ : weightedH2Value p q ≠ 0)
      (hu : ∀ᵐ z ∂weighted ρ, max
        (obstacleY p h ε u z - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) z)
        (obstacleZ p h s ε u z - obstacleZ p h s ε q z) = 0)
      {T : ℝ}, 0 < T → T ≤ 1 → 2*T ≤ ε^2/32 → (1536*C)*Real.exp 1920000*(2^52:ℝ)*T^48 ≤ 1 →
      let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
      let W := obstacleWeight b (weightedH2Value p u)
      let dW := obstacleWeightedGrad b p u
      let U := {r : ℝ | Real.exp r ≤ T}
      let S r := centralBand (c/1536) (1536*C) s v (Real.exp r)
      let B r := {x | ‖x‖ = Real.sqrt n ∧ x ∈ centralBand (c/768) (768*C) s v (Real.exp r)}
      let V r x := scalePrimitive v (Real.exp r) x/s
      let H r x := actualCentralProfile c C (V r x)
      let dH r x := deriv (actualCentralProfile c C) (V r x) • (s⁻¹ • scalePrimitiveGradient v (Real.exp r) x)
      let J r := (∫ x in S r,hsSq (singleCorrected ρ A p s q y x) ∂round n)+
        s^2*Real.exp r*(∫ x in S r,‖roundH2Gradient y x‖^2 ∂round n)+
        s*(∫ x in S r,singleCurlEnergy p A b M u q x ∂weighted ρ)
      let I r := ∫ x in S r,W x*⟪A x (dH r x),dH r x⟫_ℝ ∂weighted ρ
      ∃ Y : (r : ℝ) → rankThreeSobolevSpace n (Real.exp r),
        Measurable (fun r ↦ ‖Y r‖^2) ∧
        (∀ F : SmoothRankThreeFields n, Measurable (fun r ↦ ⟪Y r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ)) ∧
        (∀ r ∈ U, ‖Y r‖^2 ≤ D*(J r+s*I r) ∧ RankThreeDistributionSupported (Y r) (B r)) ∧
        (∀ r ∈ U, ∀ F : SmoothRankThreeFields n, ⟪rankThreeSobolevJet n (Real.exp r) F,Y r⟫_ℝ =
          ∫ x,normalTensorSobolevPair ρ (W*H r) A (fun z ↦ H r z • dW z+W z • dH r z) F.val x ∂round n) ∧
        ∀ r ∉ U, Y r = 0 := by
  obtain ⟨D,hD,hLocal⟩ := actual_single_primitive_curl_dual hε hε₁ hb hM hc hcC
  refine ⟨D,hD,?_⟩
  intro n hn hn₂ ρ A p h s hs u q y hq hXq hq₀ hu T hT hT₁ hTU hsmall
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let W := obstacleWeight b (weightedH2Value p u)
  let dW := obstacleWeightedGrad b p u
  let U := {r : ℝ | Real.exp r ≤ T}
  let S r := centralBand (c/1536) (1536*C) s v (Real.exp r)
  let B r := {x | ‖x‖ = Real.sqrt n ∧ x ∈ centralBand (c/768) (768*C) s v (Real.exp r)}
  let V r x := scalePrimitive v (Real.exp r) x/s
  let f := actualCentralProfile c C
  let H r x := f (V r x)
  let dH r x := deriv f (V r x) • (s⁻¹ • scalePrimitiveGradient v (Real.exp r) x)
  let J r := (∫ x in S r,hsSq (singleCorrected ρ A p s q y x) ∂round n)+
    s^2*Real.exp r*(∫ x in S r,‖roundH2Gradient y x‖^2 ∂round n)+
    s*(∫ x in S r,singleCurlEnergy p A b M u q x ∂weighted ρ)
  let I r := ∫ x in S r,W x*⟪A x (dH r x),dH r x⟫_ℝ ∂weighted ρ
  let N r := Real.sqrt (D*(J r+s*I r))
  obtain ⟨a,ha,hA⟩ := actual_primitive_value_gradient_measurable hn p h hs hε hb.le hM u q hq hq₀ hu T hTU
  let V₀ r x := (a (Real.exp r,x)).1/s
  let H₀ r x := f (V₀ r x)
  let dH₀ r x := deriv f (V₀ r x) • (s⁻¹ • (a (Real.exp r,x)).2)
  have hf : ContDiff ℝ ∞ f := movingCentralProfile_smooth _ _ _ _
  have hDf := ((show ContDiff ℝ ((∞ : ℕ∞ω)+1) f by simpa using hf).deriv').continuous
  have hfB (r : ℝ) : f r ∈ Icc 0 1 := movingCentralProfile_bounds _ _ _ _ _
  have hV₀ : Measurable (Function.uncurry V₀) :=
    ((measurable_fst.comp ha).comp ((Real.measurable_exp.comp measurable_fst).prodMk measurable_snd)).div_const _
  have hH₀ : Measurable (Function.uncurry H₀) := hf.continuous.measurable.comp hV₀
  have hdH₀ : Measurable (Function.uncurry dH₀) := (hDf.measurable.comp hV₀).smul
    ((measurable_const (a := s⁻¹)).smul
      ((measurable_snd.comp ha).comp ((Real.measurable_exp.comp measurable_fst).prodMk measurable_snd)))
  have huB : ∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ M := by
    filter_upwards [obstacle_solution_below hn p h hs.le hε.le hu,hq] with x hx hy
    exact hx.trans ((le_abs_self _).trans hy)
  have hW : VolumeHOne W dW := obstacle_volumeHOne_actual p u b M huB
  let W₀ := hW.1.aestronglyMeasurable.mk W
  let dW₀ := hW.2.1.aestronglyMeasurable.mk dW
  let G r x := W₀ x*H₀ r x
  let dG r x := H₀ r x • dW₀ x+W₀ x • dH₀ r x
  have hGm : Measurable (Function.uncurry G) :=
    (hW.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_snd).mul hH₀
  have hdGm : Measurable (Function.uncurry dG) :=
    (hH₀.smul (hW.2.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_snd)).add
    ((hW.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_snd).smul hdH₀)
  have hGid (r : ℝ) (hr : r ∈ U) :
      ∀ᵐ x ∂round n, (W*H r) x = G r x ∧ H r x • dW x+W x • dH r x = dG r x := by
    filter_upwards [round_support n,hW.1.aestronglyMeasurable.ae_eq_mk,hW.2.1.aestronglyMeasurable.ae_eq_mk] with x hx hxW hxd
    have hEq := hA (Real.exp r) ⟨Real.exp_pos r,hr⟩ x hx
    change W x = W₀ x at hxW
    change dW x = dW₀ x at hxd
    change W x*H r x = W₀ x*H₀ r x ∧ H r x • dW x+W x • dH r x = H₀ r x • dW₀ x+W₀ x • dH₀ r x
    have he₁ : H₀ r x = H r x := by unfold H₀ V₀ H V; rw [hEq]
    have he₂ : dH₀ r x = dH r x := by unfold dH₀ V₀ dH V; rw [hEq]
    rw [he₁,he₂,hxW,hxd]
    exact ⟨rfl,rfl⟩
  have hsmallr (r : ℝ) (hr : r ∈ U) : (1536*C)*Real.exp 1920000*(2^52:ℝ)*(Real.exp r)^48 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_nonneg r) hr 48)
      (by have hC := hc.trans_le hcC; positivity)).trans hsmall
  have hAt (r : ℝ) (hr : r ∈ U) := hLocal hn hn₂ p h hs u q y hq hXq hq₀ hu
    (Real.exp_pos r) (hr.trans hT₁) (by linarith only [(show Real.exp r ≤ T from hr),hTU]) (hsmallr r hr)
  have hGG (r : ℝ) (hr : r ∈ U) : VolumeHOne (G r) (dG r) :=
    volumeHOne_congr_ae (hAt r hr).choose ((hGid r hr).mono fun _ h ↦ h.1) ((hGid r hr).mono fun _ h ↦ h.2)
  have hSupport (r : ℝ) (hr : r ∈ U) : ∀ᵐ x ∂round n, x ∉ B r → (1:ℝ) = 0 ∨ (G r x = 0 ∧ dG r x = 0) := by
    have ht := Real.exp_pos r
    have hC := hc.trans_le hcC
    have he : (768*C)*(2^52:ℝ)*(Real.exp r)^48 ≤ 1 := by
      have hExp := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1920000)
      have hP := mul_le_mul_of_nonneg_left hExp (show 0 ≤ (768*C)*(2^52:ℝ)*(Real.exp r)^48 by positivity)
      nlinarith only [hP,hsmallr r hr,show 0 ≤ (768*C)*(2^52:ℝ)*(Real.exp r)^48 by positivity]
    filter_upwards [round_support n,hGid r hr] with x hx hxG hxB
    have hm := (actual_central_profile_band hn p h hs hε hb.le hM u q hq hq₀ hu ht
      (by linarith only [(show Real.exp r ≤ T from hr),hTU]) hc hcC he hx).2
    have hZ : H r x = 0 := le_antisymm (le_of_not_gt fun hp ↦ hxB ⟨hx,hm hp⟩) (hfB _).1
    have hMin : IsLocalMin f (V r x) := Eventually.of_forall (fun z ↦ by change H r x ≤ f z; rw [hZ]; exact (hfB z).1)
    have hDZ : dH r x = 0 := by unfold dH; rw [hMin.deriv_eq_zero,zero_smul]
    exact Or.inr ⟨by rw [← hxG.1]; simp only [Pi.mul_apply,hZ,mul_zero],by rw [← hxG.2,hZ,hDZ,zero_smul,smul_zero,add_zero]⟩
  have hPair (r : ℝ) (hr : r ∈ U) (F : SmoothRankThreeFields n) :
      (∫ x,normalTensorSobolevPair ρ (G r) A (dG r) F.val x ∂round n) =
        ∫ x,normalTensorSobolevPair ρ (W*H r) A (fun z ↦ H r z • dW z+W z • dH r z) F.val x ∂round n := by
    apply integral_congr_ae
    filter_upwards [hGid r hr] with x hx
    rw [normalTensorSobolevPair_coeffs,normalTensorSobolevPair_coeffs,← hx.1,← hx.2]
  have hCost (r : ℝ) (hr : r ∈ U) : 0 ≤ D*(J r+s*I r) := (sq_nonneg _).trans (hAt r hr).choose_spec
  have hBound (r : ℝ) (hr : r ∈ U) (F : SmoothRankThreeFields n) :
      |∫ x,(1:ℝ)*normalTensorSobolevPair ρ (G r) A (dG r) F.val x ∂round n| ≤ N r*‖rankThreeSobolevJet n (Real.exp r) F‖ := by
    simp only [one_mul]
    rw [hPair r hr F,← weakNormalCurl_pair hn h (hAt r hr).choose (Real.exp_pos r) (hr.trans hT₁) F]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [Real.sq_sqrt (hCost r hr)]; exact (hAt r hr).choose_spec)) (norm_nonneg _))
  obtain ⟨Y,hYm,hWeak,hYN,hYPair,hOutside⟩ := variable_weighted_normalCurl_trajectory hn h hGm hdGm
    (χ := fun _ _ ↦ (1:ℝ)) measurable_const (fun _ _ ↦ by simp) Real.measurable_exp Real.exp_pos
    (measurableSet_le Real.measurable_exp measurable_const) hGG hSupport N (fun _ _ ↦ Real.sqrt_nonneg _) hBound
  refine ⟨Y,hYm,hWeak,(fun r hr ↦ ⟨?_,(hYN r hr).2⟩),?_,hOutside⟩
  · have hsq := pow_le_pow_left₀ (norm_nonneg _) (hYN r hr).1 2
    dsimp only [N] at hsq
    rwa [Real.sq_sqrt (hCost r hr)] at hsq
  · intro r hr F
    have he := hYPair r hr F
    simp only [one_mul] at he
    exact he.trans (hPair r hr F)

end YauGap.Geometry
