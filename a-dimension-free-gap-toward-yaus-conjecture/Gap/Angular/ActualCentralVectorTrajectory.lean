module

public import Gap.Angular.ActualSinglePrimitiveCurl
public import Gap.Angular.RoundCurrentJet
public import Gap.Angular.ActualSinglePrimitiveVector
public import Gap.Angular.CentralDerivativeVector
public import Gap.Angular.ActualSingleCurlTimeBudget
public import Gap.Moving.ActualPrimitiveMeasurable

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

/-- Borel distributional trajectory for the actual central current in (W16),
with its original physical support and the precise derivative cost of its
primitive cutoff. -/
theorem actual_central_vector_trajectory {ε b M c C : ℝ}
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
        (∀ r ∈ U, ‖Y r‖^2 ≤ D*(J r+s*I r) ∧ RankOne.IsWeakVector hn (Y r) ∧ RankThreeDistributionSupported (Y r) (B r)) ∧
        (∀ r ∈ U, ∀ F : RankOne.SmoothTangent n, ⟪Y r,rankThreeSobolevJet n (Real.exp r) (RankOne.smoothEmbed n F)⟫_ℝ =
          ∫ x,⟪ρ x • A x (H r x • dW x+W x • dH r x),F.val x⟫_ℝ ∂round n) ∧
        ∀ r ∉ U, Y r = 0 := by
  obtain ⟨_,_,hLocal⟩ := actual_single_primitive_curl_dual hε hε₁ hb hM hc hcC
  let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(24*768*Real.exp 1935000)*C
  have hK : 0 ≤ K := by unfold K; have hC := hc.trans_le hcC; positivity
  refine ⟨4*K,by positivity,?_⟩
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
  let N r := Real.sqrt (2*K*(J r+s*I r))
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
  let dG r x := H₀ r x • dW₀ x+W₀ x • dH₀ r x
  have hdGm : Measurable (Function.uncurry dG) :=
    (hH₀.smul (hW.2.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_snd)).add
    ((hW.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_snd).smul hdH₀)
  have hGid (r : ℝ) (hr : r ∈ U) :
      ∀ᵐ x ∂round n, H r x • dW x+W x • dH r x = dG r x := by
    filter_upwards [round_support n,hW.1.aestronglyMeasurable.ae_eq_mk,hW.2.1.aestronglyMeasurable.ae_eq_mk] with x hx hxW hxd
    have hEq := hA (Real.exp r) ⟨Real.exp_pos r,hr⟩ x hx
    change W x = W₀ x at hxW
    change dW x = dW₀ x at hxd
    change H r x • dW x+W x • dH r x = H₀ r x • dW₀ x+W₀ x • dH₀ r x
    have he₁ : H₀ r x = H r x := by unfold H₀ V₀ H V; rw [hEq]
    have he₂ : dH₀ r x = dH r x := by unfold dH₀ V₀ dH V; rw [hEq]
    rw [he₁,he₂,hxW,hxd]
  have hsmallr (r : ℝ) (hr : r ∈ U) : (1536*C)*Real.exp 1920000*(2^52:ℝ)*(Real.exp r)^48 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_nonneg r) hr 48)
      (by have hC := hc.trans_le hcC; positivity)).trans hsmall
  have hAt (r : ℝ) (hr : r ∈ U) := hLocal hn hn₂ p h hs u q y hq hXq hq₀ hu
    (Real.exp_pos r) (hr.trans hT₁) (by linarith only [(show Real.exp r ≤ T from hr),hTU]) (hsmallr r hr)
  have hd' (r : ℝ) (hr : r ∈ U) : MemLp (fun x ↦ H r x • dW x+W x • dH r x) 2 (round n) :=
    (hAt r hr).choose.2.1
  have hSupport (r : ℝ) (hr : r ∈ U) : ∀ᵐ x ∂round n, x ∉ B r → (1:ℝ) = 0 ∨ (H r x • dW x+W x • dH r x) = 0 := by
    have ht := Real.exp_pos r
    have hC := hc.trans_le hcC
    have he : (768*C)*(2^52:ℝ)*(Real.exp r)^48 ≤ 1 := by
      have hExp := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1920000)
      have hP := mul_le_mul_of_nonneg_left hExp (show 0 ≤ (768*C)*(2^52:ℝ)*(Real.exp r)^48 by positivity)
      nlinarith only [hP,hsmallr r hr,show 0 ≤ (768*C)*(2^52:ℝ)*(Real.exp r)^48 by positivity]
    filter_upwards [round_support n] with x hx hxB
    have hm := (actual_central_profile_band hn p h hs hε hb.le hM u q hq hq₀ hu ht
      (by linarith only [(show Real.exp r ≤ T from hr),hTU]) hc hcC he hx).2
    have hZ : H r x = 0 := le_antisymm (le_of_not_gt fun hp ↦ hxB ⟨hx,hm hp⟩) (hfB _).1
    have hMin : IsLocalMin f (V r x) := Eventually.of_forall (fun z ↦ by change H r x ≤ f z; rw [hZ]; exact (hfB z).1)
    have hDZ : dH r x = 0 := by unfold dH; rw [hMin.deriv_eq_zero,zero_smul]
    exact Or.inr (by rw [hZ,hDZ,zero_smul,smul_zero,add_zero])
  have hC := hc.trans_le hcC
  have hI (r : ℝ) : 0 ≤ I r := integral_nonneg_of_ae (ae_restrict_of_ae (h.2.2.1.2.1.mono fun x hx ↦
    mul_nonneg (obstacleWeight_nonneg _ _ _) ((h.2.2.2 x hx).2.1.2.2.1 _)))
  have hJ₃ (r : ℝ) : 0 ≤ ∫ x in S r,singleCurlEnergy p A b M u q x ∂weighted ρ := by
    apply integral_nonneg_of_ae
    apply ae_restrict_of_ae
    filter_upwards [obstacleRelativeEnergy_nonneg p h u b,h.2.2.1.2.1] with x hx hxR
    exact add_nonneg hx (mul_nonneg (by positivity) ((h.2.2.2 x hxR).2.1.2.2.1 _))
  have hJ (r : ℝ) : 0 ≤ J r := add_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) (integral_nonneg fun _ ↦ sq_nonneg _))) (mul_nonneg hs.le (hJ₃ r))
  have hBound (r : ℝ) (hr : r ∈ U) : RankOne.DualBound (Real.exp r)
      (fun x ↦ ((1:ℝ)*ρ x) • A x (H r x • dW x+W x • dH r x)) (N r) := by
    let S₀ := centralBand (c/768) (768*C) s v (Real.exp r)
    have hSub : S₀ ⊆ S r := fun x hx ↦ ⟨(mul_le_mul_of_nonneg_right (by linarith only [hc]) hs.le).trans hx.1,
      hx.2.trans (mul_le_mul_of_nonneg_right (by linarith only [hC]) hs.le)⟩
    have ht := Real.exp_pos r
    have hrt : Real.exp r ≤ T := hr
    have hSm : (768*C)*Real.exp 1920000*(2^52:ℝ)*(Real.exp r)^48 ≤ 1 := by
      have hDet := hsmallr r hr
      have h₀ : 0 ≤ (768*C)*Real.exp 1920000*(2^52:ℝ)*(Real.exp r)^48 := by positivity
      linarith only [hDet,h₀]
    have hSrc := actual_single_primitive_vector_dual hn p h hs hε hb.le hM u q hq hq₀ hu ht
      (by linarith only [hrt,hTU]) hc hcC hSm
    let J₀ := ∫ x in S₀,obstacleRelativeEnergy b p A u x ∂weighted ρ
    let I₀ := ∫ x in S₀,W x*⟪A x (dH r x),dH r x⟫_ℝ ∂weighted ρ
    let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
    have hWE := obstacleRelativeEnergy_integrable p h u b M huB
    have hQE := (roundGraph_stressEnergy_integrable p h q).const_mul (b⁻¹^2*M^4)
    have hJS : J₀ ≤ ∫ x in S r,singleCurlEnergy p A b M u q x ∂weighted ρ := by
      have hJ₀ := setIntegral_mono_set hWE.integrableOn (ae_restrict_of_ae (obstacleRelativeEnergy_nonneg p h u b)) (ae_of_all _ hSub)
      refine hJ₀.trans (integral_mono_ae hWE.restrict (hWE.add hQE).restrict ?_)
      filter_upwards [ae_restrict_of_ae (s := S r) h.2.2.1.2.1] with x hx
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) ((h.2.2.2 x hx).2.1.2.2.1 _))
    have hJ' : s*J₀ ≤ J r := (mul_le_mul_of_nonneg_left hJS hs.le).trans
      (le_add_of_nonneg_left (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))))
    have hJ₀ : 0 ≤ J₀ := integral_nonneg_of_ae (ae_restrict_of_ae (obstacleRelativeEnergy_nonneg p h u b))
    have hI₀ : 0 ≤ I₀ := integral_nonneg_of_ae (ae_restrict_of_ae (h.2.2.1.2.1.mono fun x hx ↦
      mul_nonneg (obstacleWeight_nonneg _ _ _) ((h.2.2.2 x hx).2.1.2.2.1 _)))
    have hH := (hAt r hr).choose
    have hfC : HasCompactSupport f := by
      apply HasCompactSupport.intro (isCompact_Icc (a := c/192) (b := 8*C))
      intro z hz
      have hl : c/192 < c/96 := by linarith only [hc]
      have hR : 4*C < 8*C := by linarith only [hC]
      by_cases hz₀ : z ≤ c/192
      · exact movingCentralProfile_zero hl hR (Or.inl hz₀)
      · exact movingCentralProfile_zero hl hR (Or.inr (le_of_not_ge fun hz₁ ↦ hz ⟨(lt_of_not_ge hz₀).le,hz₁⟩))
    have hH₁ : VolumeHOne (H r) (dH r) := (actual_central_weight_HOne hn p h hs hε hb.le hM u q hq hq₀ hu ht
      (by linarith only [hrt,hTU]) hf hfC).1
    have hWb : ∀ᵐ x ∂weighted ρ, 0 ≤ W x ∧ W x ≤ M^4 := huB.mono fun x hx ↦ by
      refine ⟨obstacleWeight_nonneg _ _ _,pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ hM) _⟩
      linarith only [hx,hb]
    have hWm := hW.1.aestronglyMeasurable.mono_ac (Measure.absolutelyContinuous_of_le_smul p.weighted_le)
    have hIE := (actual_central_cutoff_vector_cost p h hH₁ (pow_nonneg hM 4) hWm hWb (continuous_const (y := (0:Amb n))) (S r)).1
    have hIS : I₀ ≤ I r := setIntegral_mono_set hIE
      (ae_restrict_of_ae (h.2.2.1.2.1.mono fun x hx ↦ mul_nonneg (obstacleWeight_nonneg _ _ _) ((h.2.2.2 x hx).2.1.2.2.1 _))) (ae_of_all _ hSub)
    let N₀ := Real.sqrt (K*s)*(Real.sqrt J₀+Real.sqrt I₀)
    have hN₀ : N₀ ≤ N r := by
      apply (sq_le_sq₀ (by unfold N₀; positivity) (Real.sqrt_nonneg _)).mp
      change N₀^2 ≤ (Real.sqrt (2*K*(J r+s*I r)))^2
      rw [Real.sq_sqrt (by positivity [hJ r,hI r])]
      unfold N₀
      rw [mul_pow,Real.sq_sqrt (mul_nonneg hK hs.le)]
      have hQ : (Real.sqrt J₀+Real.sqrt I₀)^2 ≤ 2*(J₀+I₀) := by
        nlinarith only [sq_nonneg (Real.sqrt J₀-Real.sqrt I₀),Real.sq_sqrt hJ₀,Real.sq_sqrt hI₀]
      exact (mul_le_mul_of_nonneg_left hQ (mul_nonneg hK hs.le)).trans (by
        have hh := mul_le_mul_of_nonneg_left (add_le_add hJ' (mul_le_mul_of_nonneg_left hIS hs.le))
          (show 0 ≤ 2*K by positivity)
        nlinarith only [hh])
    intro Y hY hYT
    have hx := hSrc Y hY hYT
    change |roundVectorPair n (fun x ↦ ρ x • A x (H r x • dW x+W x • dH r x)) Y| ≤ N₀*RankOne.hOne (Real.exp r) Y at hx
    simpa only [one_mul] using hx.trans (mul_le_mul_of_nonneg_right hN₀ (show 0 ≤ RankOne.hOne (Real.exp r) Y from Real.sqrt_nonneg _))
  obtain ⟨Y,hYm,hWeak,hYN,hYPair,hOutside⟩ := current_trajectory_of_gradient hn h hdGm
    (χ := fun _ _ ↦ (1:ℝ)) measurable_const (fun _ _ ↦ by simp) Real.measurable_exp Real.exp_pos
    (measurableSet_le Real.measurable_exp measurable_const) hGid hd' hSupport N (fun _ _ ↦ Real.sqrt_nonneg _) hBound
  refine ⟨Y,hYm,hWeak,(fun r hr ↦ ⟨?_,(hYN r hr).2⟩),?_,hOutside⟩
  · have hsq := pow_le_pow_left₀ (norm_nonneg _) (hYN r hr).1 2
    dsimp only [N] at hsq
    rw [mul_pow,Real.sq_sqrt (by positivity [hJ r,hI r]),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hsq
    exact hsq.trans_eq (by ring)
  · intro r hr F
    simpa only [one_mul] using hYPair r hr F

end YauGap.Geometry
