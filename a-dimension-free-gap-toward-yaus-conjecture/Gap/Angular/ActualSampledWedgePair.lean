module

public import Gap.Angular.ActualSampledWedge
public import Gap.Angular.LocalWedgePairing
public import Gap.Angular.ObstacleWeakHOne
public import Gap.Angular.WeakSobolevTangency
public import Gap.Angular.DyadicObstacleMultiplier

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The localized sampled-normal term of (W14) has the product of
the true stress cost and the (W,dτ) trace of the test tensor. -/
theorem actual_sampled_wedge_pair (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (u q : RoundDomain n) {b M D : ℝ}
    (hb : 0 ≤ b) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (huM : ∀ᵐ y ∂weighted ρ, weightedH2Value p u y ≤ M)
    (hqM : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    {ξ : Amb n → ℝ} (hξ : AEStronglyMeasurable ξ (weighted ρ))
    (hξB : ∀ᵐ x ∂weighted ρ, |ξ x| ≤ D*obstacleWeight b (weightedH2Value p u) x)
    {Y : Amb n → RankThree n} (hY : Continuous Y) (S : Set (Amb n)) :
    let μ := (weighted ρ).restrict S
    let W := obstacleWeight b (weightedH2Value p u)
    let dW := obstacleWeightedGrad b p u
    let dq := roundH2Gradient q
    let E x := obstacleRelativeEnergy b p A u x+D^2*M^4*⟪A x (dq x),dq x⟫_ℝ
    |∫ x, ⟪wedgeRankThree (dW x-ξ x • dq x) (complement A x),Y x⟫_ℝ ∂μ| ≤
      Real.sqrt 8*Real.sqrt (∫ x,E x ∂μ)*Real.sqrt (∫ x,W x*‖Y x‖^2 ∂μ) := by
  let τ := weighted ρ
  let μ := τ.restrict S
  let W := obstacleWeight b (weightedH2Value p u)
  let dW := obstacleWeightedGrad b p u
  let dq := roundH2Gradient q
  let E x := obstacleRelativeEnergy b p A u x+D^2*M^4*⟪A x (dq x),dq x⟫_ℝ
  let Z x := W x*‖Y x‖^2
  let R x := ⟪wedgeRankThree (dW x-ξ x • dq x) (complement A x),Y x⟫_ℝ
  let U x := Real.sqrt (E x)
  let V x := Real.sqrt (Z x)
  have hAB : round n ≪ τ := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hBA : τ ≪ round n := Measure.absolutelyContinuous_of_le_smul p.weighted_le
  have hW : VolumeHOne W dW := obstacle_volumeHOne_actual p u b M huM
  have hq' : ∀ᵐ x ∂round n, |roundH2Value q x| ≤ M := by
    filter_upwards [hAB hqM,hAB (p.volumeToWeighted_ae (roundH2Value q))] with x hx hy
    rw [show weightedH2Value p q x=roundH2Value q x from hy] at hx
    exact hx
  have hq : VolumeHOne (roundH2Value q) dq := roundDomain_volumeHOne_bounded q hq'
  have hWtan : ∀ᵐ x ∂τ, ⟪dW x,x⟫_ℝ = 0 := hBA (volumeHOne_gradient_tangent hn hW)
  have hqtan : ∀ᵐ x ∂τ, ⟪dq x,x⟫_ℝ = 0 := hBA (volumeHOne_gradient_tangent hn hq)
  have hWB : ∀ᵐ x ∂τ, W x ≤ M^4 := huM.mono fun x hx ↦ by
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith only [hx,hb]) hM) 4
  have hEi : Integrable E μ := ((obstacleRelativeEnergy_integrable p h u b M huM).add
    ((roundGraph_stressEnergy_integrable p h q).const_mul _)).restrict
  have hE₀ : ∀ᵐ x ∂μ, 0 ≤ E x := by
    refine ae_restrict_of_ae ?_
    filter_upwards [obstacleRelativeEnergy_nonneg p h u b,h.2.2.1.2.1] with x hx hr
    exact add_nonneg hx (mul_nonneg (by positivity) ((h.2.2.2 x hr).2.1.2.2.1 _))
  have hZi : Integrable Z μ := by
    have hYI := h.2.2.1.integrable (hY.norm.pow 2)
    simpa only [Z,W,obstacleWeight,posPow,one_mul,Pi.pow_apply] using (obstacle_posPow_integrable_mul p u b M huM 4 1 hYI).restrict
  have hZ₀ (x : Amb n) : 0 ≤ Z x := mul_nonneg (obstacleWeight_nonneg _ _ _) (sq_nonneg _)
  have hUL : MemLp U 2 μ :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hEi.aestronglyMeasurable)).mpr
      (hEi.congr (hE₀.mono fun x hx ↦ (Real.sq_sqrt hx).symm))
  have hVL : MemLp V 2 μ :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hZi.aestronglyMeasurable)).mpr
      (hZi.congr (ae_of_all μ fun x ↦ (Real.sq_sqrt (hZ₀ x)).symm))
  have hDom : ∀ᵐ x ∂μ, |R x| ≤ Real.sqrt 8*(U x*V x) := by
    filter_upwards [ae_restrict_of_ae (s := S) hWtan,ae_restrict_of_ae (s := S) hqtan,
      ae_restrict_of_ae (s := S) hWB,ae_restrict_of_ae (s := S) hξB,
      ae_restrict_of_ae (s := S) h.2.2.1.2.1,hE₀] with x hw hq hbw hξw hx he
    let T := wedgeRankThree (dW x-ξ x • dq x) (complement A x)
    have hW₀ : 0 ≤ W x := obstacleWeight_nonneg _ _ _
    have hzero (hz : W x = 0) : dW x = 0 := by
      let z := max (weightedH2Value p u x-b) 0
      have hz' : z = 0 := by
        by_contra hne
        exact (pow_ne_zero 4 hne) (show z^4=0 from hz)
      change (4*z^3) • roundH2Gradient u x = 0
      simp [hz']
    have hh := actual_normal_wedge_relative_energy hn h hx hw hq hW₀ hbw hξw hD hzero
    change ‖T‖^2 ≤ 8*W x*E x at hh
    have hR := Real.sqrt_le_sqrt hh
    rw [Real.sqrt_sq (norm_nonneg T),Real.sqrt_mul (show (0:ℝ) ≤ 8*W x by positivity),
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 8)] at hR
    have hV : V x = Real.sqrt (W x)*‖Y x‖ := by
      unfold V Z
      rw [Real.sqrt_mul hW₀,Real.sqrt_sq (norm_nonneg _)]
    change |⟪T,Y x⟫_ℝ| ≤ _
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right hR (norm_nonneg _)).trans_eq
      (by rw [hV]; unfold U; ring))
  have hRm : AEStronglyMeasurable R μ := by
    have hDm : AEStronglyMeasurable dW μ :=
      (hW.2.1.aestronglyMeasurable.mono_ac hBA).mono_measure Measure.restrict_le_self
    have hqm : AEStronglyMeasurable dq μ :=
      (hq.2.1.aestronglyMeasurable.mono_ac hBA).mono_measure Measure.restrict_le_self
    have hξm : AEStronglyMeasurable ξ μ := hξ.mono_measure Measure.restrict_le_self
    have hB := (continuous_complement h.2.1.continuous).aestronglyMeasurable (μ := μ)
    exact (continuous_wedgeRankThree.comp_aestronglyMeasurable
      ((hDm.sub (hξm.smul hqm)).prodMk hB)).inner hY.aestronglyMeasurable
  have hUV : Integrable (fun x ↦ U x*V x) μ := hUL.integrable_mul hVL
  have hRI : Integrable R μ := (hUV.const_mul (Real.sqrt 8)).mono' hRm
    (hDom.mono fun _ hx ↦ by simpa only [Real.norm_eq_abs] using hx)
  have hCS := integral_abs_mul_le_sqrt_mul_sqrt hUL hVL
  have hUeq : (∫ x,U x^2 ∂μ) = ∫ x,E x ∂μ :=
    integral_congr_ae (hE₀.mono fun x hx ↦ Real.sq_sqrt hx)
  have hVeq : (∫ x,V x^2 ∂μ) = ∫ x,Z x ∂μ :=
    integral_congr_ae (ae_of_all μ fun x ↦ Real.sq_sqrt (hZ₀ x))
  rw [hUeq,hVeq] at hCS
  simp only [U,V,abs_of_nonneg (Real.sqrt_nonneg _)] at hCS
  have hI := integral_mono_ae hRI.abs (hUV.const_mul _) hDom
  rw [integral_const_mul] at hI
  exact abs_integral_le_integral_abs.trans (hI.trans
    ((mul_le_mul_of_nonneg_left hCS (Real.sqrt_nonneg _)).trans_eq (by change _ = _; ring)))

end YauGap.Geometry
