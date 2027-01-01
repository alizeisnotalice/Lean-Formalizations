module

public import Gap.Geometry.CommonM6Summability

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Recovery YauGap.Comparison
open scoped ContDiff InnerProductSpace ENNReal NNReal

namespace YauGap.Geometry

set_option maxHeartbeats 2800000 in
/-- The physical common (M:6) gradient estimate with the two original
component sums. Each component factor depends only on its shape. The
same choice works for all finite lists and positive mixing weights. -/
theorem actual_common_M6_gradient_uniform_shapes.{u}
    {c C M₀ : ℝ} (hc : 0 < c) (hcc : c ≤ C) (hM₀ : 0 ≤ M₀) :
    ∃ (D : ℝ → ℝ → ℝ → ℝ) (A₀ : ℝ), 0 < A₀ ∧
      (∀ ε b M, 0 ≤ D ε b M) ∧
      (∀ {ι : Type u} {n : ℕ} (hn : 0 < n) (_hn₂ : 2 ≤ n)
      {ρ : Amb n → ℝ} {A : Amb n → End n}
      {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s T : ℝ}
      (X : CommonPhysicalSources hn p pair s ι) (_B : Transport.Range X (c/1536) (1536*C) T),
      (∀ i ∈ X.indices, X.c i ≤ 1) →
      (∀ i ∈ X.indices, (X.component i).ε ≤ 1) →
      (∀ i ∈ X.indices, 0 < (X.component i).b) →
      (∀ i ∈ X.indices, weightedH2Value p (X.component i).q ≠ 0) →
      (∀ i ∈ X.indices, ∀ᵐ x ∂weighted ρ, |weightedH2X p pair.1.continuous s (X.component i).q x| ≤ (X.component i).M) →
      ∀ (y : ι → RoundDomain n),
      (∀ i ∈ X.indices, weightedH2Value p (X.component i).q = weightedH2X p pair.1.continuous s (y i)) →
      ∀ K : ι → ℝ,
      (∀ i ∈ X.indices, ‖weightedH2Value p (X.component i).q‖^2 ≤ K i) →
      (∀ i ∈ X.indices, (∫ x,⟪A x (roundH2Gradient (X.component i).u x),
        roundH2Gradient (X.component i).u x⟫_ℝ ∂weighted ρ) ≤ 9*K i) →
      (∀ i ∈ X.indices, ⟪weightedH2Value p (y i),weightedH2L p A pair.2.1.continuous (y i)⟫_ℝ+
        ⟪weightedH2Value p (X.component i).q,weightedH2L p A pair.2.1.continuous (X.component i).q⟫_ℝ ≤ K i) →
      (∀ i ∈ X.indices, s*‖roundH2Gradient (y i)‖^2 ≤ K i) →
      T ≤ 1 → 4*cutoffTime T ≤ X.U → (2^57:ℝ)*Real.exp 1920000*T^30 ≤ 1 →
      (768*C)*(2^196:ℝ)*T^36 ≤ 1 → (10^9:ℝ)*9 ≤ -Real.log T →
      Real.log (768*C) ≤ 3*(-Real.log T) → (∀ᵐ x ∂round n, X.weight x ≤ M₀) →
      ∀ K₀ : ℝ,
      let B i := D (X.component i).ε (X.component i).b (X.component i).M
      (∑ i ∈ X.indices,X.c i*(B i*K i)) ≤ K₀ →
      (∑ i ∈ X.indices,Real.sqrt (X.c i)*B i*Real.sqrt (K i)) ≤ Real.sqrt K₀ →
      (∫⁻ t,∫⁻ x in centralBand c C s X.scale t,
        ENNReal.ofReal (commonNormalizedScaleStressEnergy X t x) ∂X.law ∂logTime T) ≤ ENNReal.ofReal (A₀*K₀)) := by
  let a := c/192
  let β := 8*C
  let c' := c/1536
  let C' := 1536*C
  let f := actualCentralProfile c C
  have hC := hc.trans_le hcc
  have ha : 0 < a := by unfold a; positivity
  have hab : a ≤ β := by unfold a β; linarith only [hc,hcc]
  have hc' : 0 < c' := by unfold c'; positivity
  have hca : c' < a/4 := by unfold c' a; linarith only [hc]
  have hbC : 96*β < C' := by unfold β C'; linarith only [hC]
  have hCC : C ≤ 96*β := by unfold β; linarith only [hC]
  have hf : ContDiff ℝ ∞ f := movingCentralProfile_smooth _ _ _ _
  have hfC : HasCompactSupport f := actualCentralProfile_compact hc hcc
  have hfR (z : ℝ) : f z ∈ Icc (0:ℝ) 1 := movingCentralProfile_bounds _ _ _ _ z
  have hfB (z : ℝ) : |f z| ≤ 1 := (abs_of_nonneg (hfR z).1).le.trans (hfR z).2
  have hfS : ∀ z ∉ Icc a β, f z = 0 := common_m6_profile_support hc hcc
  obtain ⟨L₀,hL₀,hDeriv⟩ := actual_profile_deriv_square hc hcc
  obtain ⟨D,hD⟩ := smoothTransition_lipschitz
  obtain ⟨Lf,hLf,hDf⟩ := exists_abs_bound_of_compact_support (hf.continuous_deriv (by simp)) hfC.deriv
  obtain ⟨D₃,D₀,D₁,hD₁,hProfile₀⟩ := actual_common_profile_W16_uniform_shapes.{u}
    hc' hca hab hbC hf hfC hfB hfS hLf hDf
  let R := commonM6FinalConstant a β c' C' C L₀ D₁ D
  let A₀ := |R|+1
  let Df ε b M := commonM6ComponentCoeff a β M₀ D (D₃ ε b M) (D₀ ε b M) ε b M
  have hRA : R ≤ A₀ := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨Df,A₀,by unfold A₀; positivity,fun ε b M => commonM6ComponentCoeff_nonneg a β M₀ D (D₃ ε b M) (D₀ ε b M) ε b M,?_⟩
  intro ι n hn hn₂ ρ A p pair s T X B hCi hε₁ hb₀ hq₀ hXq y hY K hK hE hL hY'
    hT₁ hCut hShort hSmall₂ hN hLog hUpper K₀ Df' hSum hNorm
  let ε i := (X.component i).ε
  let b₀ i := (X.component i).b
  let M i := (X.component i).M
  obtain ⟨hD₃,hD₀,hProfile⟩ := hProfile₀ X.indices ε b₀ M
    (fun i _ => (X.component i).ε_pos) hε₁ hb₀ (fun i _ => (X.component i).M_nonneg)
  let D₀' i := D₀ (ε i) (b₀ i) (M i)
  let D₃' i := D₃ (ε i) (b₀ i) (M i)
  have hD₀' (i : ι) (hi : i ∈ X.indices) : 0 ≤ D₀' i := (hD₀ i hi).le
  have hK₀ := common_m6_budget_of_summability X B.hs hT₁ ha hab hM₀ D D₃' D₀'
    hD₀' y K hε₁ hY hK hE hL hY' hSum hNorm
  let B₀ := common_transport_subrange X B hc hcc (hCC.trans hbC.le)
  have hSmall₁ : (96*β)*(2^52:ℝ)*T^48 ≤ 1 := by
    refine le_trans ?_ B.small
    have hExp : 1 ≤ Real.exp 1920000 := Real.one_le_exp (by norm_num)
    have h := mul_le_mul_of_nonneg_left hExp (show 0 ≤ C' from (hc'.trans_le B.hcc).le)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hbC.le.trans (by rwa [mul_one] at h)) (by norm_num)) (pow_nonneg B.hT.le _)
  have hPlateau (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Amb n) (hx : ‖x‖ = Real.sqrt n)
      (hB : x ∈ centralBand c C s X.scale t) : f (scalePrimitive X.scale t x/s) = 1 := by
    apply common_m6_profile_plateau X B.hs hc hcc ht.1 (B.time ht).1 _ hx hB
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (by norm_num))
      (pow_nonneg ht.1.le 48))).trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ht.1.le ht.2 48) (by positivity)).trans hSmall₁)
  obtain ⟨F₃,F₁,hF₃,hF₁,hFPair,_,hFI,_,_,hGB⟩ := hProfile hn hn₂ X B rfl hCi
    (fun _ _ => ⟨rfl,rfl,rfl⟩) hq₀ hXq y hY hT₁ hCut hShort
  have hPair (w : ℝ) (hw : w ≤ Real.log T) : CommonW16Pairing X f w (fun z => F₃ z w) (fun z => F₁ z w) :=
    hFPair w ((Real.le_log_iff_exp_le B.hT).mp hw)
  have hβ : 96*β = 768*C := by unfold β; ring
  rw [← hβ] at hSmall₂ hLog
  have hFinal := common_m6_closure X ha hab B B₀ hca.le hbC.le hCC hT₁ hCut hSmall₁ hSmall₂
    hN hLog hf hfC hfR hfS hPlateau hL₀.le hDeriv hLf hDf hD K hK hE
    hM₀ hUpper hD₀' hD₁.le y hK₀ hF₃ hF₁ hPair hFI hGB
  have hKp : 0 ≤ K₀ := ((integral_nonneg (X.weight_bounded B.hs.le).1).trans
    (common_time_error_mass_ge_mass X B.hs)).trans hK₀.time
  rw [← common_scale_gradient_budget_law B₀]
  exact hFinal.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hRA hKp))

end YauGap.Geometry
