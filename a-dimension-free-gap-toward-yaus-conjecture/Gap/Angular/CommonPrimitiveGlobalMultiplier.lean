module

public import Gap.Angular.ActualCommonCutoffMultiplier
public import Gap.Angular.CommonPrimitiveComparison
public import Gap.Angular.AmbientBandLocalization
public import Gap.Angular.RankThreeBandJet
public import Gap.Endpoint.CommonSmoothBandCutoff

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- The derivative of the true central primitive cutoff is a multiplier
on unrestricted physical rank-three Sobolev tests. The collar is inserted
using the actual positive common moving scale. -/
theorem actual_common_primitive_cutoff_global_multiplier_uniform {c C a b B : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b) (hca : c < a/4) (hbC : 96*b < C)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hSupp : ∀ r ∉ Icc a b, f r = 0)
    (hDeriv : ∀ r, |deriv f r| ≤ B) :
    ∃ M ≥ 0, ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
      {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (Q : CommonPhysicalSources hn p h s ι) {T t : ℝ},
      Transport.Range Q c C T → t ∈ Ioc 0 T → t ≤ 1 →
      ∀ F : SmoothRankThreeFields n, TangentRankThree F.val →
      let V x := scalePrimitive Q.scale t x/s
      let dH x := deriv f (V x) • (s⁻¹ • scalePrimitiveGradient Q.scale t x)
      (∫ x,‖F.val x‖^2*‖dH x‖^2 ∂round n) ≤ M*‖rankThreeSobolevJet n t F‖^2 := by
  let c' := (c+a/4)/2
  let C' := (C+96*b)/2
  have hc' : c < c' := by dsimp [c']; linarith only [hca]
  have hc'' : c' < a/4 := by dsimp [c']; linarith only [hca]
  have hC' : 96*b < C' := by dsimp [C']; linarith only [hbC]
  have hC'' : C' < C := by dsimp [C']; linarith only [hbC]
  have hOrd : a/4 ≤ 96*b := by linarith only [ha,hab]
  have hC : 0 ≤ C := by linarith only [ha,hab,hbC]
  obtain ⟨G,hG,hCut⟩ := exists_common_smooth_band_cutoff
    (hc.trans hc') hc'' hOrd hC'
  let K := (2+4/(1-(2 : ℝ)^(-(49/200 : ℝ)))^2)*(24*C*Real.exp 1935000)
  let M := B^2*(8*C*K+408*C^2)*(2+G)
  have hM : 0 ≤ M := by unfold M K; positivity
  refine ⟨M,hM,?_⟩
  intro n ρ A hn p h s ι Q T t R ht ht₁ F hFT
  let R' : Transport.Range Q c' C' T :=
    ⟨R.hs,hc.trans hc',(hc''.trans_le hOrd).le.trans hC'.le,R.hT,R.hU,
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC''.le (Real.exp_nonneg _)) (by positivity : 0 ≤ (2^52:ℝ)))
        (by positivity : 0 ≤ T^48)).trans R.small⟩
  obtain ⟨χ₀,hχ₀,hχ₀B,hχ₀R⟩ := hCut Q R' ht
  have htU : t ≤ Q.U := by have hU := (R.time ht).1; linarith only [ht.1,hU]
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr
    (Real.sqrt_nonneg _)
  have hv := (Q.spatial R.hs ht.1 htU
    (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).2.2.1.continuous
  obtain ⟨χ,ζ,hχ,hζ,hEq,hζ₀,hχS,hζS,hId,hGrad⟩ :=
    ambient_localization_of_round_band hv (mul_lt_mul_of_pos_right hc' R.hs) (mul_lt_mul_of_pos_right hC'' R.hs)
      hχ₀ (fun x hx hOut ↦ by by_contra hnz; exact hOut ((hχ₀R x hx).2.1 hnz))
  let V x := scalePrimitive Q.scale t x/s
  let dH x := deriv f (V x) • (s⁻¹ • scalePrimitiveGradient Q.scale t x)
  let m x := (t⁻¹*χ x^2+2*‖gradS χ x‖^2)*‖F.val x‖^2+2*χ x^2*rankThreeGradientSq F.val x
  let e x := t⁻¹*‖F.val x‖^2+rankThreeGradientSq F.val x
  have hCen' := common_central_ceiling R.hs ht.1 hC (R.time ht).2
  have hCen := (mul_le_mul_of_nonneg_right (hOrd.trans hbC.le) R.hs.le).trans hCen'
  have hEqA : (∫ x,‖F.val x‖^2*‖dH x‖^2 ∂round n) =
      ∫ x,χ x^2*‖F.val x‖^2*‖dH x‖^2 ∂round n := by
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    by_cases hS : x ∈ centralBand (a/4) (96*b) s Q.scale t
    · have h1 : χ x = 1 := (hEq x hx).trans ((hχ₀R x hx).1 hS)
      rw [h1,one_pow,one_mul]
    · have hz := (actual_common_primitive_cutoff_support Q R.hs ht.1 (R.time ht).1 ha hab hCen hf hSupp hx hS).2
      have hDz : dH x = 0 := by unfold dH V; rw [hz,zero_smul]
      rw [hDz,norm_zero,zero_pow two_ne_zero,mul_zero,mul_zero]
  have hCont : Continuous m :=
    ((((hχ.continuous.pow 2).const_mul _).add
      (((contDiff_gradS hχ).continuous.norm.pow 2).const_mul _)).mul ((smoothRankThree F).continuous.norm.pow 2)).add
      ((((hχ.continuous.pow 2).const_mul _).mul (rankThreeGradientSq_continuous (smoothRankThree F))))
  have hMi : Integrable m (round n) := round_integrable_of_continuous hCont
  have hEi : Integrable e (round n) := round_integrable_of_continuous
    ((((smoothRankThree F).continuous.norm.pow 2).const_mul _).add (rankThreeGradientSq_continuous (smoothRankThree F)))
  have hUp : (∫ x,m x ∂round n) ≤ (2+G)*(∫ x,e x ∂round n) := by
    rw [← integral_const_mul]
    refine integral_mono_ae hMi (hEi.const_mul _) ?_
    filter_upwards [round_support n] with x hx
    have hχB : χ x ∈ Icc 0 1 := by rw [hEq x hx]; exact hχ₀B x
    have hχsq : χ x^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hχB.1 hχB.2 2
    have hχG : 14*‖gradS χ x‖^2 ≤ G/t := by
      rw [gradS_congr_round hn hχ hχ₀ hEq hx]
      exact (le_add_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg _))).trans ((hχ₀R x hx).2.2)
    have hχA : t⁻¹*χ x^2+2*‖gradS χ x‖^2 ≤ (2+G)*t⁻¹ := by
      have hSq := mul_le_mul_of_nonneg_left hχsq (inv_nonneg.mpr ht.1.le)
      have hG₁ : 0 ≤ G/t := div_nonneg hG ht.1.le
      have hRi : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.1.le
      have hS := sq_nonneg ‖gradS χ x‖
      rw [div_eq_mul_inv] at hχG hG₁
      nlinarith only [hSq,hχG,hG₁,hRi,hS]
    have hF₁ : 0 ≤ rankThreeGradientSq F.val x := by unfold rankThreeGradientSq; positivity
    have hχC : 2*χ x^2 ≤ 2+G := by linarith only [hG,hχsq]
    have hSum := add_le_add (mul_le_mul_of_nonneg_right hχA (sq_nonneg ‖F.val x‖))
      (mul_le_mul_of_nonneg_right hχC hF₁)
    exact hSum.trans_eq (by unfold e; ring)
  have hEst := actual_common_central_rankThree_cutoff_multiplier Q R.hs R.hc R.hcc ht.1
    (R.time ht).1 (R.time ht).2 hf hDeriv hχ hχS (smoothRankThree F) hFT
  have hK : 0 ≤ B^2*(8*C*K+408*C^2) := by unfold K; positivity
  change (∫ x,‖F.val x‖^2*‖dH x‖^2 ∂round n) ≤ M*‖rankThreeSobolevJet n t F‖^2
  rw [hEqA]
  have hK₁ : 0 ≤ 2+G := by positivity
  exact hEst.trans ((mul_le_mul_of_nonneg_left
    (hUp.trans (mul_le_mul_of_nonneg_left (rankThree_covariant_energy_le_jet hn ht.1 ht₁ F hFT) hK₁)) hK).trans_eq
      (by unfold M; ring))

theorem actual_common_primitive_cutoff_global_multiplier {c C a b B : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b) (hca : c < a/4) (hbC : 96*b < C)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hSupp : ∀ r ∉ Icc a b, f r = 0)
    (hDeriv : ∀ r, |deriv f r| ≤ B) :
    ∃ M ≥ 0, ∀ (Q : CommonPhysicalSources hn p h s ι) {T t : ℝ},
      Transport.Range Q c C T → t ∈ Ioc 0 T → t ≤ 1 →
      ∀ F : SmoothRankThreeFields n, TangentRankThree F.val →
      let V x := scalePrimitive Q.scale t x/s
      let dH x := deriv f (V x) • (s⁻¹ • scalePrimitiveGradient Q.scale t x)
      (∫ x,‖F.val x‖^2*‖dH x‖^2 ∂round n) ≤ M*‖rankThreeSobolevJet n t F‖^2 := by
  obtain ⟨M,hM,hBound⟩ := actual_common_primitive_cutoff_global_multiplier_uniform
    hc ha hab hca hbC hf hSupp hDeriv
  exact ⟨M,hM,fun Q _ _ R ht ht₁ F hFT ↦ hBound Q R ht ht₁ F hFT⟩

end YauGap.Geometry
