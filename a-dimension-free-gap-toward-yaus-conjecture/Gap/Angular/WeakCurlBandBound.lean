module

public import Gap.Angular.WeakCurlLocalization

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Endpoint YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ}

private theorem wedgeSecondTest_mul_eq_zero (d : Amb n) (F : RankThree n) {χ : ℝ}
    (hχ : χ • d = 0) : wedgeSecondTest d (χ • F) = 0 := by
  by_cases h : χ = 0
  · simp [wedgeSecondTest,h]
  · have hd : d = 0 := (smul_eq_zero.mp hχ).resolve_left h
    simp only [hd,wedgeSecondTest]
    change (∑ ij : Fin (n+2) × Fin (n+2),
      ⟪χ • F,wedgeTensorFirstLinear _ 0⟫_ℝ • (EuclideanSpace.basisFun _ ℝ) ij) = _
    simp only [map_zero,inner_zero_right,zero_smul,Finset.sum_const_zero]

/-- Restricting the tensor input by a cutoff equal to one on the test's
support does not change the distributional curl pairing. -/
theorem curlAgainstSmooth_local_eq (hn : 0 < n) {χ ζ : Amb n → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hζ : ContDiff ℝ ∞ ζ)
    (hVal : ∀ x, ζ x*χ x=χ x)
    (hGrad : ∀ x, ‖x‖ = Real.sqrt n → χ x • gradS ζ x = 0)
    {F : Amb n → RankThree n} (hF : ContDiff ℝ ∞ F) (K : smoothTensorLTwoSpace n) :
    curlAgainstSmooth hn (hχ.smul hF) K =
      curlAgainstSmooth hn (hχ.smul hF) (tensorSmoothCut hζ K) := by
  rw [curlAgainstSmooth_cutoff hn hζ (hχ.smul hF)]
  have hF' : (fun x ↦ ζ x • (χ x • F x)) = fun x ↦ χ x • F x := by
    funext x
    rw [smul_smul,hVal]
  have hPair : (∫ x, ⟪(K : Lp (TensorCoordinates n) 2 (round n)) x,
      wedgeSecondTest (gradS ζ x) ((χ • F) x)⟫_ℝ ∂round n) = 0 := by
    rw [← integral_zero (μ := round n) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    change ⟪(K : Lp (TensorCoordinates n) 2 (round n)) x,
      wedgeSecondTest (gradS ζ x) (χ x • F x)⟫_ℝ = 0
    rw [wedgeSecondTest_mul_eq_zero (gradS ζ x) (F x) (hGrad x hx),inner_zero_right]
  rw [hPair,add_zero]
  have hCongr {g₁ g₂ : Amb n → RankThree n} (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂)
      (he : g₁ = g₂) : curlAgainstSmooth hn hg₁ = curlAgainstSmooth hn hg₂ := by
    subst g₂
    rfl
  rw [hCongr (hχ.smul hF) (hζ.smul (hχ.smul hF)) hF'.symm]

/-- The first distributional term in (W14), restricted to the enlarged
band via two compatible cutoffs, costs the local squared Hilbert norm. -/
theorem weak_curl_local_band_bound (hn : 0 < n) {t G D : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (hG : 0 ≤ G) (hD : 0 ≤ D) (S : Set (Amb n))
    {χ ζ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hζ : ContDiff ℝ ∞ ζ)
    (hχ₀ : ∀ x, ‖x‖ = Real.sqrt n → |χ x| ≤ 1)
    (hχ₁ : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS χ x‖ ≤ G)
    (hζ₀ : ∀ x, ‖x‖ = Real.sqrt n → |ζ x| ≤ 1)
    (hζS : ∀ x, x ∉ S → ζ x = 0)
    (hVal : ∀ x, ζ x*χ x=χ x)
    (hGrad : ∀ x, ‖x‖ = Real.sqrt n → χ x • gradS ζ x = 0)
    (F : SmoothRankThreeFields n) (Z K : smoothTensorLTwoSpace n)
    {ξ : Amb n → ℝ} (hξ : ∀ᵐ x ∂round n, |ξ x| ≤ D)
    (hK : (K : Lp (TensorCoordinates n) 2 (round n)) =ᵐ[round n]
      fun x ↦ ξ x • (Z : Lp (TensorCoordinates n) 2 (round n)) x) :
    |curlAgainstSmooth hn (hχ.smul (smoothRankThree F)) K| ≤
      3*(1+G*Real.sqrt t)*D*Real.sqrt (∫ x in S, ‖(Z : Lp (TensorCoordinates n) 2 (round n)) x‖^2 ∂round n) *
        ‖rankThreeSobolevJet n t F‖ := by
  let μ := round n
  let T := tensorSmoothCut hζ K
  let hF := smoothRankThree F
  let U := rankThreeSmoothMul hχ F
  let B := ∫ x in S, ‖(Z : Lp (TensorCoordinates n) 2 μ) x‖^2 ∂μ
  have hTB : ‖T‖ ≤ D*Real.sqrt B := by
    have hT (x : Amb n) : 0 ≤ ‖(Z : Lp (TensorCoordinates n) 2 μ) x‖^2 := sq_nonneg _
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD (Real.sqrt_nonneg _))).mp
    change ‖(T : Lp (TensorCoordinates n) 2 μ)‖^2 ≤ (D*Real.sqrt B)^2
    rw [hilbert_Lp_normSq,mul_pow,Real.sq_sqrt (integral_nonneg hT),← integral_const_mul]
    have hTa : (T : Lp (TensorCoordinates n) 2 μ) =ᵐ[μ] fun x ↦
        ζ x • (K : Lp (TensorCoordinates n) 2 μ) x := tensorSmoothCutLp_ae hζ _
    have hTa' : (fun x ↦ ‖(T : Lp (TensorCoordinates n) 2 μ) x‖^2) =ᵐ[μ]
        fun x ↦ ‖ζ x • (K : Lp (TensorCoordinates n) 2 μ) x‖^2 :=
      hTa.mono fun x hx ↦ congrArg (fun v : TensorCoordinates n ↦ ‖v‖^2) hx
    have he := integral_congr_ae hTa' 
    rw [he,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (fun x hx ↦ by simp [hζS x hx])]
    have hTi : Integrable (fun x ↦ ‖(T : Lp (TensorCoordinates n) 2 μ) x‖^2) μ :=
      (Lp.memLp (T : Lp (TensorCoordinates n) 2 μ)).integrable_norm_pow (by norm_num)
    have hAi : Integrable (fun x ↦ ‖ζ x • (K : Lp (TensorCoordinates n) 2 μ) x‖^2) μ :=
      hTi.congr hTa' 
    have hZi : Integrable (fun x ↦ ‖(Z : Lp (TensorCoordinates n) 2 μ) x‖^2) μ :=
      (Lp.memLp (Z : Lp (TensorCoordinates n) 2 μ)).integrable_norm_pow (by norm_num)
    apply integral_mono_ae hAi.restrict (hZi.const_mul _).restrict
    filter_upwards [ae_restrict_of_ae (s := S) hK,ae_restrict_of_ae (s := S) hξ,
      ae_restrict_of_ae (s := S) (round_support n)] with x hx hy hr
    rw [hx,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
    change (ζ x)^2*((ξ x)^2*‖(Z : Lp (TensorCoordinates n) 2 μ) x‖^2) ≤ _
    have hζx : (ζ x)^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using (pow_le_pow_left₀ (abs_nonneg _) (hζ₀ x hr) 2)
    have hξx : (ξ x)^2 ≤ D^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
    exact (mul_le_of_le_one_left (by positivity) hζx).trans
      (mul_le_mul_of_nonneg_right hξx (sq_nonneg _))
  rw [curlAgainstSmooth_local_eq hn hχ hζ hVal hGrad hF K]
  have hn₀ := curlAgainstSmooth_bound hn (hχ.smul hF) T ht ht₁
  have hC := rankThreeSmoothMul_jet_bound hn ht hχ hG hχ₀ hχ₁ F
  rw [rankThreeSobolevJet_norm ht.le U] at hC
  change _ ≤ _ at hC
  have hd := mul_le_mul (mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ) ≤ 3))
    hTB (norm_nonneg T) (by positivity : 0 ≤ 3*((1+G*Real.sqrt t)*‖rankThreeSobolevJet n t F‖))
  exact hn₀.trans (hd.trans_eq (by change _ = 3*(1+G*Real.sqrt t)*D*Real.sqrt B*_; ring))

end YauGap.Geometry
