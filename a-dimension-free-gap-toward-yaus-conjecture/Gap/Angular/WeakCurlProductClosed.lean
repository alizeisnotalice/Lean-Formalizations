module

public import Gap.Angular.WeakTensorScalarMul
public import Gap.Angular.WeakWedgePairConvergence

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Endpoint YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ}

def smoothTensorCurlToLp (W : SmoothSymTangentTensorFields n) : Lp (RankThree n) 2 (round n) :=
  (memLp_roundSupport (round_support n) (roundCurlRankThree_contDiff (smoothSymTangent W).1).continuous).toLp
    (roundCurlRankThree W.val)

theorem smoothTensorCurlToLp_ae (W : SmoothSymTangentTensorFields n) :
    smoothTensorCurlToLp W =ᵐ[round n] roundCurlRankThree W.val := MemLp.coeFn_toLp _

/-- Distributional product rule for the true curl graph. The strong L²
limit of both tensor and curl permits a weak bounded H¹ multiplier.
The resulting wedge term is tested in L¹ against smooth tensors. -/
theorem weak_round_curl_product_closed (hn : 0 < n)
    (W : smoothTensorLTwoSpace n) {Z : Amb n → End n}
    (hZ : (W : Lp (TensorCoordinates n) 2 (round n)) =ᵐ[round n] fun x ↦ tensorCoordinates (Z x))
    (c : Lp (RankThree n) 2 (round n)) (Wj : ℕ → SmoothSymTangentTensorFields n)
    (hWj : Tendsto (fun j ↦ smoothSymTangentToLp (Wj j)) atTop (𝓝 (W : Lp (TensorCoordinates n) 2 (round n))))
    (hCj : Tendsto (fun j ↦ smoothTensorCurlToLp (Wj j)) atTop (𝓝 c))
    {f : Amb n → ℝ} {df : Amb n → Amb n} (hf : VolumeHOne f df)
    {B : ℝ} (hB : 0 ≤ B) (hfb : ∀ᵐ x ∂round n, |f x| ≤ B) :
    ∃ N : smoothTensorLTwoSpace n,
      (N : Lp (TensorCoordinates n) 2 (round n)) =ᵐ[round n] (fun x ↦ f x • tensorCoordinates (Z x)) ∧
      ∀ F : Amb n → RankThree n, ∀ hF : ContDiff ℝ ∞ F,
        curlAgainstSmooth hn hF N =
          ∫ x, f x*⟪F x,c x⟫_ℝ+⟪F x,wedgeRankThree (df x) (Z x)⟫_ℝ ∂round n := by
  let μ := round n
  obtain ⟨N,hN⟩ := weakTensorScalarMul_exists W hf hB hfb
  have hNZ : (N : Lp (TensorCoordinates n) 2 μ) =ᵐ[μ] fun x ↦ f x • tensorCoordinates (Z x) := by
    filter_upwards [hN,hZ] with x hx hy
    change (N : Lp (TensorCoordinates n) 2 μ) x = _
    rw [hx,hy]
  refine ⟨N,hNZ,?_⟩
  choose N_j hNj hCurl using fun j ↦ weak_round_curl_sobolev_product hn (Wj j) hf
  let A x := f x • ContinuousLinearMap.id ℝ (TensorCoordinates n)
  have hAm : AEStronglyMeasurable A μ := hf.1.aestronglyMeasurable.smul aestronglyMeasurable_const
  have hAb : ∀ᵐ x ∂μ, ‖A x‖ ≤ B := hfb.mono fun x hx ↦ by
    simp only [A,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)).trans
      ((mul_one _).le.trans hx)
  let L := lpFiber A hAm B hAb
  have hLN : L W = (N : Lp (TensorCoordinates n) 2 μ) := by
    apply Lp.ext
    filter_upwards [lpFiber_ae A hAm B hAb W,hN] with x hx hy
    exact hx.trans hy.symm
  have hLNj (j : ℕ) : L (smoothSymTangentToLp (Wj j)) = (N_j j : Lp (TensorCoordinates n) 2 μ) := by
    apply Lp.ext
    filter_upwards [lpFiber_ae A hAm B hAb (smoothSymTangentToLp (Wj j)),
      smoothSymTangentToLp_ae (Wj j),hNj j] with x hx hy hz
    change L (smoothSymTangentToLp (Wj j)) x = _
    rw [hx,show smoothSymTangentToLp (Wj j) x=tensorCoordinates ((Wj j).val x) from hy,hz]
    rfl
  have hNL : Tendsto N_j atTop (𝓝 N) := by
    apply tendsto_subtype_rng.mpr
    have he := (L.continuous.continuousAt.tendsto.comp hWj).congr hLNj
    rwa [hLN] at he
  intro F hF
  let Q x := wedgeSecondTest (df x) (F x)
  have hQL : MemLp Q 2 μ := wedgeSecondTest_memLp hf.2.1 hF.continuous
  let q := hQL.toLp Q
  have hFV : MemLp F 2 μ := memLp_roundSupport (round_support n) hF.continuous
  have hFL := memLp_round_bdd_smul hf.1.aestronglyMeasurable hFV hfb
  let fF x := f x • F x
  let p := hFL.toLp fF
  have hWeak := (curlAgainstSmooth hn hF).continuous.continuousAt.tendsto.comp hNL
  have hStrong₁ := (tendsto_const_nhds (x := p)).inner (𝕜 := ℝ) hCj
  have hStrong₂ := hWj.inner (𝕜 := ℝ) (tendsto_const_nhds (x := q))
  have hRep {z : Amb n → End n} {V : Lp (TensorCoordinates n) 2 μ}
      (hv : V =ᵐ[μ] fun x ↦ tensorCoordinates (z x)) {D : Lp (RankThree n) 2 μ}
      {d : Amb n → RankThree n} (hd : D =ᵐ[μ] d) :
      ⟪p,D⟫_ℝ+⟪V,q⟫_ℝ =
        ∫ x, f x*⟪F x,d x⟫_ℝ+⟪F x,wedgeRankThree (df x) (z x)⟫_ℝ ∂μ := by
    rw [L2.inner_def,L2.inner_def,← integral_add (L2.integrable_inner p D) (L2.integrable_inner V q)]
    apply integral_congr_ae
    filter_upwards [hv,hd,hFL.coeFn_toLp,hQL.coeFn_toLp] with x hx hy hp hq
    rw [hx,hy,show p x=fF x from hp,show q x=Q x from hq,real_inner_smul_left,wedgeSecondTest_pair]
  have hInv (j : ℕ) : ⟪p,smoothTensorCurlToLp (Wj j)⟫_ℝ+⟪smoothSymTangentToLp (Wj j),q⟫_ℝ =
      curlAgainstSmooth hn hF (N_j j) := by
    rw [hRep (smoothSymTangentToLp_ae (Wj j)) (smoothTensorCurlToLp_ae (Wj j)),hCurl j F hF]
    simp only [wedgeTestVector_pair,μ]
  rw [← tendsto_nhds_unique ((hStrong₁.add hStrong₂).congr hInv) hWeak,hRep hZ (EventuallyEq.rfl)]

end YauGap.Geometry
