module

public import Gap.Geometry.CurlJetFunctional
public import Gap.Geometry.WeakLocalTensorSum

/-! # The two actual local tensor (L²) costs from the three M.15 source costs -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Recovery YauGap.Transfer
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

set_option maxHeartbeats 850000 in
theorem local_tensor_mass_m18_of_source_costs (hn : 0 < n) (hρ : SmoothPair ρ A)
    {ν : Measure ℝ} {g : ℝ → Amb n → ℝ} (hg : ∀ r, ContDiff ℝ ∞ (g r))
    {s : ℝ} (hs : 0 < s) {l : ℝ → ℝ} (hl : ∀ r, 0 < l r) {B : ℝ} (hB : 0 ≤ B) :
    let Z r := localHeatCorrectedTensor hn hρ (hg r) hs (hl r)
    let F r := localCurlPrimitive hn (l r) (normalChargeTensor ρ A (g r))
    let R r := localCurrentPrimitive hn (l r) (chargeGradientSource ρ A (g r))
    let K r := localCurvaturePrimitive hn (l r) (normalChargeTensor ρ A (g r))
    AEStronglyMeasurable (fun r => ∫ x, hsSq (Z r x) ∂round n) ν →
    Integrable (fun r => localSourceEnergy (F r) (R r) (K r)) ν →
    (∫ r, localSourceEnergy (F r) (R r) (K r) ∂ν) ≤ B →
    (∀ J : Amb n → WithLp 2 (RankThree n × RankThreeLieJetSpace n),
      StronglyMeasurable J → Integrable (fun x => ‖J x‖^2) (round n) →
      Integrable (fun r => ∫ x, ⟪rankThreeFullJet (F r) x,J x⟫_ℝ ∂round n) ν ∧
      |∫ r, ∫ x, ⟪rankThreeFullJet (F r) x,J x⟫_ℝ ∂round n ∂ν| ≤
        Real.sqrt B*Real.sqrt (∫ x, ‖J x‖^2 ∂round n)) →
    (∀ W : SmoothSymTangentTensorFields n,
      Integrable (fun r => roundVectorPair n (R r) (divTensor W.val)) ν ∧
      |∫ r, roundVectorPair n (R r) (divTensor W.val) ∂ν| ≤
        Real.sqrt B*Real.sqrt (∫ x, hsSq (W.val x) ∂round n)) →
    (∀ W : SmoothSymTangentTensorFields n,
      Integrable (fun r => roundTensorPair n (K r) W.val) ν ∧
      |∫ r, roundTensorPair n (K r) W.val ∂ν| ≤
        Real.sqrt B*Real.sqrt (∫ x, hsSq (W.val x) ∂round n)) →
    ∃ Zsum : Lp (TensorCoordinates n) 2 (round n),
      (∫ r, ∫ x, hsSq (Z r x) ∂round n ∂ν) + ‖Zsum‖^2 ≤ 17*B ∧
      ∀ W : SmoothSymTangentTensorFields n,
        ⟪Zsum,smoothSymTangentToLp W⟫_ℝ = ∫ r, roundTensorPair n (Z r) W.val ∂ν := by
  let Z r := localHeatCorrectedTensor hn hρ (hg r) hs (hl r)
  let F r := localCurlPrimitive hn (l r) (normalChargeTensor ρ A (g r))
  let R r := localCurrentPrimitive hn (l r) (chargeGradientSource ρ A (g r))
  let K r := localCurvaturePrimitive hn (l r) (normalChargeTensor ρ A (g r))
  change AEStronglyMeasurable (fun r => ∫ x, hsSq (Z r x) ∂round n) ν → _
  intro hZmeas hI hCost hWeakF hWeakR hWeakK
  let E r := localSourceEnergy (F r) (R r) (K r)
  let M r := ∫ x, hsSq (Z r x) ∂round n
  have hM₀ (r : ℝ) : 0 ≤ M r := integral_nonneg fun _ => sq_nonneg _
  have hPt (r : ℝ) : M r ≤ 4*E r := localHeatCorrectedTensor_mass hn hρ (hg r) hs (hl r)
  have hM : Integrable M ν := (hI.const_mul 4).mono' hZmeas
    (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (hM₀ r)]; exact hPt r)
  have hFirst : (∫ r,M r ∂ν) ≤ 4*B := by
    have hi := integral_mono hM (hI.const_mul 4) hPt
    rw [integral_const_mul] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left hCost (by norm_num))
  have hZD (r : ℝ) : Continuous (Z r) := (localHeatCorrectedTensor_geometry hn hρ (hg r) hs (hl r)).1.continuous
  have hFD (r : ℝ) : ContDiff ℝ ∞ (F r) :=
    localCurlPrimitive_smooth hn (hl r).le (normalChargeTensor_smooth hρ (hg r))
  have hEq (r : ℝ) := localHeatCorrectedTensor_primitive_pairing hn hρ (hg r) hs (hl r)
  have hPair (W : SmoothSymTangentTensorFields n) :
      Integrable (fun r => roundTensorPair n (Z r) W.val) ν ∧
      |∫ r, roundTensorPair n (Z r) W.val ∂ν| ≤ (7/2)*Real.sqrt B*
        Real.sqrt (∫ x, hsSq (W.val x) ∂round n) := by
    rcases smoothSymTangent W with ⟨hW,hT,hS⟩
    obtain ⟨J,hJ,hJW⟩ := round_curl_fixed_valueJet_test hn hW hT hS
    let D := Real.sqrt (∫ x, hsSq (W.val x) ∂round n)
    let f r := roundRankThreePair n (F r) (roundCurlRankThree W.val)
    let y r := roundVectorPair n (R r) (divTensor W.val)
    let k r := roundTensorPair n (K r) W.val
    have hJ₂ : Integrable (fun x => ‖J x‖^2) (round n) :=
      (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable J).norm).mp (Lp.memLp J).norm
    have hWeak : Integrable (fun r => ∫ x, ⟪rankThreeFullJet (F r) x,J x⟫_ℝ ∂round n) ν ∧
        |∫ r, ∫ x, ⟪rankThreeFullJet (F r) x,J x⟫_ℝ ∂round n ∂ν| ≤
          Real.sqrt B*Real.sqrt (∫ x,‖J x‖^2 ∂round n) := hWeakF J (Lp.stronglyMeasurable J) hJ₂
    have he (r : ℝ) : (∫ x, ⟪rankThreeFullJet (F r) x,J x⟫_ℝ ∂round n) = f r :=
      hJW (F r) (hFD r)
    have hWeak' : Integrable f ν ∧
        |∫ r,f r ∂ν| ≤ Real.sqrt B*Real.sqrt (∫ x,‖J x‖^2 ∂round n) := by
      simpa only [he] using hWeak
    rw [← hilbert_Lp_normSq J,Real.sqrt_sq (norm_nonneg J)] at hWeak'
    clear hWeak
    have hf : Integrable f ν := hWeak'.1
    have hy : Integrable y ν := (hWeakR W).1
    have hk : Integrable k ν := (hWeakK W).1
    have hF' : |∫ r,f r ∂ν| ≤ Real.sqrt B*(3*D) :=
      hWeak'.2.trans (mul_le_mul_of_nonneg_left hJ (Real.sqrt_nonneg B))
    have hY' : |∫ r,y r ∂ν| ≤ Real.sqrt B*D := (hWeakR W).2
    have hK' : |∫ r,k r ∂ν| ≤ Real.sqrt B*D := (hWeakK W).2
    have hZ' (r : ℝ) : roundTensorPair n (Z r) W.val = (1/2)*f r-y r+k r :=
      hEq r W.val hW hT hS
    simp_rw [hZ']
    have hfy : Integrable (fun r => (1/2)*f r-y r) ν := (hf.const_mul _).sub hy
    refine ⟨hfy.add hk,?_⟩
    rw [integral_add hfy hk,integral_sub (hf.const_mul _) hy,integral_const_mul]
    calc
      _ ≤ |(1/2)*(∫ r,f r ∂ν)-(∫ r,y r ∂ν)|+|∫ r,k r ∂ν| := abs_add_le _ _
      _ ≤ ((1/2)*|∫ r,f r ∂ν|+|∫ r,y r ∂ν|)+|∫ r,k r ∂ν| := by
        have ht := add_le_add_right
          (abs_sub ((1/2 : ℝ)*(∫ r,f r ∂ν)) (∫ r,y r ∂ν)) (|∫ r,k r ∂ν|)
        rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)] at ht
        linarith only [ht]
      _ ≤ ((1/2)*(Real.sqrt B*(3*D))+Real.sqrt B*D)+Real.sqrt B*D :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hF' (by norm_num)) hY') hK'
      _ = _ := by change _ = (7/2)*Real.sqrt B*D; ring
  obtain ⟨Zsum,hNorm,hEqSum⟩ := weak_time_tensor_sum_exists hn hZD (fun W => (hPair W).1)
    (by positivity : 0 ≤ (7/2)*Real.sqrt B) (fun W => (hPair W).2)
  refine ⟨Zsum,?_,hEqSum⟩
  change (∫ r,M r ∂ν)+‖Zsum‖^2 ≤ 17*B
  have hz := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  rw [mul_pow,Real.sq_sqrt hB] at hz
  nlinarith only [hFirst,hz,hB]

end YauGap.Geometry
