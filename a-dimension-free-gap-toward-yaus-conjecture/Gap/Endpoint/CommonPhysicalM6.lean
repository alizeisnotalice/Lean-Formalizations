module

public import Gap.Endpoint.CommonPhysicalOrderSum
public import Gap.Endpoint.CommonPhysicalOrderForm
public import Gap.Endpoint.CommonOrderHorizon
public import Gap.Geometry.ActualCommonM6Uniform

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Moving Selection Geometry
open scoped NNReal ENNReal Topology ContDiff InnerProductSpace

set_option maxHeartbeats 3500000 in
/-- A single sequence of coefficients and a horizon at each retained
order gives the actual summed intrinsic gradient bound of (P:9)/(M:6).
The choices are made before the stress laws, smooth responses, finite
label lists, or numbers of obstacles occur. -/
theorem actual_common_order_gradient (L : NNReal) (hL : LipschitzWith L dyadicAmplitudeCutoff)
    {c C : ℝ} (hc : 0 < c) (hcc : c ≤ C) :
    ∃ (cJ T : ℕ → ℝ) (P : ℝ) (hcJ : ∀ j, 0 < cJ j ∧ cJ j ≤ 1),
      0 < P ∧ Tendsto T atTop (𝓝 0) ∧ (∀ J, 0 < T J) ∧
      ∀ {n : ℕ} (hn : 0 < n) (_hn₂ : 2 ≤ n) {ρ : Amb n → ℝ} {A : Amb n → End n}
        {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ} (hs : 0 < s)
        {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a)
        (_hForm : (graphClipNorm p pair s (smoothGraphMap n ⟨a,ha⟩))^2 ≤ 4)
        (O : CommonOrderObstacleFamily hn p pair hs ha L) (J : ℕ) (I : Finset ℕ)
        (hq : ∀ i ∈ I, ∃ z ∈ commonOrderIndices J i O.N, weightedH2Value p (O.source z).q ≠ 0),
        let X (i : { i // i ∈ I }) := (O.physicalSources J i.1 cJ (fun j => (hcJ j).1) (hq i.1 i.2)).pruneZero
        (∑ i ∈ I.attach, ENNReal.ofReal (amplitudeLevel i.1)^2*
          (∫⁻ t,∫⁻ x in centralBand c C s (X i).scale t,
            ENNReal.ofReal (commonNormalizedScaleStressEnergy (X i) t x) ∂(X i).law ∂logTime (T J)))
              ≤ ENNReal.ofReal P := by
  obtain ⟨D,B₀,hB₀,hD,hGrad⟩ := actual_common_M6_gradient_uniform_shapes.{0} hc hcc (by norm_num : (0:ℝ)≤2)
  obtain ⟨cJ,hcJ,hWeight,hCost⟩ := common_physical_order_coefficients L D hD
  let ε j := (coefficientOrderParameters L j).ε
  obtain ⟨T,hT,hH⟩ := common_order_horizon ε (fun j => (coefficientOrderParameters L j).ε_pos) (C := C) hc
  refine ⟨cJ,T,B₀*72,hcJ,by positivity,hT,fun J => (hH J).1,?_⟩
  intro n hn hn₂ ρ A p pair s hs a ha hForm O J I hq X
  let K j l := commonOrderPhysicalCost (hn := hn) (p := p) (pair := pair) hs ha j l
  let d j := D (coefficientOrderParameters L j).ε (coefficientOrderParameters L j).θ (baseMaskPointwiseBound j)
  let V := Finset.Icc 2 J
  let K₀ i := 2*(∑ j ∈ V,cJ j*d j*(∑ l ∈ Finset.Ico i (O.N j),K j l))+
    (2*(∑ j ∈ V,Real.sqrt (cJ j)*d j*(∑ l ∈ Finset.Ico i (O.N j),Real.sqrt (K j l))))^2
  have hK (j l : ℕ) : 0 ≤ K j l := common_order_physical_cost_nonneg hs ha j l
  have hK₀ (i : ℕ) : 0 ≤ K₀ i := add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hcJ j).1.le (hD _ _ _)) (Finset.sum_nonneg fun l _ => hK j l))) (sq_nonneg _)
  have hKSum : (∑ i ∈ I,(amplitudeLevel i)^2*K₀ i) ≤ 72 :=
    hCost V I O.N K hK (fun j hj U => common_order_physical_cost_sum hs ha hForm hL
      (by have := (Finset.mem_Icc.mp hj).1; omega) U)
  obtain ⟨hT₀,_,hT₁,hU,hCut,hSmall,hShort,hSmall₂,hN,hLog,_⟩ := hH J
  have hOne (i : {i // i ∈ I}) :
      (∫⁻ t,∫⁻ x in centralBand c C s (X i).scale t,
        ENNReal.ofReal (commonNormalizedScaleStressEnergy (X i) t x) ∂(X i).law ∂logTime (T J)) ≤
        ENNReal.ofReal (B₀*K₀ i.1) := by
    let Q := O.physicalSources J i.1 cJ (fun j => (hcJ j).1) (hq i.1 i.2)
    have hRange : Transport.Range (X i) (c/1536) (1536*C) (T J) := by
      refine ⟨hs,by positivity,by linarith only [hc,hcc],hT₀,?_,hSmall⟩
      exact hU
    have hMem (z : ℕ × (ℕ × Bool)) (hz : z ∈ (X i).indices) :
        0 < z.1 ∧ z.2.1 < O.N z.1 := by
      have h := mem_commonOrderIndices.mp (((Q.mem_pruneZero z).mp hz).1)
      exact ⟨by have := (Finset.mem_Icc.mp h.1).1; omega,(Finset.mem_Ico.mp h.2).2⟩
    have hBud z hz := O.source_form (hMem z hz).1 (hMem z hz).2 z.2.2
    have hQ (z : ℕ × (ℕ × Bool)) (hz : z ∈ (X i).indices) :
        weightedH2Value p ((X i).component z).q ≠ 0 := ((Q.mem_pruneZero z).mp hz).2
    obtain ⟨hK₁,hK₂⟩ := O.physical_tail_budget J i.1 cJ (fun j => (hcJ j).1) (hq i.1 i.2) D hD
    exact hGrad hn hn₂ (X i) hRange (fun z _ => (hcJ z.1).2)
      (fun z _ => ((O.source_shape z).1).symm ▸ (coefficientOrderParameters L z.1).ε_le)
      (fun z _ => ((O.source_shape z).2.1).symm ▸ (coefficientOrderParameters L z.1).θ_pos)
      hQ (fun z hz => O.source_X_bound (hMem z hz).1 (hMem z hz).2 z.2.2)
      (commonOrderSignedPredecessor hn p pair hs ha) (fun z hz => (hBud z hz).1)
      (fun z => K z.1 z.2.1) (fun z hz => (hBud z hz).2.1) (fun z hz => (hBud z hz).2.2.1)
      (fun z hz => (hBud z hz).2.2.2.1) (fun z hz => (hBud z hz).2.2.2.2)
      hT₁ hCut hShort hSmall₂ hN hLog
      (O.physical_weight_bound J i.1 cJ (fun j => (hcJ j).1) (hq i.1 i.2) (hWeight V))
      (K₀ i.1) hK₁ hK₂
  apply le_trans (b := ∑ i ∈ I.attach, ENNReal.ofReal (amplitudeLevel i.1)^2 *
    ENNReal.ofReal (B₀*K₀ i.1))
  · exact Finset.sum_le_sum fun i _ => mul_le_mul' le_rfl (hOne i)
  have he (i : {i // i ∈ I}) :
      ENNReal.ofReal (amplitudeLevel i.1)^2*ENNReal.ofReal (B₀*K₀ i.1) =
        ENNReal.ofReal (B₀*((amplitudeLevel i.1)^2*K₀ i.1)) := by
    rw [← ENNReal.ofReal_pow (amplitudeLevel_pos _).le,← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  simp_rw [he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hB₀.le (mul_nonneg (sq_nonneg _) (hK₀ i.1))),
    ← Finset.mul_sum]
  have hh := Finset.sum_attach I (fun i : ℕ => (amplitudeLevel i)^2*K₀ i)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hh.le.trans hKSum) hB₀.le)

end YauGap.Endpoint
