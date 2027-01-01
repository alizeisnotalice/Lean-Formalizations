module
public import Gap.Endpoint.CommonPhysicalM18
public import Gap.Recovery.ActualRecoveryM25UniformCosts

@[expose] public noncomputable section
namespace YauGap.Endpoint
open MeasureTheory Filter Moving Selection Geometry Recovery
open scoped NNReal ENNReal Topology ContDiff InnerProductSpace

set_option maxHeartbeats 5500000 in
/-- One common weight and one horizon meet the physical gradient bound
and the corrected tensor bound simultaneously. The analytic profile and
central levels are fixed before the order coefficients, and all the
dimension, input, and test data follow those coefficients. -/
theorem actual_common_order_gradient_tensor_volume (L : NNReal) (hL : LipschitzWith L dyadicAmplitudeCutoff)
    {c ci Ci C : ℝ} (hc : 0 < c) (hci : c < ci) (hii : ci ≤ Ci) (hCi : Ci < C)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f) (hF : ∀ r, |f r| ≤ 1)
    (hSupp : ∀ r ∉ Set.Icc ci Ci, f r = 0) {Lf : ℝ} (hLf : 0 ≤ Lf) (hLd : ∀ r, |deriv f r| ≤ Lf) :
    ∃ (cJ T : ℕ → ℝ) (Pgrad Ptens Pvol : ℝ) (hcJ : ∀ j, 0 < cJ j ∧ cJ j ≤ 1),
      0 < Pgrad ∧ 0 < Ptens ∧ 0 ≤ Pvol ∧ Tendsto T atTop (𝓝 0) ∧
      (∀ J, 0<T J ∧ T J≤1 ∧ 2*T J≤commonOrderUpperTime (fun j=>(coefficientOrderParameters L j).ε) J ∧
        (1536*C)*Real.exp 1920000*(2^52:ℝ)*(T J)^48≤1 ∧
        (2/3:ℝ)*((T J)^96/(commonOrderUpperTime (fun j=>(coefficientOrderParameters L j).ε) J)^144)≤c/2) ∧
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
              ≤ ENNReal.ofReal Pgrad ∧
        (∑ i ∈ I.attach, ENNReal.ofReal (amplitudeLevel i.1)^2*
          ENNReal.ofReal (bandRoundVolumeConstant (1/8) 16*(X i).volumeBandBudget))≤ENNReal.ofReal Pvol ∧
        ∀ h ∈ Set.Ioc (0:ℝ) 1,
          ∃ tensors : ∀ i : {i // i ∈ I}, CommonOrderSquareTensorData (T := T J) (h := h) (X i) f,
            (∑ i ∈ I.attach,(amplitudeLevel i.1)^2*(tensors i).cost) ≤ s*Ptens := by
  have hcc : c ≤ C := (hci.le.trans hii).trans hCi.le
  obtain ⟨D₆,B₆,hB₆,hD₆,hGrad⟩ := actual_common_M6_gradient_uniform_shapes.{0} hc hcc (by norm_num : (0:ℝ)≤2)
  obtain ⟨D₁₈,B₁₈,hB₁₈,hD₁₈,hTensor⟩ := actual_common_square_M18_uniform_shapes.{0}
    hc hci hii hCi (by norm_num : (0:ℝ)≤2) hf hfC hF hSupp hLf hLd
  let D ε b M := D₆ ε b M + D₁₈ ε b M + recoveryVolumeShape ε b M
  have hD (ε b M : ℝ) : 0 ≤ D ε b M := add_nonneg (add_nonneg (hD₆ _ _ _) (hD₁₈ _ _ _)) (recoveryVolumeShape_nonneg _ _ _)
  obtain ⟨cJ,hcJ,hWeight,hCost⟩ := common_physical_order_coefficients L D hD
  let ε j := (coefficientOrderParameters L j).ε
  obtain ⟨T,hT,hH⟩ := common_order_horizon ε (fun j => (coefficientOrderParameters L j).ε_pos) (C := C) hc
  refine ⟨cJ,T,B₆*72,B₁₈*72,bandRoundVolumeConstant (1/8) 16*72,hcJ,
    by positivity,by positivity,mul_nonneg recovery_bandRoundVolumeConstant_nonneg (by norm_num),hT,
    fun J=>by obtain ⟨h1,_,h2,h3,_,h4,_,_,_,_,h5⟩ := hH J; exact ⟨h1,h2,h3,h4,h5⟩,?_⟩
  intro n hn hn₂ ρ A p pair s hs a ha hForm O J I hq X
  let K j l := commonOrderPhysicalCost (hn := hn) (p := p) (pair := pair) hs ha j l
  let d j := D (coefficientOrderParameters L j).ε (coefficientOrderParameters L j).θ (baseMaskPointwiseBound j)
  let V := Finset.Icc 2 J
  let K₀ i := 2*(∑ j ∈ V,cJ j*d j*(∑ l ∈ Finset.Ico i (O.N j),K j l))+
    (2*(∑ j ∈ V,Real.sqrt (cJ j)*d j*(∑ l ∈ Finset.Ico i (O.N j),Real.sqrt (K j l))))^2
  have hK (j l : ℕ) : 0 ≤ K j l := common_order_physical_cost_nonneg hs ha j l
  have hK₀ (i : ℕ) : 0 ≤ K₀ i := add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hcJ j).1.le (hD _ _ _)) (Finset.sum_nonneg fun l _ => hK j l))) (sq_nonneg _)
  have hKSum : (∑ i ∈ I.attach,(amplitudeLevel i.1)^2*K₀ i.1) ≤ 72 := by
    have hh := Finset.sum_attach I (fun i : ℕ => (amplitudeLevel i)^2*K₀ i)
    exact hh.le.trans <| hCost V I O.N K hK (fun j hj U => common_order_physical_cost_sum hs ha hForm hL
      (by have := (Finset.mem_Icc.mp hj).1; omega) U)
  obtain ⟨hT₀,_,hT₁,hU,hCut,hSmall,hShort,hSmall₂,hN,hLog,_⟩ := hH J
  have hLocal (i : {i // i ∈ I}) :
      (∫⁻ t,∫⁻ x in centralBand c C s (X i).scale t,
        ENNReal.ofReal (commonNormalizedScaleStressEnergy (X i) t x) ∂(X i).law ∂logTime (T J)) ≤
        ENNReal.ofReal (B₆*K₀ i.1) ∧
      (X i).volumeBandBudget≤K₀ i.1 ∧
      ∀ h ∈ Set.Ioc (0:ℝ) 1, ∃ Y : CommonOrderSquareTensorData (T := T J) (h := h) (X i) f,
        Y.cost ≤ B₁₈*s*K₀ i.1 := by
    let Q := O.physicalSources J i.1 cJ (fun j => (hcJ j).1) (hq i.1 i.2)
    have hRange : Transport.Range (X i) (c/1536) (1536*C) (T J) :=
      ⟨hs,by positivity,by linarith only [hc,hcc],hT₀,hU,hSmall⟩
    have hMem (z : ℕ × (ℕ × Bool)) (hz : z ∈ (X i).indices) :
        0 < z.1 ∧ z.2.1 < O.N z.1 := by
      have h := mem_commonOrderIndices.mp (((Q.mem_pruneZero z).mp hz).1)
      exact ⟨by have := (Finset.mem_Icc.mp h.1).1; omega,(Finset.mem_Ico.mp h.2).2⟩
    have hBud z hz := O.source_form (hMem z hz).1 (hMem z hz).2 z.2.2
    have hQ (z : ℕ × (ℕ × Bool)) (hz : z ∈ (X i).indices) :
        weightedH2Value p ((X i).component z).q ≠ 0 := ((Q.mem_pruneZero z).mp hz).2
    obtain ⟨hK₁,hK₂⟩ := O.physical_tail_budget J i.1 cJ (fun j => (hcJ j).1) (hq i.1 i.2) D hD
    have hUpper := O.physical_weight_bound J i.1 cJ (fun j => (hcJ j).1) (hq i.1 i.2) (hWeight V)
    have hSum (D' : ℝ → ℝ → ℝ → ℝ) (hSub : ∀ ε b M, D' ε b M ≤ D ε b M) :
        (∑ z ∈ (X i).indices,(X i).c z*
          (D' ((X i).component z).ε ((X i).component z).b ((X i).component z).M*K z.1 z.2.1)) ≤ K₀ i.1 ∧
        (∑ z ∈ (X i).indices,Real.sqrt ((X i).c z)*
          D' ((X i).component z).ε ((X i).component z).b ((X i).component z).M*
          Real.sqrt (K z.1 z.2.1)) ≤ Real.sqrt (K₀ i.1) := by
      refine ⟨(Finset.sum_le_sum fun z hz => ?_).trans hK₁,(Finset.sum_le_sum fun z _ => ?_).trans hK₂⟩
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hSub _ _ _) (hK _ _))
          ((X i).positive z hz).le
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hSub _ _ _) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)
    obtain ⟨hs₆,hr₆⟩ := hSum D₆ (fun ε b M => (le_add_of_nonneg_right (hD₁₈ ε b M)).trans (le_add_of_nonneg_right (recoveryVolumeShape_nonneg ε b M)))
    obtain ⟨hs₁₈,hr₁₈⟩ := hSum D₁₈ (fun ε b M => (le_add_of_nonneg_left (hD₆ ε b M)).trans (le_add_of_nonneg_right (recoveryVolumeShape_nonneg ε b M)))
    have hVsum : ∀ ε b M,recoveryVolumeShape ε b M≤D ε b M := fun ε b M=>
      le_add_of_nonneg_left (add_nonneg (hD₆ ε b M) (hD₁₈ ε b M))
    refine ⟨?_,?_,?_⟩
    · exact hGrad hn hn₂ (X i) hRange (fun z _ => (hcJ z.1).2)
        (fun z _ => ((O.source_shape z).1).symm ▸ (coefficientOrderParameters L z.1).ε_le)
        (fun z _ => ((O.source_shape z).2.1).symm ▸ (coefficientOrderParameters L z.1).θ_pos)
        hQ (fun z hz => O.source_X_bound (hMem z hz).1 (hMem z hz).2 z.2.2)
        (commonOrderSignedPredecessor hn p pair hs ha) (fun z hz => (hBud z hz).1)
        (fun z => K z.1 z.2.1) (fun z hz => (hBud z hz).2.1) (fun z hz => (hBud z hz).2.2.1)
        (fun z hz => (hBud z hz).2.2.2.1) (fun z hz => (hBud z hz).2.2.2.2)
        hT₁ hCut hShort hSmall₂ hN hLog hUpper (K₀ i.1) hs₆ hr₆
    · exact actual_recovery_row_volume_shape O J i.1 cJ (fun j=>(hcJ j).1) (hq i.1 i.2) D hVsum hK₁
    · intro h hh
      obtain ⟨g,Z,Zsum,hg,hZi,hZE,hZp,hZs⟩ := hTensor hn hn₂ (X i) hRange (fun z _ => (hcJ z.1).2)
        (fun z _ => ((O.source_shape z).1).symm ▸ (coefficientOrderParameters L z.1).ε_le)
        (fun z _ => ((O.source_shape z).2.1).symm ▸ (coefficientOrderParameters L z.1).θ_pos)
        hQ (fun z hz => O.source_X_bound (hMem z hz).1 (hMem z hz).2 z.2.2)
        (commonOrderSignedPredecessor hn p pair hs ha) (fun z hz => (hBud z hz).1)
        (fun z => K z.1 z.2.1) (fun z hz => (hBud z hz).2.1) (fun z hz => (hBud z hz).2.2.1)
        (fun z hz => (hBud z hz).2.2.2.1) (fun z hz => (hBud z hz).2.2.2.2)
        hT₁ hCut hShort hSmall₂ hN hLog hUpper (K₀ i.1) h hh hs₁₈ hr₁₈
      exact ⟨⟨g,Z,Zsum,hg,hZi,hZp,hZs⟩,hZE⟩
  constructor
  · apply le_trans (b := ∑ i ∈ I.attach, ENNReal.ofReal (amplitudeLevel i.1)^2 *
      ENNReal.ofReal (B₆*K₀ i.1))
    · exact Finset.sum_le_sum fun i _ => mul_le_mul' le_rfl (hLocal i).1
    have he (i : {i // i ∈ I}) :
        ENNReal.ofReal (amplitudeLevel i.1)^2*ENNReal.ofReal (B₆*K₀ i.1) =
          ENNReal.ofReal (B₆*((amplitudeLevel i.1)^2*K₀ i.1)) := by
      rw [← ENNReal.ofReal_pow (amplitudeLevel_pos _).le,← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      ring
    simp_rw [he]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hB₆.le (mul_nonneg (sq_nonneg _) (hK₀ i.1))),
      ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hKSum hB₆.le)
  · constructor
    · let V := bandRoundVolumeConstant (1/8) 16
      have hV : 0≤V := recovery_bandRoundVolumeConstant_nonneg
      apply le_trans (b:=∑ i∈I.attach,ENNReal.ofReal (amplitudeLevel i.1)^2*ENNReal.ofReal (V*K₀ i.1))
      · exact Finset.sum_le_sum fun i _=>mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hLocal i).2.1 hV))
      have he (i : {i // i∈I}) : ENNReal.ofReal (amplitudeLevel i.1)^2*ENNReal.ofReal (V*K₀ i.1)=
          ENNReal.ofReal (V*((amplitudeLevel i.1)^2*K₀ i.1)) := by
        rw [← ENNReal.ofReal_pow (amplitudeLevel_pos _).le,← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        ring
      simp_rw [he]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg hV (mul_nonneg (sq_nonneg _) (hK₀ i.1))),← Finset.mul_sum]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hKSum hV)
    · intro h hh
      choose Z hZ using fun i => (hLocal i).2.2 h hh
      refine ⟨Z,?_⟩
      calc
        _ ≤ ∑ i ∈ I.attach,(amplitudeLevel i.1)^2*(B₁₈*s*K₀ i.1) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hZ i) (sq_nonneg _)
        _ = (B₁₈*s)*(∑ i ∈ I.attach,(amplitudeLevel i.1)^2*K₀ i.1) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ s*(B₁₈*72) := (mul_le_mul_of_nonneg_left hKSum (mul_nonneg hB₁₈.le hs.le)).trans_eq (by ring)

end YauGap.Endpoint
