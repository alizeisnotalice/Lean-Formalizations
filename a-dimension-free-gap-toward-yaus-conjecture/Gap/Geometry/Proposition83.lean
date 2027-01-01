module

public import Gap.Geometry.CommonMovingTimeChoice
public import Gap.Geometry.ActualCommonM6Uniform
public import Gap.Endpoint.CommonLogDisplacement

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Geometry YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint YauGap.Comparison YauGap.Transport
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace YauGap.Paper

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

structure CommonMovingTraceBounds (X : CommonPhysicalSources hn p pair s ι)
    (c C T K A₀ : ℝ) : Prop where
  logRates : ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n →
    0 < X.scale t x ∧
    (-48 ≤ t*deriv (fun l => Real.log (X.scale l x)) t ∧ t*deriv (fun l => Real.log (X.scale l x)) t ≤ 96) ∧
    ‖gradS (Real.log ∘ X.scale t) x‖ ≤ 68/Real.sqrt t ∧ |lapS (Real.log ∘ X.scale t) x| ≤ 9360/t
  occupation : ∀ j : ℤ, ∀ x, ‖x‖ = Real.sqrt n →
    volume {w : ℝ | Real.exp w ≤ T ∧ (2:ℝ)^j*s ≤ X.scale (Real.exp w) x ∧
      X.scale (Real.exp w) x < (2:ℝ)^(j+1)*s} ≤
        ENNReal.ofReal (8*Real.log 2+Real.log (2^53:ℝ)/48)
  gradient : (∫⁻ t,∫⁻ x in centralBand c C s X.scale t,
    ENNReal.ofReal (commonNormalizedScaleStressEnergy X t x) ∂X.law ∂logTime T) ≤ ENNReal.ofReal (A₀*K)
  heat : ∀ t ∈ Ioc 0 T, ∀ l ∈ Ioc 0 t, ∀ x, ‖x‖ = Real.sqrt n →
    let σ := X.law.restrict (centralBand c C s X.scale t)
    let B := logBandDistance (Real.log (c*s)) (Real.log (C*s)) (Real.log (X.scale t x))
    measureHeat σ l x ≤ (24*C*Real.exp 1935000)*(s/t)*(t/l)^(51/100:ℝ)*Real.exp (-(B^2/245760000))
  volumeBound : (∫⁻ t,ENNReal.ofReal (s/t)*(round n) (centralBand c C s X.scale t) ∂logTime T) ≤
    ENNReal.ofReal (A₀*K)
  trace : ∀ t ∈ Ioc 0 T, ∀ r ∈ Ioc 0 1, ∀ f : Amb n → ℝ, ContDiff ℝ ∞ f →
    (∫ x in centralBand c C s X.scale t, f x^2 ∂X.law) ≤
      Components.traceConstant C*s*r^(49/100:ℝ)*scalarFirstEnergy (r*t) f

set_option maxHeartbeats 3300000 in
/-- Proposition 8.3 on the actual common law. The same shape-dependent
summability constants work on any finite list. The time horizon may
depend on the common upper time, as in the original construction. -/
theorem proposition_8_3.{u} {c C M₀ : ℝ} (hc : 0 < c) (hcc : c ≤ C) (hM₀ : 0 ≤ M₀) :
    ∃ (D : ℝ → ℝ → ℝ → ℝ) (A₀ : ℝ), 0 < A₀ ∧ (∀ ε b M, 0 ≤ D ε b M) ∧
      (∀ {ι : Type u} {n : ℕ} (hn : 0 < n) (_hn₂ : 2 ≤ n)
      {ρ : Amb n → ℝ} {A : Amb n → End n}
      {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ}
      (X : CommonPhysicalSources hn p pair s ι), 0 < s →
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
      (∀ᵐ x ∂round n, X.weight x ≤ M₀) →
      ∀ K₀ : ℝ,
      let H i := D (X.component i).ε (X.component i).b (X.component i).M
      (∑ i ∈ X.indices,X.c i*(H i*K i)) ≤ K₀ →
      (∑ i ∈ X.indices,Real.sqrt (X.c i)*H i*Real.sqrt (K i)) ≤ Real.sqrt K₀ →
      ∃ T₀ > 0, ∀ T, 0 < T → T ≤ T₀ → CommonMovingTraceBounds X c C T K₀ A₀) := by
  have hC := hc.trans_le hcc
  obtain ⟨D₁,A₁,hA₁,hD₁,hG⟩ := actual_common_M6_gradient_uniform_shapes.{u} hc hcc hM₀
  let D ε b M := D₁ ε b M+(1+commonAuxiliaryCorrectionCoeff ε)*M^2
  let A₀ := A₁+|bandRoundVolumeConstant c C|
  have hAux (ε : ℝ) : 0 ≤ commonAuxiliaryCorrectionCoeff ε := by unfold commonAuxiliaryCorrectionCoeff; positivity
  have hD (ε b M : ℝ) : 0 ≤ D ε b M := add_nonneg (hD₁ ε b M)
    (mul_nonneg (add_nonneg zero_le_one (hAux ε)) (sq_nonneg _))
  refine ⟨D,A₀,add_pos_of_pos_of_nonneg hA₁ (abs_nonneg _),hD,?_⟩
  intro ι n hn hn₂ ρ A p pair s X hs hCi hε₁ hb hq₀ hXq y hY K hK hu hL hy hUpper K₀ H hSum hNorm
  let ε i := (X.component i).ε
  let b i := (X.component i).b
  let M i := (X.component i).M
  have hKi (i : ι) (hi : i ∈ X.indices) : 0 ≤ K i := (sq_nonneg _).trans (hK i hi)
  have hK₀ : 0 ≤ K₀ := (Finset.sum_nonneg fun i hi =>
    mul_nonneg (X.positive i hi).le (mul_nonneg (hD (ε i) (b i) (M i)) (hKi i hi))).trans hSum
  have hD₁' (i : ι) : D₁ (ε i) (b i) (M i) ≤ H i :=
    le_add_of_nonneg_right (mul_nonneg (add_nonneg zero_le_one (hAux _)) (sq_nonneg _))
  have hSum' := (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hD₁' i) (hKi i hi)) (X.positive i hi).le).trans hSum
  have hNorm' := (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hD₁' i) (Real.sqrt_nonneg (X.c i))) (Real.sqrt_nonneg (K i))).trans hNorm
  obtain ⟨T₀,hT₀,hTime⟩ := exists_common_weight_short_time X.U_pos hc hC
  refine ⟨T₀,hT₀,?_⟩
  intro T hT hTT
  obtain ⟨hT₁,hTU,hCut,hSmall,hShort,hSmall₂,hN,hLog,hTail⟩ := hTime T hT hTT
  have hc' : 0 < c/1536 := by positivity
  have hCC' : C ≤ 1536*C := by linarith only [hC]
  let W : Transport.Range X (c/1536) (1536*C) T :=
    ⟨hs,hc',by linarith only [hc,hcc],hT,hTU,hSmall⟩
  let B := common_transport_subrange X W hc hcc hCC'
  have hΓ := hG hn hn₂ X W hCi hε₁ hb hq₀ hXq y hY K hK hu hL hy
    hT₁ hCut hShort hSmall₂ hN hLog hUpper K₀ hSum' hNorm'
  have hV : X.volumeBandBudget ≤ K₀ := by
    unfold CommonPhysicalSources.volumeBandBudget
    refine le_trans (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (X.positive i hi).le) hSum
    let Z := (1+commonAuxiliaryCorrectionCoeff (ε i))*(M i)^2
    have hZ : 0 ≤ Z := mul_nonneg (add_nonneg zero_le_one (hAux _)) (sq_nonneg _)
    have h₁ := mul_le_mul_of_nonneg_left (hK i hi) hZ
    have h₂ := mul_le_mul_of_nonneg_right (show Z ≤ H i from le_add_of_nonneg_left (hD₁ _ _ _)) (hKi i hi)
    exact h₁.trans h₂
  have hCV : 0 ≤ X.volumeBandBudget := Finset.sum_nonneg fun i hi => mul_nonneg (X.positive i hi).le
    (mul_nonneg (mul_nonneg (add_nonneg zero_le_one (hAux _)) (sq_nonneg _)) (sq_nonneg _))
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro t ht x hx
    exact X.log_spatial_rates hs ht.1 (B.time ht).1 hx
  · intro j x hx
    let y := (2:ℝ)^j
    have hy : 0 < y := zpow_pos (by norm_num) _
    have hy' : y ≤ 2*y := le_mul_of_one_le_left hy.le (by norm_num)
    have hOcc := X.log_band_length hs hx hy hy' hTU
    have he : (2:ℝ)^(j+1) = 2*y := by unfold y; rw [zpow_add₀ (by norm_num),zpow_one,mul_comm]
    rw [he]
    have hS : {w : ℝ | Real.exp w ≤ T ∧ y*s ≤ X.scale (Real.exp w) x ∧ X.scale (Real.exp w) x < (2*y)*s} ⊆
        {w : ℝ | Real.exp w ≤ T ∧ y*s ≤ X.scale (Real.exp w) x ∧ X.scale (Real.exp w) x ≤ (2*y)*s} :=
      fun _ h => ⟨h.1,h.2.1,h.2.2.le⟩
    exact (measure_mono hS).trans (hOcc.trans_eq (by
      congr 1
      have hRatio : 2*y/y = 2 := by field_simp [hy.ne']
      have hRatio' : (2^52:ℝ)*(2*y)/y = 2^53 := by field_simp [hy.ne']
      rw [hRatio,hRatio']))
  · exact hΓ.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (abs_nonneg _)) hK₀))
  · intro t ht l hl x hx
    exact X.restricted_band_heat hs hc hcc ht.1 (B.time ht).1 (B.time ht).2 hl hx
  · apply (X.band_round_volume_budget hs hc hcc hT hT₁ hTU hTail).trans
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul (le_abs_self _) hV hCV (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA₁.le) hK₀))
  · intro t ht r hr f hf
    exact Components.common_trace B ht hr hf

/-- The trace constant also applies to arbitrarily many Hilbert
coordinates with the Euclidean square norm. -/
theorem commonMovingTrace_coordinates {X : CommonPhysicalSources hn p pair s ι} {c C T K A₀ : ℝ}
    (H : CommonMovingTraceBounds X c C T K A₀) (hs : 0 < s) {t r : ℝ}
    (ht : t ∈ Ioc 0 T) (hr : r ∈ Ioc 0 1)
    {κ : Type*} [Fintype κ] (f : κ → Amb n → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    (∫ x in centralBand c C s X.scale t, ∑ i,(f i x)^2 ∂X.law) ≤
      Components.traceConstant C*s*r^(49/100:ℝ)*(∑ i,scalarFirstEnergy (r*t) (f i)) := by
  let B := centralBand c C s X.scale t
  let σ := X.law.restrict B
  let : IsFiniteMeasure X.law := law_finite X hs.le
  have hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n := ae_restrict_of_ae (law_support X)
  change (∫ x,∑ i,(f i x)^2 ∂σ) ≤ _
  rw [integral_finsetSum (f := fun i x => (f i x)^2) _ (fun i _ => (memLp_roundSupport hσ ((hf i).continuous.pow 2)).integrable (by norm_num)),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => H.trace t ht r hr (f i) (hf i)

end YauGap.Paper
