module

public import Gap.Geometry.CommonM18Normalized

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint YauGap.Comparison
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace YauGap.Geometry

set_option maxHeartbeats 4400000 in
/-- The actual corrected tensor estimate (M:18) with the same original
two common sums as (M:6). Each component factor is fixed by its shape,
before the dimension, any finite list or the mixing weights. -/
theorem actual_common_square_M18_uniform_shapes.{u}
    {c ci Ci C M₀ : ℝ} (hc : 0 < c) (hci : c < ci) (hii : ci ≤ Ci) (hCi : Ci < C) (hM₀ : 0 ≤ M₀)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f) (hF : ∀ r, |f r| ≤ 1)
    (hSupp : ∀ r ∉ Icc ci Ci, f r = 0) {L : ℝ} (hL : 0 ≤ L) (hLd : ∀ r, |deriv f r| ≤ L) :
    ∃ (D : ℝ → ℝ → ℝ → ℝ) (A₀ : ℝ), 0 < A₀ ∧ (∀ ε b M, 0 ≤ D ε b M) ∧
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
      ∀ (K₀ : ℝ) (h : ℝ), h ∈ Ioc 0 1 →
      let B i := D (X.component i).ε (X.component i).b (X.component i).M
      (∑ i ∈ X.indices,X.c i*(B i*K i)) ≤ K₀ →
      (∑ i ∈ X.indices,Real.sqrt (X.c i)*B i*Real.sqrt (K i)) ≤ Real.sqrt K₀ →
      ∃ (g : ℝ → Amb n → ℝ) (Z : ℝ → Lp (TensorCoordinates n) 2 (round n))
        (Zsum : Lp (TensorCoordinates n) 2 (round n)),
        (∀ t ∈ Ioc 0 T, g t =ᵐ[weighted ρ] fun x => X.weight x*(f (X.scale t x/s))^2) ∧
        Integrable (fun t => ‖Z t‖^2) (logTime T) ∧
        (∫ t,‖Z t‖^2 ∂logTime T)+‖Zsum‖^2 ≤ A₀*s*K₀ ∧
        (∀ t ∈ Ioc 0 T, tensorVolumeTrace n (Z t) = 0 ∧ ∀ W : SmoothSymTangentTensorFields n,
          ⟪Z t,smoothSymTangentToLp W⟫_ℝ =
            ∫ x,(ρ x*g t x)*localTensorScalarTest hn (h*t) A W x ∂round n) ∧
        ∀ W : SmoothSymTangentTensorFields n,
          Integrable (fun t => ⟪Z t,smoothSymTangentToLp W⟫_ℝ) (logTime T) ∧
          ⟪Zsum,smoothSymTangentToLp W⟫_ℝ = ∫ t,⟪Z t,smoothSymTangentToLp W⟫_ℝ ∂logTime T) := by
  have hcc := (hci.trans_le hii).le.trans hCi.le
  obtain ⟨D₆,A₆,hA₆,hD₆,hΓ⟩ := actual_common_M6_gradient_uniform_shapes.{u} hc hcc hM₀
  obtain ⟨D₁₈,hD₁₈,A₁₈,hA₁₈,hZ⟩ := actual_common_square_m18_of_shape_budgets.{u}
    hc hci hii hCi hf hfC hF hSupp hL hLd
  let B₀ := commonM18NormConstant c C L A₆
  have hB₀ : 0 ≤ B₀ := commonM18NormConstant_nonneg hc hcc hA₆.le
  let D ε b M := D₆ ε b M+145*M^2+Real.sqrt (D₁₈ ε b M)*Real.sqrt (commonM6CurlCoeff b M)
  let A₀ := A₁₈*B₀+1
  have hD (ε b M : ℝ) : 0 ≤ D ε b M := by unfold D; have := hD₆ ε b M; positivity
  refine ⟨D,A₀,by unfold A₀; positivity,hD,?_⟩
  intro ι n hn hn₂ ρ A p pair s T X B hCi hε₁ hb hq₀ hXq y hY K hK hE hK' hY'
    hT hCut hShort hSmall hN hLog hUpper K₀ h hh D' hSum hNorm
  let ε i := (X.component i).ε
  let b i := (X.component i).b
  let M i := (X.component i).M
  let B₁ := common_transport_subrange X B hc hcc (show C ≤ 1536*C by linarith only [hc.trans_le hcc])
  have hKn (i : ι) (hi : i ∈ X.indices) : 0 ≤ K i := (sq_nonneg _).trans (hK i hi)
  have hK₀ : 0 ≤ K₀ :=
    (Finset.sum_nonneg fun i hi => mul_nonneg (X.positive i hi).le
      (mul_nonneg (hD (ε i) (b i) (M i)) (hKn i hi))).trans hSum
  have hLinear (F : ι → ℝ) (hF : ∀ i ∈ X.indices, F i ≤ D' i) :
      (∑ i ∈ X.indices,X.c i*(F i*K i)) ≤ K₀ :=
    (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hF i hi) (hKn i hi)) (X.positive i hi).le).trans hSum
  have hNonlinear (F : ι → ℝ) (hF : ∀ i ∈ X.indices, F i ≤ D' i) :
      (∑ i ∈ X.indices,Real.sqrt (X.c i)*F i*Real.sqrt (K i)) ≤ Real.sqrt K₀ :=
    (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hF i hi) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).trans hNorm
  have hD₆' (i : ι) (_hi : i ∈ X.indices) : D₆ (ε i) (b i) (M i) ≤ D' i := by
    change D₆ (ε i) (b i) (M i) ≤ D (ε i) (b i) (M i)
    unfold D
    have h₁ : 0 ≤ 145*(M i)^2 := by positivity
    have h₂ : 0 ≤ Real.sqrt (D₁₈ (ε i) (b i) (M i))*Real.sqrt (commonM6CurlCoeff (b i) (M i)) := by positivity
    linarith only [h₁,h₂]
  have hΓ' : commonScaleGradientBudget B₁ ≤ ENNReal.ofReal (A₆*K₀) := by
    rw [common_scale_gradient_budget_law]
    exact hΓ hn hn₂ X B hCi hε₁ hb hq₀ hXq y hY K hK hE hK' hY'
      hT hCut hShort hSmall hN hLog hUpper K₀ (hLinear _ hD₆') (hNonlinear _ hD₆')
  have hComp i hi := common_m6_component_costs X B.hs hT y K i
    (hY i hi) (hK i hi) (hE i hi) (hK' i hi) (hY' i hi)
  have hF' : (∑ i ∈ X.indices,X.c i*(∫ x,componentFisherBase (X.component i) x ∂weighted ρ)) ≤ K₀ := by
    refine le_trans (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hComp i hi).2.1 (X.positive i hi).le) ?_
    exact hLinear (fun i => 145*(M i)^2) (fun i _ => by
      change 145*(M i)^2 ≤ D (ε i) (b i) (M i)
      unfold D
      have h₁ := hD₆ (ε i) (b i) (M i)
      have h₂ : 0 ≤ Real.sqrt (D₁₈ (ε i) (b i) (M i))*Real.sqrt (commonM6CurlCoeff (b i) (M i)) := by positivity
      linarith only [h₁,h₂])
  let d i := D₁₈ (ε i) (b i) (M i)
  let N i := commonM6CurlCoeff (b i) (M i)
  let G i := commonComponentGlobalCurlBudget X T y i
  let R := ∑ i ∈ X.indices,Real.sqrt (X.c i)*Real.sqrt (d i)*Real.sqrt (G i)
  have hR : R ≤ Real.sqrt (s*K₀) := by
    rw [Real.sqrt_mul B.hs.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hNonlinear (fun i => Real.sqrt (d i)*Real.sqrt (N i)) ?_)
      (Real.sqrt_nonneg s))
    · unfold R
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hNᵢ : 0 ≤ N i := by unfold N commonM6CurlCoeff; positivity
      have hB : G i ≤ s*(N i*K i) := ((hComp i hi).2.2.2).trans_eq (by unfold N b M; ring)
      have hs := Real.sqrt_le_sqrt hB
      rw [Real.sqrt_mul B.hs.le,Real.sqrt_mul hNᵢ] at hs
      exact (mul_le_mul_of_nonneg_left hs (mul_nonneg (Real.sqrt_nonneg (X.c i)) (Real.sqrt_nonneg (d i)))).trans_eq (by ring)
    · intro i hi
      change Real.sqrt (d i)*Real.sqrt (N i) ≤ D (ε i) (b i) (M i)
      have h₁ := hD₆ (ε i) (b i) (M i)
      have h₂ : 0 ≤ 145*(M i)^2 := by positivity
      unfold D d N
      linarith only [h₁,h₂]
  have hRp : 0 ≤ R := Finset.sum_nonneg fun _ _ => by positivity
  have hR₂ := pow_le_pow_left₀ hRp hR 2
  rw [Real.sq_sqrt (mul_nonneg B.hs.le hK₀)] at hR₂
  obtain ⟨hF₀,hC₀⟩ := common_m18_budgets_normalized X B₁ hh hA₆.le hK₀ y d hΓ' hF' hR₂
  have hLim : 4*T ≤ X.U :=
    (mul_le_mul_of_nonneg_left (cutoffTime_ge B.hT hT) (by norm_num)).trans hCut
  obtain ⟨g,Z,Zsum,hG,hZi,hZb,hTest,hS⟩ := hZ X.indices ε b M (fun i _ => (X.component i).ε_pos)
    hε₁ hb (fun i _ => (X.component i).M_nonneg) hn₂ hn X B₁ hT rfl hCi (fun _ _ => ⟨rfl,rfl,rfl⟩)
    hq₀ hXq y hY hLim h hh (B₀*K₀) (mul_nonneg hB₀ hK₀) hF₀ hC₀
  refine ⟨g,Z,Zsum,hG,hZi,hZb.trans ?_,hTest,hS⟩
  unfold A₀
  nlinarith only [mul_nonneg B.hs.le hK₀]

end YauGap.Geometry
