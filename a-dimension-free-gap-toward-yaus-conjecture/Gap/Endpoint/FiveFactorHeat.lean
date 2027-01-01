module

public import Gap.Endpoint.ExactPhysicalActivationLast
public import Gap.Endpoint.ExactPhysicalActivationMid
public import Gap.Endpoint.SmoothActivationCharge
public import Gap.Endpoint.WeakPhysicalSecondMarker

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Transport Limit
open scoped ContDiff ENNReal

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- A triple of analytically nested initial products has its actual
support and positive-source bounds, all with explicit heat costs. -/
structure NestedBaseActivation (Q : CommonPhysicalSources hn p h s ι)
    (c C t level : ℝ) where
  w₀ : PhysicalCutoff n
  w₁ : PhysicalCutoff n
  w₂ : PhysicalCutoff n
  cost₀ : ℝ
  cost₁ : ℝ
  cost₂ : ℝ
  nonneg₀ : 0 ≤ cost₀
  nonneg₁ : 0 ≤ cost₁
  nonneg₂ : 0 ≤ cost₂
  budget₀ : ∀ x, ‖x‖ = Real.sqrt n →
    positiveHeatPrimitive n t w₀.derivativeSource x ≤ ENNReal.ofReal cost₀
  budget₁ : ∀ x, ‖x‖ = Real.sqrt n →
    positiveHeatPrimitive n t w₁.derivativeSource x ≤ ENNReal.ofReal cost₁
  budget₂ : ∀ x, ‖x‖ = Real.sqrt n →
    positiveHeatPrimitive n t w₂.derivativeSource x ≤ ENNReal.ofReal cost₂
  nested₀ : ∀ᵐ y ∂round n, w₀.value y ≠ 0 → w₁.value y = 1
  nested₁ : ∀ᵐ y ∂round n, w₁.value y ≠ 0 → w₂.value y = 1
  outer : ∀ᵐ y ∂round n, w₂.value y ≠ 0 → y ∈ centralBand c C s Q.scale t ∧ level ≤ Q.weight y

/-- The physical weak five-factor derivative estimate (P:19), with
the three initial products nested, the actual majorant, and the actual
smooth amplitude/charge chain. The dimensions enter only the geometry. -/
theorem actual_five_factor_heat {K : ℝ} (hK : 0 < K)
    {α β φ : ℝ → ℝ} (hα : ContDiff ℝ 2 α) (hαC : HasCompactSupport α)
    (hαB : ∀ y, α y ∈ Icc 0 1) (hα₀ : ∀ y ≥ 4*K, α y = 0)
    (hβ : ContDiff ℝ 2 β) (hβC : HasCompactSupport β)
    (hβB : ∀ y, β y ∈ Icc 0 1) (hβ₀ : ∀ y ≥ 4*K, β y = 0)
    (hβ₁ : ∀ y ≥ 0, α y ≠ 0 → β y = 1)
    (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) (hφB : ∀ y, φ y ∈ Icc 0 1) :
    ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∃ D ≥ 0, ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
      {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (Q : CommonPhysicalSources hn p h s ι)
      {c C T t level : ℝ} (B : Transport.Range Q c C T) (ht : t ∈ Ioc 0 T)
      (hLevel : 0 < level) (W : NestedBaseActivation Q c C t level)
      (f g b : SmoothSphereTests n)
      (hfg : weightedH2X p h.1.continuous s (smoothGraphMap n f) = weightedH2Value p (smoothGraphMap n g))
      (hgb : weightedH2X p h.1.continuous s (smoothGraphMap n g) = weightedH2Value p (smoothGraphMap n b)),
      let G := 2*(4*K+3)
      let A (q : ℝ) := ((6*K)^4)^2+(16*(6*K)^8/level)*massConstant C+((6*K)^4)^2*(14*q)
        let B₀ := 3*(W.cost₀+C₁*A W.cost₁)
        let B₁ := 3*(W.cost₁+C₂*A W.cost₂)
        let M := actualAmplitudeMajorant hn p h B.hs (smoothGraphMap n f) (smoothGraphMap n g) (smoothGraphMap n b)
        let F := W.w₀.mul hn (PhysicalCutoff.ofGraphProfile hn M hα hαC hαB)
        let w := F.mul hn (PhysicalCutoff.ofSmooth hn (hφ.comp (SmoothSphereTests.smooth f)) (fun y => hφB (f.val y)))
        (∀ᵐ y ∂round n, w.value y ≠ 0 → y ∈ centralBand c C s Q.scale t ∧ level ≤ Q.weight y) ∧
          ∀ x, ‖x‖ = Real.sqrt n → positiveHeatPrimitive n t w.derivativeSource x ≤
            ENNReal.ofReal (3*(B₀+D*((4*K/level)*massConstant C+G^2+
              (4*G*(4*K)/level)*massConstant C+G^2*(14*B₁)))) := by
  obtain ⟨C₁,hC₁,hM₀⟩ := append_actual_majorant_cutoff hK hα hαC hαB hα₀
  obtain ⟨C₂,hC₂,hM₁⟩ := append_actual_majorant_cutoff hK hβ hβC hβB hβ₀
  obtain ⟨D,hD,hAmp⟩ := append_actual_amplitude_cutoff hφ hφC hφB
  refine ⟨C₁,hC₁,C₂,hC₂,D,hD,?_⟩
  intro n ρ A hn p h s ι Q c C T t level B ht hLevel W f g b hfg hgb
  let u := smoothGraphMap n f
  let v := smoothGraphMap n g
  let q := smoothGraphMap n b
  let M := actualAmplitudeMajorant hn p h B.hs u v q
  let F := W.w₀.mul hn (PhysicalCutoff.ofGraphProfile hn M hα hαC hαB)
  let H := W.w₁.mul hn (PhysicalCutoff.ofGraphProfile hn M hβ hβC hβB)
  let A (q : ℝ) := ((6*K)^4)^2+(16*(6*K)^8/level)*massConstant C+((6*K)^4)^2*(14*q)
  let B₀ := 3*(W.cost₀+C₁*A W.cost₁)
  let B₁ := 3*(W.cost₁+C₂*A W.cost₂)
  have hC := B.hc.trans_le B.hcc
  have hB₀ : 0 ≤ B₀ := by
    have := W.nonneg₀
    have := W.nonneg₁
    unfold B₀ A massConstant
    positivity
  have hB₁ : 0 ≤ B₁ := by
    have := W.nonneg₁
    have := W.nonneg₂
    unfold B₁ A massConstant
    positivity
  have hOuter₁ : ∀ᵐ y ∂round n, W.w₁.value y ≠ 0 → y ∈ centralBand c C s Q.scale t ∧ level ≤ Q.weight y :=
    (W.nested₁.and W.outer).mono fun y hy hne => hy.2 (by rw [hy.1 hne]; exact one_ne_zero)
  obtain ⟨hFs,hFB⟩ := hM₀ hn Q B ht W.nonneg₀ W.nonneg₁ hLevel W.w₀ W.w₁ u v q hfg hgb hOuter₁
    W.nested₀ W.budget₀ W.budget₁
  obtain ⟨hHs,hHB⟩ := hM₁ hn Q B ht W.nonneg₁ W.nonneg₂ hLevel W.w₁ W.w₂ u v q hfg hgb W.outer
    W.nested₁ W.budget₁ W.budget₂
  obtain ⟨hCharge,hEq⟩ := smooth_chain_activation_charge hn p h B.hs f g b hfg hgb
  have hAmpBound : ∀ᵐ y ∂round n, H.value y ≠ 0 → |f.val y|+|g.val y| ≤ 4*K :=
    (hCharge.and hHs).mono fun y hy hz => hy.1.trans (hy.2 hz).1
  have hOuterAmp : ∀ᵐ y ∂round n, H.value y ≠ 0 → y ∈ centralBand c C s Q.scale t ∧ level ≤ Q.weight y :=
    hHs.mono fun _ hy hz => (hy hz).2
  have hNested : ∀ᵐ y ∂round n, F.value y ≠ 0 → H.value y = 1 := by
    filter_upwards [hCharge,W.nested₀] with y hQ hW hy
    change W.w₀.value y*α (roundH2Value M y) ≠ 0 at hy
    obtain ⟨h₀,hαy⟩ := mul_ne_zero_iff.mp hy
    have hβy := hβ₁ _ ((add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hQ) hαy
    change W.w₁.value y*β (roundH2Value M y) = 1
    rw [hW h₀,hβy,one_mul]
  have hAll := hAmp hn Q B ht (by positivity : 0 ≤ 4*K) hB₀ hB₁ hLevel F H (SmoothSphereTests.smooth f) hEq
    hOuterAmp hAmpBound hNested hFB hHB
  refine ⟨?_,hAll⟩
  filter_upwards [hFs] with y hy hw
  have hN : F.value y ≠ 0 := by
    intro hF
    exact hw (by change F.value y*φ (f.val y) = 0; rw [hF,zero_mul])
  exact (hy hN).2

end YauGap.Endpoint
