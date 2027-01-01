module

public import Gap.Endpoint.ScaledMajorantHeat
public import Gap.Endpoint.FiveFactorHeat

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Transport Limit
open scoped ContDiff ENNReal

/-- The fourth factor with the actual scaled global graph rather than a
fresh unit-shifted majorant. -/
theorem append_positive_graph_majorant_cutoff {K : ℝ} (hK : 0 < K)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hχC : HasCompactSupport χ)
    (hχB : ∀ y, χ y ∈ Icc 0 1) (hχ₀ : ∀ y ≥ 4*K, χ y = 0) :
    ∃ C₁ ≥ 0, ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
      (hn : 0 < n) {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (Q : CommonPhysicalSources hn p h s ι)
      {c C T t B₀ B₁ level : ℝ} (B : Transport.Range Q c C T) (ht : t ∈ Ioc 0 T)
      (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hLevel : 0 < level)
      (w v : PhysicalCutoff n) (M : RoundDomain n)
      (hM₀ : ∀ᵐ y ∂weighted ρ, 0 ≤ weightedH2Value p M y)
      (hMX : ∀ᵐ y ∂weighted ρ, -(weightedH2Value p M y) ≤ weightedH2X p h.1.continuous s M y)
      (hOuter : ∀ᵐ y ∂round n, v.value y ≠ 0 → y ∈ centralBand c C s Q.scale t ∧ level ≤ Q.weight y)
      (hNested : ∀ᵐ y ∂round n, w.value y ≠ 0 → v.value y = 1)
      (hW : ∀ x, ‖x‖ = Real.sqrt n → positiveHeatPrimitive n t w.derivativeSource x ≤ ENNReal.ofReal B₀)
      (hV : ∀ x, ‖x‖ = Real.sqrt n → positiveHeatPrimitive n t v.derivativeSource x ≤ ENNReal.ofReal B₁),
      let q := w.mul hn (PhysicalCutoff.ofGraphProfile hn M hχ hχC hχB)
      (∀ᵐ y ∂round n, q.value y ≠ 0 → roundH2Value M y ≤ 4*K ∧
        y ∈ centralBand c C s Q.scale t ∧ level ≤ Q.weight y) ∧
      ∀ x, ‖x‖ = Real.sqrt n → positiveHeatPrimitive n t q.derivativeSource x ≤
        ENNReal.ofReal (3*(B₀+C₁*(((6*K)^4)^2+(16*(6*K)^8/level)*massConstant C+((6*K)^4)^2*(14*B₁)))) := by
  obtain ⟨C₁,hC₁,hProfile⟩ := localized_reflected_graph_profile_heat hK hχ hχC hχ₀
  refine ⟨C₁,hC₁,?_⟩
  intro n ρ A hn p h s ι Q c C T t B₀ B₁ level B ht hB₀ hB₁ hLevel w v M hM₀ hMX hOuter hNested hW hV
  let F := PhysicalCutoff.ofGraphProfile hn M hχ hχC hχB
  let q := w.mul hn F
  let S := {y | w.value y ≠ 0}
  have hS : MeasurableSet S := (measurableSet_eq_fun w.measurable measurable_const).compl
  have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hV₀ := hAC.ae_le hM₀
  have hMRound : ∀ᵐ y ∂round n, 0 ≤ roundH2Value M y := by
    filter_upwards [hV₀,hAC.ae_le (p.volumeToWeighted_ae (roundH2Value M))] with y hy hRep
    exact hRep ▸ hy
  refine ⟨?_,?_⟩
  · filter_upwards [hOuter,hNested] with y ho hh hne
    have hw : w.value y ≠ 0 := fun hz => hne (by change w.value y*F.value y = 0; rw [hz,zero_mul])
    have hf : F.value y ≠ 0 := fun hz => hne (by change w.value y*F.value y = 0; rw [hz,mul_zero])
    have hMy : roundH2Value M y ≤ 4*K := by by_contra! hv; exact hf (hχ₀ _ hv.le)
    exact ⟨hMy,ho (by rw [hh hw]; exact one_ne_zero)⟩
  · intro x hx
    have hC := B.hc.trans_le B.hcc
    have hNew : 0 ≤ C₁*(((6*K)^4)^2+(16*(6*K)^8/level)*massConstant C+((6*K)^4)^2*(14*B₁)) := by
      unfold massConstant
      positivity
    have hTest := common_positive_graph_cutoff_heat_budget Q B ht hK
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 14) hB₁) hLevel M hM₀ hMX
      v.weak v.nonnegative hOuter hx (v.square_cutoff_budget hn hx (hV x hx))
    exact PhysicalCutoff.mul_heat_budget hn w F hx hB₀ hNew hS
      (Eventually.of_forall fun _ hy => hy) (hW x hx)
      (hProfile hn M hMRound v.weak hS hNested hx t _ hTest)


/-- The genuine five-factor activation with a homogeneous majorant. -/
theorem positive_graph_five_factor_heat {K : ℝ} (hK : 0 < K)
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
      (f g : SmoothSphereTests n) (M : RoundDomain n)
      (hM₀ : ∀ᵐ y ∂weighted ρ, 0 ≤ weightedH2Value p M y)
      (hMX : ∀ᵐ y ∂weighted ρ, -(weightedH2Value p M y) ≤ weightedH2X p h.1.continuous s M y)
      (hCharge : ∀ᵐ y ∂round n, |f.val y|+|g.val y| ≤ roundH2Value M y)
      (hEq : ∀ᵐ y ∂round n, s*lapS f.val y = -(ρ y*g.val y)),
      let G := 2*(4*K+3)
      let A (q : ℝ) := ((6*K)^4)^2+(16*(6*K)^8/level)*massConstant C+((6*K)^4)^2*(14*q)
        let B₀ := 3*(W.cost₀+C₁*A W.cost₁)
        let B₁ := 3*(W.cost₁+C₂*A W.cost₂)
        let F := W.w₀.mul hn (PhysicalCutoff.ofGraphProfile hn M hα hαC hαB)
        let w := F.mul hn (PhysicalCutoff.ofSmooth hn (hφ.comp (SmoothSphereTests.smooth f)) (fun y => hφB (f.val y)))
        (∀ᵐ y ∂round n, w.value y ≠ 0 → y ∈ centralBand c C s Q.scale t ∧ level ≤ Q.weight y) ∧
          ∀ x, ‖x‖ = Real.sqrt n → positiveHeatPrimitive n t w.derivativeSource x ≤
            ENNReal.ofReal (3*(B₀+D*((4*K/level)*massConstant C+G^2+
              (4*G*(4*K)/level)*massConstant C+G^2*(14*B₁)))) := by
  obtain ⟨C₁,hC₁,hAppend₀⟩ := append_positive_graph_majorant_cutoff hK hα hαC hαB hα₀
  obtain ⟨C₂,hC₂,hAppend₁⟩ := append_positive_graph_majorant_cutoff hK hβ hβC hβB hβ₀
  obtain ⟨D,hD,hAmp⟩ := append_actual_amplitude_cutoff hφ hφC hφB
  refine ⟨C₁,hC₁,C₂,hC₂,D,hD,?_⟩
  intro n ρ A hn p h s ι Q c C T t level B ht hLevel W f g M hM₀ hMX hCharge hEq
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
  obtain ⟨hFs,hFB⟩ := hAppend₀ hn Q B ht W.nonneg₀ W.nonneg₁ hLevel W.w₀ W.w₁ M hM₀ hMX hOuter₁
    W.nested₀ W.budget₀ W.budget₁
  obtain ⟨hHs,hHB⟩ := hAppend₁ hn Q B ht W.nonneg₁ W.nonneg₂ hLevel W.w₁ W.w₂ M hM₀ hMX W.outer
    W.nested₁ W.budget₁ W.budget₂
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
