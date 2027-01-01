module

public import Gap.Endpoint.PhysicalCutoffComposition
public import Gap.Endpoint.MajorantProfileHeat
public import Gap.Endpoint.AmplitudeProfileHeat

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Transport
open scoped ContDiff ENNReal

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

theorem PhysicalCutoff.ofSmooth_gradient_zero_ae {f : Amb n → ℝ}
    (h₀ : ∀ y, 0 ≤ f y) : ∀ᵐ y ∂round n, f y = 0 → gradS f y = 0 :=
  Eventually.of_forall fun y hy => by
    have hMin : IsLocalMin f y := Eventually.of_forall fun z => hy ▸ h₀ z
    simp only [gradS,_root_.gradient,hMin.fderiv_eq_zero,map_zero]

def PhysicalCutoff.ofSmooth (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfB : ∀ y, f y ∈ Icc 0 1) : PhysicalCutoff n where
  value := f
  gradient := gradS f
  laplacian := lapS f
  weak := BoundedWeakRound.smooth (hn := hn) hf
    (Eventually.of_forall fun y => by rw [abs_of_nonneg (hfB y).1]; exact (hfB y).2)
  measurable := hf.continuous.measurable
  nonnegative := Eventually.of_forall fun y => (hfB y).1
  gradient_zero := PhysicalCutoff.ofSmooth_gradient_zero_ae (fun y => (hfB y).1)

/-- The fourth physical cutoff factor is a smooth scalar profile of
the actual majorant. The larger comparison cutoff carries the earlier
three factors and is one on the smaller cutoff's support. -/
theorem append_actual_majorant_cutoff {K : ℝ} (hK : 0 < K)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hχC : HasCompactSupport χ)
    (hχB : ∀ y, χ y ∈ Icc 0 1) (hχ₀ : ∀ y ≥ 4*K, χ y = 0) :
    ∃ C₁ ≥ 0, ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
      (hn : 0 < n) {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (Q : CommonPhysicalSources hn p h s ι)
      {c C T t B₀ B₁ level : ℝ} (B : Transport.Range Q c C T) (ht : t ∈ Ioc 0 T)
      (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hLevel : 0 < level)
      (w v : PhysicalCutoff n) (u₁ u₂ u₃ : RoundDomain n)
      (hu₁ : weightedH2X p h.1.continuous s u₁ = weightedH2Value p u₂)
      (hu₂ : weightedH2X p h.1.continuous s u₂ = weightedH2Value p u₃)
      (hOuter : ∀ᵐ y ∂round n, v.value y ≠ 0 → y ∈ centralBand c C s Q.scale t ∧ level ≤ Q.weight y)
      (hNested : ∀ᵐ y ∂round n, w.value y ≠ 0 → v.value y = 1)
      (hW : ∀ x, ‖x‖ = Real.sqrt n → positiveHeatPrimitive n t w.derivativeSource x ≤ ENNReal.ofReal B₀)
      (hV : ∀ x, ‖x‖ = Real.sqrt n → positiveHeatPrimitive n t v.derivativeSource x ≤ ENNReal.ofReal B₁),
      let M := actualAmplitudeMajorant hn p h B.hs u₁ u₂ u₃
      let q := w.mul hn (PhysicalCutoff.ofGraphProfile hn M hχ hχC hχB)
      (∀ᵐ y ∂round n, q.value y ≠ 0 → roundH2Value M y ≤ 4*K ∧
        y ∈ centralBand c C s Q.scale t ∧ level ≤ Q.weight y) ∧
      ∀ x, ‖x‖ = Real.sqrt n → positiveHeatPrimitive n t q.derivativeSource x ≤
        ENNReal.ofReal (3*(B₀+C₁*(((6*K)^4)^2+(16*(6*K)^8/level)*massConstant C+((6*K)^4)^2*(14*B₁)))) := by
  obtain ⟨C₁,hC₁,hProfile⟩ := localized_reflected_graph_profile_heat hK hχ hχC hχ₀
  refine ⟨C₁,hC₁,?_⟩
  intro n ρ A hn p h s ι Q c C T t B₀ B₁ level B ht hB₀ hB₁ hLevel w v u₁ u₂ u₃ hu₁ hu₂ hOuter hNested hW hV
  let M := actualAmplitudeMajorant hn p h B.hs u₁ u₂ u₃
  let F := PhysicalCutoff.ofGraphProfile hn M hχ hχC hχB
  let q := w.mul hn F
  let S := {y | w.value y ≠ 0}
  have hS : MeasurableSet S := (measurableSet_eq_fun w.measurable measurable_const).compl
  have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hV₀ := hAC.ae_le ((actualAmplitudeMajorant_order hn p h B.hs u₁ u₂ u₃ hu₁ hu₂).1.mono fun y hy =>
    (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hy)
  have hM₀ : ∀ᵐ y ∂round n, 0 ≤ roundH2Value M y := by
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
    have hTest := common_majorant_cutoff_heat_budget Q B ht hK
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 14) hB₁) hLevel u₁ u₂ u₃ hu₁ hu₂
      v.weak v.nonnegative hOuter hx (v.square_cutoff_budget hn hx (hV x hx))
    exact PhysicalCutoff.mul_heat_budget hn w F hx hB₀ hNew hS
      (Eventually.of_forall fun _ hy => hy) (hW x hx)
      (hProfile hn M hM₀ v.weak hS hNested hx t _ hTest)

/-- The last physical factor adds a prescribed smooth amplitude cutoff.
The amplitude Laplacian uses the actual normalized charge. -/
theorem append_actual_amplitude_cutoff
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) (hφB : ∀ y, φ y ∈ Icc 0 1) :
    ∃ D ≥ 0, ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
      (hn : 0 < n) {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (Q : CommonPhysicalSources hn p h s ι)
      {c C T t K B₀ B₁ level : ℝ} (B : Transport.Range Q c C T) (ht : t ∈ Ioc 0 T)
      (hK : 0 ≤ K) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hLevel : 0 < level)
      (w v : PhysicalCutoff n) {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
      (hEquation : ∀ᵐ y ∂round n, s*lapS f y = -(ρ y*g y))
      (hOuter : ∀ᵐ y ∂round n, v.value y ≠ 0 → y ∈ centralBand c C s Q.scale t ∧ level ≤ Q.weight y)
      (hBound : ∀ᵐ y ∂round n, v.value y ≠ 0 → |f y|+|g y| ≤ K)
      (hNested : ∀ᵐ y ∂round n, w.value y ≠ 0 → v.value y = 1)
      (hW : ∀ x, ‖x‖ = Real.sqrt n → positiveHeatPrimitive n t w.derivativeSource x ≤ ENNReal.ofReal B₀)
      (hV : ∀ x, ‖x‖ = Real.sqrt n → positiveHeatPrimitive n t v.derivativeSource x ≤ ENNReal.ofReal B₁),
      let G := 2*(K+3)
      let q := w.mul hn (PhysicalCutoff.ofSmooth hn (hφ.comp hf) (fun y => hφB (f y)))
        ∀ x, ‖x‖ = Real.sqrt n → positiveHeatPrimitive n t q.derivativeSource x ≤
          ENNReal.ofReal (3*(B₀+D*((K/level)*massConstant C+G^2+
            (4*G*K/level)*massConstant C+G^2*(14*B₁)))) := by
  obtain ⟨D,hD,hProfile⟩ := common_local_amplitude_profile_heat hφ hφC
  refine ⟨D,hD,?_⟩
  intro n ρ A hn p h s ι Q c C T t K B₀ B₁ level B ht hK hB₀ hB₁ hLevel w v f g hf hEquation hOuter hBound hNested hW hV
  let G := 2*(K+3)
  have hG : 0 ≤ G := by unfold G; positivity
  let S := {y | w.value y ≠ 0}
  have hS : MeasurableSet S := (measurableSet_eq_fun w.measurable measurable_const).compl
  let F := PhysicalCutoff.ofSmooth hn (hφ.comp hf) (fun y => hφB (f y))
  dsimp only
  intro x hx
  have hC := B.hc.trans_le B.hcc
  have hNew : 0 ≤ D*((K/level)*massConstant C+G^2+(4*G*K/level)*massConstant C+G^2*(14*B₁)) := by
    unfold massConstant
    positivity
  exact PhysicalCutoff.mul_heat_budget hn w F hx hB₀ hNew hS
    (Eventually.of_forall fun _ hy => hy) (hW x hx)
    (hProfile Q B ht hK (mul_nonneg (by norm_num : (0:ℝ) ≤ 14) hB₁) hLevel hf hEquation
      v.weak v.nonnegative hOuter hBound (fun x hx => v.square_cutoff_budget hn hx (hV x hx)) hS hNested hx)

end YauGap.Endpoint
