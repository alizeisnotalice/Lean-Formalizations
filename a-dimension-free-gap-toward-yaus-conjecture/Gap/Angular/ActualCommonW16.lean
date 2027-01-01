module

public import Gap.Angular.CommonW16CentralCurl

open MeasureTheory Filter Set InnerProductSpace
open scoped InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Endpoint YauGap.Recovery

set_option maxHeartbeats 2400000 in
/-- The common form of W16 for the two actual angular sources. The central
volume jet and the retained high endpoint are the same for both ranks. -/
theorem actual_common_W16_with_shape_constants.{u} {ι : Type u} (I : Finset ι) (ε b M : ι → ℝ) (c C : ℝ)
    (hε : ∀ i ∈ I, 0 < ε i) (hε₁ : ∀ i ∈ I, ε i ≤ 1)
    (hb : ∀ i ∈ I, 0 < b i) (hM : ∀ i ∈ I, 0 ≤ M i) :
    let D i := commonW16CurlShape.{u} (ε i) (b i) (M i) (Components.radius c C)
    let D₁ := commonW16VectorShape.{u} (Components.radius c C)
    (∀ i ∈ I, 0 < D i) ∧ 0 < D₁ ∧
      ∀ {n : ℕ} (hn : 0 < n) (hn₂ : 2 ≤ n) {ρ : Amb n → ℝ} {A : Amb n → End n}
      {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s T : ℝ}
      (Q : CommonPhysicalSources hn p h s ι) (B : Transport.Range Q c C T) (hI : Q.indices = I),
      (∀ i ∈ Q.indices, Q.c i ≤ 1) →
      (∀ i ∈ Q.indices, (Q.component i).ε = ε i ∧ (Q.component i).b = b i ∧ (Q.component i).M = M i) →
      (∀ i ∈ Q.indices, weightedH2Value p (Q.component i).q ≠ 0) →
      (∀ i ∈ Q.indices, ∀ᵐ x ∂weighted ρ,
        |weightedH2X p h.1.continuous s (Q.component i).q x| ≤ (Q.component i).M) →
      ∀ (y : ι → RoundDomain n),
      (∀ i ∈ Q.indices, weightedH2Value p (Q.component i).q = weightedH2X p h.1.continuous s (y i)) →
      ∀ (hT₁ : T ≤ 1), 4*T^(11/12:ℝ) ≤ Q.U →
      (2^57:ℝ)*Real.exp 1920000*T^30 ≤ 1 →
      ∀ (g : ℝ → Amb n → ℝ) (d : ℝ → Amb n → Amb n)
      (hG : ∀ t ∈ Ioc 0 T, VolumeHOne (g t) (d t)),
      Measurable (Function.uncurry g) → Measurable (Function.uncurry d) →
      (∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s Q.scale t → g t x = 0) →
      (∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s Q.scale t → d t x = 0) →
      ∀ K₃ : ℝ,
      (let Y := commonWeakCurlTrajectory hn h T 1 hT₁ (by norm_num) hG
       Integrable (fun t ↦ ‖Y (Real.log t)‖^2) (logTime T) ∧
       (∫ t,‖Y (Real.log t)‖^2 ∂logTime T) ≤ K₃) →
      let J t := ∫ x,currentFisher A (d t) Q.weight x ∂weighted ρ
      Integrable J (logTime T) →
      (∀ t ∈ Ioc 0 T, RankOne.DualBound t (fun x ↦ ρ x • A x (d t x))
        (Real.sqrt (Components.traceConstant C*s*J t))) →
      let H r x := 1-sharpHighMovingCutoff s (Real.exp r) (Q.scale (Real.exp r)) x
      let dH r x := -gradS (sharpHighMovingCutoff s (Real.exp r) (Q.scale (Real.exp r))) x
      let O := {r : ℝ | Real.exp r ≤ T}
      let ν := volume.restrict O
      let μ := volume.restrict (Ioi (1:ℝ))
      ∃ F₃ F₁ : ℝ → ℝ → ℝ, Measurable (Function.uncurry F₃) ∧ Measurable (Function.uncurry F₁) ∧
        (∀ (r : ℝ) (hr : r ∈ O),
          ∃ hV : VolumeHOne (Q.weight*H r)
              (fun x ↦ H r x • Transport.commonGradient Q x+Q.weight x • dH r x),
          ∀ z,
            let U := volumeHOneAngularJet (hG (Real.exp r) ⟨Real.exp_pos _,hr⟩)
            let V := volumeHOneAngularJet hV
            let κ := rotationTimeMixture hn 0 (singleMellinCap r z)
            F₃ z r = angularRankThreePair κ (angularCurlSource h U) (angularCurlSource h V) ∧
            F₁ z r = angularVectorPair κ (angularCurrentSource h U) (angularCurrentSource h V)) ∧
        let f (z : ℝ×ℝ) := (96/z.1^97)*(|F₃ z.1 z.2|+|F₁ z.1 z.2|)
        let G r := |∫ z,(96/z^97)*F₃ z r ∂μ|+|∫ z,(96/z^97)*F₁ z r ∂μ|
        let L i := commonBandLength 1 64*commonComponentGlobalCurlBudget Q T y i+
          s*(∫ x,(Q.component i).weight x ∂weighted ρ)
        let K₁ := 2*Components.traceConstant C*s*(∫ t,J t ∂logTime T)
        let L₁ := s*commonBandLength 1 64*(∫ x,commonFisherBase Q x ∂weighted ρ)+
          s*(∫ x,Q.weight x ∂weighted ρ)
        let K := Real.sqrt K₃*(∑ i ∈ Q.indices,D i*Real.sqrt (Q.c i)*Real.sqrt (L i))+
          D₁*Real.sqrt K₁*Real.sqrt L₁
        Integrable f (μ.prod ν) ∧ (∫ z,f z ∂μ.prod ν) ≤ K ∧ Integrable G ν ∧ (∫ r,G r ∂ν) ≤ K := by
  intro D D₁
  have hB₀ : 0 ≤ Components.radius c C := le_max_of_le_left (abs_nonneg _)
  obtain ⟨hD,hCurl⟩ := actual_common_curl_W16_with_shape_constants I ε b M hε hε₁ hb hM hB₀
  have hVE : D₁ = (actual_common_vector_W16.{u} hB₀).choose := by
    change commonW16VectorShape.{u} (Components.radius c C) = _
    rw [commonW16VectorShape,dite_eq_left hB₀]
  obtain ⟨hVpos,hVector⟩ := (actual_common_vector_W16.{u} hB₀).choose_spec
  have hD₁ : 0 < D₁ := hVE ▸ hVpos
  rw [← hVE] at hVector
  refine ⟨hD,hD₁,?_⟩
  intro n hn hn₂ ρ A p h s T Q B hI hCoeff hShape hq₀ hXq y hY hT₁ hTime hShort
    g d hG hgm hdm hgS hdS K₃ hK₃ J hJI hJD H dH O ν μ
  obtain ⟨Z₃,hZ₃m,hZ₃s,hZ₃p,hZ₃N,hZ₃B⟩ := common_W16_central_curl B hT₁ hG hgm hdm hgS hdS K₃ hK₃
  obtain ⟨Z₁,hZ₁m,hZ₁s,hZ₁w,hZ₁p,hZ₁N,hZ₁B⟩ := common_W16_central_vector B hG hdm hdS hJI hJD
  obtain ⟨F₃,hF₃,hF₃p,hI₃,hB₃⟩ := hCurl hn hn₂ Q B.hs hI hCoeff hShape hq₀ hXq y hY
    B.hT hT₁ B.hU hTime hShort Z₃ hZ₃m
    (fun r hr F hF ↦ hZ₃s r hr F fun x hx ↦ hF x ⟨hx.1,hx.2.trans (le_max_left _ _)⟩) hZ₃N
  obtain ⟨F₁,hF₁,hF₁p,hI₁,hB₁,_,_⟩ := hVector hn Q B.hs B.hT hT₁ B.hU hTime hShort Z₁ hZ₁m
    (fun r hr F hF ↦ hZ₁s r hr F fun x hx ↦ hF x ⟨hx.1,hx.2.trans (le_max_left _ _)⟩) hZ₁N
  refine ⟨F₃,F₁,hF₃,hF₁,?_,?_⟩
  · intro r hr
    obtain ⟨hV,hP₃⟩ := hF₃p r hr
    obtain ⟨hV₁,hP₁⟩ := hF₁p r hr
    exact ⟨hV,fun z ↦ ⟨hP₃ (hG _ ⟨Real.exp_pos _,hr⟩) (hZ₃p r hr) z,
      hP₁ (hG _ ⟨Real.exp_pos _,hr⟩) (hZ₁w r hr) (hZ₁p r hr) z⟩⟩
  · have hPairI : Integrable (fun z : ℝ×ℝ ↦ (96/z.1^97)*(|F₃ z.1 z.2|+|F₁ z.1 z.2|)) (μ.prod ν) := by
      exact (hI₃.add hI₁).congr (ae_of_all _ fun z ↦
        (mul_add (96/z.1^97) |F₃ z.1 z.2| |F₁ z.1 z.2|).symm)
    let f (z : ℝ×ℝ) := (96/z.1^97)*(|F₃ z.1 z.2|+|F₁ z.1 z.2|)
    let G r := |∫ z,(96/z^97)*F₃ z r ∂μ|+|∫ z,(96/z^97)*F₁ z r ∂μ|
    let L i := commonBandLength 1 64*commonComponentGlobalCurlBudget Q T y i+
      s*(∫ x,(Q.component i).weight x ∂weighted ρ)
    let K₁ := 2*Components.traceConstant C*s*(∫ t,J t ∂logTime T)
    let L₁ := s*commonBandLength 1 64*(∫ x,commonFisherBase Q x ∂weighted ρ)+
      s*(∫ x,Q.weight x ∂weighted ρ)
    let K := Real.sqrt K₃*(∑ i ∈ Q.indices,D i*Real.sqrt (Q.c i)*Real.sqrt (L i))+
      D₁*Real.sqrt K₁*Real.sqrt L₁
    change Integrable f (μ.prod ν) ∧ (∫ z,f z ∂μ.prod ν) ≤ K ∧ Integrable G ν ∧ (∫ r,G r ∂ν) ≤ K
    have hB₃' := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hZ₃B)
      (Finset.sum_nonneg (fun i hi ↦ mul_nonneg (mul_nonneg (hD i (hI ▸ hi)).le (Real.sqrt_nonneg (Q.c i))) (Real.sqrt_nonneg (L i))))
    have hB₁' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hZ₁B) hD₁.le) (Real.sqrt_nonneg L₁)
    have hFB : (∫ z,f z ∂μ.prod ν) ≤ K := by
      unfold f K
      simp_rw [mul_add]
      rw [integral_add hI₃ hI₁]
      exact add_le_add (hB₃.trans hB₃') (hB₁.trans hB₁')
    have hg := w16_mellin_jensen ν hF₃ hF₁ hPairI
    refine ⟨hPairI,hFB,hg.1,hg.2.trans ?_⟩
    rw [integral_prod f hPairI] at hFB
    simpa only [f,integral_const_mul] using hFB


set_option maxHeartbeats 2400000 in
/-- The common form of W16 for the two actual angular sources. The central
volume jet and the retained high endpoint are the same for both ranks. -/
theorem actual_common_W16 {ι : Type*} (I : Finset ι) (ε b M : ι → ℝ) (c C : ℝ)
    (hε : ∀ i ∈ I, 0 < ε i) (hε₁ : ∀ i ∈ I, ε i ≤ 1)
    (hb : ∀ i ∈ I, 0 < b i) (hM : ∀ i ∈ I, 0 ≤ M i) :
    ∃ (D : ι → ℝ) (D₁ : ℝ), (∀ i ∈ I, 0 < D i) ∧ 0 < D₁ ∧
      ∀ {n : ℕ} (hn : 0 < n) (hn₂ : 2 ≤ n) {ρ : Amb n → ℝ} {A : Amb n → End n}
      {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s T : ℝ}
      (Q : CommonPhysicalSources hn p h s ι) (B : Transport.Range Q c C T) (hI : Q.indices = I),
      (∀ i ∈ Q.indices, Q.c i ≤ 1) →
      (∀ i ∈ Q.indices, (Q.component i).ε = ε i ∧ (Q.component i).b = b i ∧ (Q.component i).M = M i) →
      (∀ i ∈ Q.indices, weightedH2Value p (Q.component i).q ≠ 0) →
      (∀ i ∈ Q.indices, ∀ᵐ x ∂weighted ρ,
        |weightedH2X p h.1.continuous s (Q.component i).q x| ≤ (Q.component i).M) →
      ∀ (y : ι → RoundDomain n),
      (∀ i ∈ Q.indices, weightedH2Value p (Q.component i).q = weightedH2X p h.1.continuous s (y i)) →
      ∀ (hT₁ : T ≤ 1), 4*T^(11/12:ℝ) ≤ Q.U →
      (2^57:ℝ)*Real.exp 1920000*T^30 ≤ 1 →
      ∀ (g : ℝ → Amb n → ℝ) (d : ℝ → Amb n → Amb n)
      (hG : ∀ t ∈ Ioc 0 T, VolumeHOne (g t) (d t)),
      Measurable (Function.uncurry g) → Measurable (Function.uncurry d) →
      (∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s Q.scale t → g t x = 0) →
      (∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s Q.scale t → d t x = 0) →
      ∀ K₃ : ℝ,
      (let Y := commonWeakCurlTrajectory hn h T 1 hT₁ (by norm_num) hG
       Integrable (fun t ↦ ‖Y (Real.log t)‖^2) (logTime T) ∧
       (∫ t,‖Y (Real.log t)‖^2 ∂logTime T) ≤ K₃) →
      let J t := ∫ x,currentFisher A (d t) Q.weight x ∂weighted ρ
      Integrable J (logTime T) →
      (∀ t ∈ Ioc 0 T, RankOne.DualBound t (fun x ↦ ρ x • A x (d t x))
        (Real.sqrt (Components.traceConstant C*s*J t))) →
      let H r x := 1-sharpHighMovingCutoff s (Real.exp r) (Q.scale (Real.exp r)) x
      let dH r x := -gradS (sharpHighMovingCutoff s (Real.exp r) (Q.scale (Real.exp r))) x
      let O := {r : ℝ | Real.exp r ≤ T}
      let ν := volume.restrict O
      let μ := volume.restrict (Ioi (1:ℝ))
      ∃ F₃ F₁ : ℝ → ℝ → ℝ, Measurable (Function.uncurry F₃) ∧ Measurable (Function.uncurry F₁) ∧
        (∀ (r : ℝ) (hr : r ∈ O),
          ∃ hV : VolumeHOne (Q.weight*H r)
              (fun x ↦ H r x • Transport.commonGradient Q x+Q.weight x • dH r x),
          ∀ z,
            let U := volumeHOneAngularJet (hG (Real.exp r) ⟨Real.exp_pos _,hr⟩)
            let V := volumeHOneAngularJet hV
            let κ := rotationTimeMixture hn 0 (singleMellinCap r z)
            F₃ z r = angularRankThreePair κ (angularCurlSource h U) (angularCurlSource h V) ∧
            F₁ z r = angularVectorPair κ (angularCurrentSource h U) (angularCurrentSource h V)) ∧
        let f (z : ℝ×ℝ) := (96/z.1^97)*(|F₃ z.1 z.2|+|F₁ z.1 z.2|)
        let G r := |∫ z,(96/z^97)*F₃ z r ∂μ|+|∫ z,(96/z^97)*F₁ z r ∂μ|
        let L i := commonBandLength 1 64*commonComponentGlobalCurlBudget Q T y i+
          s*(∫ x,(Q.component i).weight x ∂weighted ρ)
        let K₁ := 2*Components.traceConstant C*s*(∫ t,J t ∂logTime T)
        let L₁ := s*commonBandLength 1 64*(∫ x,commonFisherBase Q x ∂weighted ρ)+
          s*(∫ x,Q.weight x ∂weighted ρ)
        let K := Real.sqrt K₃*(∑ i ∈ Q.indices,D i*Real.sqrt (Q.c i)*Real.sqrt (L i))+
          D₁*Real.sqrt K₁*Real.sqrt L₁
        Integrable f (μ.prod ν) ∧ (∫ z,f z ∂μ.prod ν) ≤ K ∧ Integrable G ν ∧ (∫ r,G r ∂ν) ≤ K := by
  obtain ⟨hD,hD₁,hData⟩ := actual_common_W16_with_shape_constants I ε b M c C hε hε₁ hb hM
  exact ⟨_,_,hD,hD₁,hData⟩

end YauGap.Geometry
