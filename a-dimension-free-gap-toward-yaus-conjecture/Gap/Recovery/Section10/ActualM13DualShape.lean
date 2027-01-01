module

public import Gap.Angular.CommonW16CentralCurl
public import Gap.Recovery.Section10.ActualM13FractionShape
public import Gap.Angular.CommonAngleVectorFraction

open MeasureTheory Filter Set InnerProductSpace
open scoped InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Endpoint YauGap.Recovery

set_option maxHeartbeats 2400000 in
/-- The two actual common dual pairings at a fixed positive short fraction.
The same physical endpoints and constant work for all fractions at most one. -/
theorem actual_common_angle_fraction_dual_shape.{u} (c C : ℝ):
    ∃ d : ℝ→ℝ→ℝ→ℝ,∃ D₁ : ℝ,(∀ ε b M,0<d ε b M) ∧ 0<D₁ ∧
      ∀ {ι : Type u} (I : Finset ι) (ε b M : ι → ℝ)
    (hε : ∀ i ∈ I, 0 < ε i) (hε₁ : ∀ i ∈ I, ε i ≤ 1)
    (hb : ∀ i ∈ I, 0 < b i) (hM : ∀ i ∈ I, 0 ≤ M i),
      let D i:=d (ε i) (b i) (M i)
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
      ∀ (hT₁ : T ≤ 1), 4*T ≤ Q.U →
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
      ∀ (η : ℝ), η ∈ Ioc 0 1 →
      ∃ F₃ F₁ : ℝ → ℝ, Measurable F₃ ∧ Measurable F₁ ∧
        (∀ (r : ℝ) (hr : r ∈ O),
          ∃ hV : VolumeHOne (Q.weight*H r)
              (fun x ↦ H r x • Transport.commonGradient Q x+Q.weight x • dH r x),
          let U := volumeHOneAngularJet (hG (Real.exp r) ⟨Real.exp_pos _,hr⟩)
          let V := volumeHOneAngularJet hV
          let κ := rotationTimeMixture hn 0 (η*Real.exp r)
          F₃ r = angularRankThreePair κ (angularCurlSource h U) (angularCurlSource h V) ∧
          F₁ r = angularVectorPair κ (angularCurrentSource h U) (angularCurrentSource h V)) ∧
        let G r := |F₃ r|+|F₁ r|
        let L i := commonBandLength 1 64*commonComponentGlobalCurlBudget Q T y i+
          s*(∫ x,(Q.component i).weight x ∂weighted ρ)
        let K₁ := 2*Components.traceConstant C*s*(∫ t,J t ∂logTime T)
        let L₁ := s*commonBandLength 1 64*(∫ x,commonFisherBase Q x ∂weighted ρ)+
          s*(∫ x,Q.weight x ∂weighted ρ)
        let K := Real.sqrt K₃*(∑ i ∈ Q.indices,D i*Real.sqrt (Q.c i)*Real.sqrt (L i))+
          D₁*Real.sqrt K₁*Real.sqrt L₁
        Integrable G ν ∧ (∫ r,G r ∂ν) ≤ K := by
  have hB₀ : 0 ≤ Components.radius c C := le_max_of_le_left (abs_nonneg _)
  obtain ⟨dc,hdc,hCurl⟩ := actual_common_curl_fraction_shape.{u} hB₀
  obtain ⟨D₁,hD₁,hVector⟩ := actual_common_vector_fraction hB₀
  refine ⟨dc,D₁,hdc,hD₁,?_⟩
  intro ι I ε b M hε hε₁ hb hM D n hn hn₂ ρ A p h s T Q B hI hCoeff hShape hq₀ hXq y hY hT₁ hTime hShort
    g d hG hgm hdm hgS hdS K₃ hK₃ J hJI hJD H dH O ν η hη
  obtain ⟨Z₃,hZ₃m,hZ₃s,hZ₃p,hZ₃N,hZ₃B⟩ := common_W16_central_curl B hT₁ hG hgm hdm hgS hdS K₃ hK₃
  obtain ⟨Z₁,hZ₁m,hZ₁s,hZ₁w,hZ₁p,hZ₁N,hZ₁B⟩ := common_W16_central_vector B hG hdm hdS hJI hJD
  obtain ⟨F₃,hF₃,hF₃p,hI₃,hB₃⟩ := hCurl I ε b M hε hε₁ hb hM hn hn₂ Q B.hs hI hCoeff hShape hq₀ hXq y hY
    B.hT hT₁ B.hU hTime hShort Z₃ hZ₃m
    (fun r hr F hF ↦ hZ₃s r hr F fun x hx ↦ hF x ⟨hx.1,hx.2.trans (le_max_left _ _)⟩) hZ₃N η hη
  obtain ⟨F₁,hF₁,hF₁p,hI₁,hB₁⟩ := hVector hn Q B.hs B.hT hT₁ B.hU hTime hShort Z₁ hZ₁m
    (fun r hr F hF ↦ hZ₁s r hr F fun x hx ↦ hF x ⟨hx.1,hx.2.trans (le_max_left _ _)⟩) hZ₁N η hη
  refine ⟨F₃,F₁,hF₃,hF₁,?_,?_⟩
  · intro r hr
    obtain ⟨hV,hP₃⟩ := hF₃p r hr
    obtain ⟨hV₁,hP₁⟩ := hF₁p r hr
    exact ⟨hV,hP₃ (hG _ ⟨Real.exp_pos _,hr⟩) (hZ₃p r hr),
      hP₁ (hG _ ⟨Real.exp_pos _,hr⟩) (hZ₁w r hr) (hZ₁p r hr)⟩
  · let G r := |F₃ r|+|F₁ r|
    let L i := commonBandLength 1 64*commonComponentGlobalCurlBudget Q T y i+
      s*(∫ x,(Q.component i).weight x ∂weighted ρ)
    let K₁ := 2*Components.traceConstant C*s*(∫ t,J t ∂logTime T)
    let L₁ := s*commonBandLength 1 64*(∫ x,commonFisherBase Q x ∂weighted ρ)+
      s*(∫ x,Q.weight x ∂weighted ρ)
    let K := Real.sqrt K₃*(∑ i ∈ Q.indices,D i*Real.sqrt (Q.c i)*Real.sqrt (L i))+
      D₁*Real.sqrt K₁*Real.sqrt L₁
    change Integrable G ν ∧ (∫ r,G r ∂ν) ≤ K
    have hB₃' := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hZ₃B)
      (Finset.sum_nonneg (s:=Q.indices) (fun i hi ↦ mul_nonneg (mul_nonneg (hdc (ε i) (b i) (M i)).le (Real.sqrt_nonneg (Q.c i))) (Real.sqrt_nonneg (L i))))
    have hB₁' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hZ₁B) hD₁.le) (Real.sqrt_nonneg L₁)
    refine ⟨hI₃.add hI₁,?_⟩
    unfold G K
    rw [integral_add hI₃ hI₁]
    exact add_le_add (hB₃.trans hB₃') (hB₁.trans hB₁')

end YauGap.Geometry
