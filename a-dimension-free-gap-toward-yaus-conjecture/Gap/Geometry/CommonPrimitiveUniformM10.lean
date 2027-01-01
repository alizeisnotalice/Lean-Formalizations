module

public import Gap.Geometry.CommonPrimitiveUniformAssembly
public import Gap.Angular.UniformCommonPrimitiveCurl

/-! # True common cumulative source with coefficients uniform over physical inputs -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace YauGap.Geometry

set_option maxHeartbeats 1600000 in
theorem actual_common_primitive_curl_uniform {ι : Type*} (I : Finset ι) (ε B₀ M₀ : ι → ℝ)
    (hε : ∀ i ∈ I, 0 < ε i) (hε₁ : ∀ i ∈ I, ε i ≤ 1)
    (hb : ∀ i ∈ I, 0 < B₀ i) (hM : ∀ i ∈ I, 0 ≤ M₀ i)
    {c ci Ci C a b : ℝ} (hc : 0 < c) (hci : c < ci) (hCi : Ci < C)
    (ha : 0 < a) (hab : a ≤ b) (hia : ci ≤ a/4) (hib : 96*b ≤ Ci)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφB : ∀ r, |φ r| ≤ 1)
    (hφS : ∀ r ∉ Icc ci Ci, φ r = 0) (hφI : ∀ r ∈ Icc (a/4) (96*b), φ r = 1)
    {L : ℝ} (hL : 0 ≤ L) (hφD : ∀ r, |deriv φ r| ≤ L)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f) (hF : ∀ r, |f r| ≤ 1)
    (hSupp : ∀ r ∉ Icc a b, f r = 0) {Lf : ℝ} (hLf : 0 ≤ Lf) (hfD : ∀ r, |deriv f r| ≤ Lf) :
    ∃ D : ι → ℝ, (∀ i ∈ I, 0 ≤ D i) ∧
    ∀ {n : ℕ} (_hn₂ : 2 ≤ n) (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
      {s T : ℝ} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A}
      (S : CommonPhysicalSources hn p pair s ι) (_R : Transport.Range S c C T) (hT₁ : T ≤ 1),
    S.indices = I → (∀ i ∈ S.indices, S.c i ≤ 1) →
    (∀ i ∈ S.indices, (S.component i).ε = ε i ∧ (S.component i).b = B₀ i ∧ (S.component i).M = M₀ i) →
    (∀ i ∈ S.indices, weightedH2Value p (S.component i).q ≠ 0) →
    (∀ i ∈ S.indices, ∀ᵐ x ∂weighted ρ, |weightedH2X p pair.1.continuous s (S.component i).q x| ≤
      (S.component i).M) →
    ∀ (y : ι → RoundDomain n),
    (∀ i ∈ S.indices, weightedH2Value p (S.component i).q = weightedH2X p pair.1.continuous s (y i)) →
    let H t x := f (scalePrimitive S.scale t x/s)
    let dH t x := deriv f (scalePrimitive S.scale t x/s) • (s⁻¹ • scalePrimitiveGradient S.scale t x)
    let M t := ∫ x in centralBand c C s S.scale t,commonCutoffRootCost S (dH t) x ∂weighted ρ
    ∃ (g : ℝ → Amb n → ℝ) (d : ℝ → Amb n → Amb n)
      (hG : ∀ t ∈ Ioc 0 T, VolumeHOne (g t) (d t)),
      Measurable (Function.uncurry g) ∧ Measurable (Function.uncurry d) ∧
      (∀ t x, x ∉ centralBand (a/4) (96*b) s S.scale t → g t x = 0 ∧ d t x = 0) ∧
      (∀ t ∈ Ioc 0 T, (g t =ᵐ[weighted ρ] fun x => S.weight x*H t x) ∧
        (d t =ᵐ[weighted ρ] fun x => H t x • Transport.commonGradient S x+S.weight x • dH t x)) ∧
      Integrable M (logTime T) ∧
      (let J t := ∫ x,currentFisher A (d t) S.weight x ∂weighted ρ
       Integrable J (logTime T) ∧
        (∫ t,J t ∂logTime T) ≤ 2*commonBandLength c C*
          (∑ i ∈ S.indices,S.c i*(∫ x,componentFisherBase (S.component i) x ∂weighted ρ))+
            2*(∫ t,M t ∂logTime T) ∧
        ∀ t ∈ Ioc 0 T, ∀ h ∈ Ioc (0:ℝ) 1,
          RankOne.DualBound (h*t) (fun x => ρ x • A x (d t x))
            (Real.sqrt (Components.traceConstant C*s*h^(49/100 : ℝ)*J t))) ∧
      ∀ (h : ℝ) (hh : h ∈ Ioc 0 1),
      let F := commonWeakCurlTrajectory hn pair T h hT₁ hh hG
      let Q t := ‖F (Real.log t)‖^2
      Integrable Q (logTime T) ∧
      (∫ t,Q t ∂logTime T) ≤ 2*commonBandLength c C*(1+C)*
        (∑ i ∈ S.indices,Real.sqrt (S.c i)*Real.sqrt (D i)*Real.sqrt (commonComponentGlobalCurlBudget S T y i))^2+
        8*Components.traceConstant C*s*h^(49/100 : ℝ)*(∫ t,M t ∂logTime T) := by
  classical
  have hLocal (i : ι) (hi : i ∈ I) := actual_common_primitive_component_curl_uniform
    (hε i hi) (hε₁ i hi) (hb i hi) (hM i hi) hc hci hCi ha hab hia hib
    hφ hφB hφS hφI hL hφD hf hfC hF hSupp hfD
  choose D' hD' hEst using hLocal
  let D i := if hi : i ∈ I then D' i hi else 0
  have hD (i : ι) (hi : i ∈ I) : 0 ≤ D i := by
    simpa only [D,dite_eq_left hi] using hD' i hi
  refine ⟨D,hD,?_⟩
  intro n hn₂ hn ρ A s T p pair S R hT₁ hI hCoeff hShape hq₀ hXq y hY
  have hI' (i : ι) (hi : i ∈ S.indices) : i ∈ I := hI ▸ hi
  refine actual_common_primitive_curl_with_coefficients R hT₁ ha hab (hci.le.trans hia) (hib.trans hCi.le)
    hf hfC hF hSupp hLf hfD y D (fun i hi => hD i (hI' i hi)) hY ?_
  intro t ht i hi F
  obtain ⟨hε',hb',hM'⟩ := hShape i hi
  simpa only [D,dite_eq_left (hI' i hi),commonComponentBandCurlBudget] using
    hEst i (hI' i hi) hn hn₂ S R hi (hCoeff i hi) hε' hb' hM' (hq₀ i hi) (hXq i hi) (y i) ht (ht.2.trans hT₁) F

end YauGap.Geometry
