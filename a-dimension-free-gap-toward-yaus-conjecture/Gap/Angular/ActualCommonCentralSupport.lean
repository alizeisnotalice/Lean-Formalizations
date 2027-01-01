module

public import Gap.Angular.ActualCommonCentralJet
public import Gap.Angular.CommonPrimitiveComparison

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Transport

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- Common central source trajectory in the actual volume graph with joint
Borel representatives and both support conditions in the fixed common
scale band. -/
theorem actual_common_central_supported_jet (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {T a b : ℝ} (hTU : 2*T ≤ Q.U) (ha : 0 < a) (hab : a ≤ b)
    (hCen : ∀ t ∈ Ioc 0 T, (a/4)*s ≤ scaleCeiling s t/(2^52 : ℝ))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f)
    (hSupp : ∀ r ∉ Icc a b, f r = 0) :
    ∃ (g : ℝ → Amb n → ℝ) (d : ℝ → Amb n → Amb n),
      Measurable (Function.uncurry g) ∧ Measurable (Function.uncurry d) ∧
      (∀ t ∈ Ioc 0 T, VolumeHOne (g t) (d t)) ∧
      (∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, x ∉ centralBand (a/4) (96*b) s Q.scale t →
        g t x = 0 ∧ d t x = 0) ∧
      ∀ t ∈ Ioc 0 T,
        let V x := scalePrimitive Q.scale t x/s
        let H x := f (V x)
        let dH x := deriv f (V x) • (s⁻¹ • scalePrimitiveGradient Q.scale t x)
        (g t =ᵐ[weighted ρ] fun x ↦ Q.weight x*H x) ∧
        (d t =ᵐ[weighted ρ] fun x ↦ H x • commonGradient Q x+Q.weight x • dH x) := by
  obtain ⟨g,d,hgm,hdm,hG⟩ := actual_common_central_jet_borel Q hs hf hfC
  have hTime (t : ℝ) (ht : t ∈ Ioc 0 T) : 2*t ≤ Q.U := by linarith only [hTU,ht.2]
  refine ⟨g,d,hgm,hdm,(fun t ht ↦ (hG t ht.1 (hTime t ht)).1),?_,fun t ht ↦ (hG t ht.1 (hTime t ht)).2⟩
  intro t ht
  obtain ⟨hG',hV,hD⟩ := hG t ht.1 (hTime t ht)
  filter_upwards [hV,hD,h.2.2.1.2.1] with x hx hy hR hOut
  have hF := actual_common_primitive_cutoff_support Q hs ht.1 (hTime t ht) ha hab (hCen t ht) hf hSupp hR hOut
  refine ⟨?_,?_⟩
  · rw [hx,hF.1,mul_zero]
  · rw [hy,hF.1,hF.2,zero_smul,zero_smul,smul_zero,zero_add]

end YauGap.Geometry
