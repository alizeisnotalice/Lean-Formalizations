module

public import Gap.Angular.ActualCommonWeightHOne
public import Gap.Core.Transport.CutMeasure

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Transport

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- The true common (W f(V_t/s)) and its product derivative have jointly
Borel representatives whose time sections belong to the true round volume
graph throughout the positive time strip. -/
theorem actual_common_central_jet_borel (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f) :
    ∃ (g : ℝ → Amb n → ℝ) (d : ℝ → Amb n → Amb n),
      Measurable (Function.uncurry g) ∧ Measurable (Function.uncurry d) ∧
      ∀ t > 0, 2*t ≤ Q.U →
        let V x := scalePrimitive Q.scale t x/s
        let H x := f (V x)
        let dH x := deriv f (V x) • (s⁻¹ • scalePrimitiveGradient Q.scale t x)
        VolumeHOne (g t) (d t) ∧
        (g t =ᵐ[weighted ρ] fun x ↦ Q.weight x*H x) ∧
        (d t =ᵐ[weighted ρ] fun x ↦ H x • commonGradient Q x+Q.weight x • dH x) := by
  let τ := weighted ρ
  let μ := round n
  let V (z : ℝ × Amb n) := scalePrimitive Q.scale z.1 z.2/s
  let H (z : ℝ × Amb n) := f (V z)
  let DV (z : ℝ × Amb n) := if z.1 ≤ Q.U then s⁻¹ • scalePrimitiveGradient Q.scale z.1 z.2 else 0
  let DH (z : ℝ × Amb n) := deriv f (V z) • DV z
  obtain ⟨hVm,hDVm⟩ := common_primitive_borel Q hs
  have hHm : Measurable H := hf.continuous.measurable.comp hVm
  have hfd : Continuous (deriv f) := ((show ContDiff ℝ ((∞ : ℕ∞ω)+1) f by simpa using hf).deriv').continuous
  have hDHm : Measurable DH := (hfd.measurable.comp hVm).smul hDVm
  have hW := (Q.weight_bounded hs.le).2.1.aemeasurable
  have hD := (commonGradient_measurable Q).aemeasurable
  let W₀ := hW.mk Q.weight
  let D₀ := hD.mk (commonGradient Q)
  let g t x := W₀ x*H (t,x)
  let d t x := H (t,x) • D₀ x+W₀ x • DH (t,x)
  have hgm : Measurable (Function.uncurry g) := (hW.measurable_mk.comp measurable_snd).mul hHm
  have hdm : Measurable (Function.uncurry d) :=
    (hHm.smul (hD.measurable_mk.comp measurable_snd)).add ((hW.measurable_mk.comp measurable_snd).smul hDHm)
  refine ⟨g,d,hgm,hdm,?_⟩
  intro t ht htU
  have hWg : Q.weight =ᵐ[τ] W₀ := hW.ae_eq_mk
  have hDg : commonGradient Q =ᵐ[τ] D₀ := hD.ae_eq_mk
  have hg : g t =ᵐ[τ] fun x ↦ Q.weight x*f (V (t,x)) := hWg.mono fun x hx ↦ by
    change W₀ x*H (t,x) = Q.weight x*f (V (t,x))
    rw [← hx]
  have hd : d t =ᵐ[τ] fun x ↦ f (V (t,x)) • commonGradient Q x+
      Q.weight x • (deriv f (V (t,x)) • (s⁻¹ • scalePrimitiveGradient Q.scale t x)) := by
    filter_upwards [hWg,hDg] with x hx hy
    change H (t,x) • D₀ x+W₀ x • (deriv f (V (t,x)) • DV (t,x)) = _
    rw [← hx,← hy,show DV (t,x) = s⁻¹ • scalePrimitiveGradient Q.scale t x from ite_eq_left (by linarith)]
  have hSource := (actual_common_central_weight_HOne Q hs ht htU hf hfC).2
  have hab : μ ≪ τ := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  exact ⟨volumeHOne_congr_ae hSource (hab hg.symm) (hab hd.symm),hg,hd⟩

end YauGap.Geometry
