module

public import Gap.Angular.ActualCommonCentralSupport
public import Gap.Geometry.CommonPhysicalTensorTrace

/-! # Joint Borel representatives with literal common central support -/

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace YauGap.Selection YauGap.Moving
  YauGap.Recovery YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s T a b : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1000000 in
theorem actual_common_central_physical_jet (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    (hTU : 2*T ≤ S.U) (ha : 0 < a) (hab : a ≤ b)
    (hCen : ∀ t ∈ Ioc 0 T, (a/4)*s ≤ scaleCeiling s t/(2^52 : ℝ))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f)
    (hSupp : ∀ r ∉ Icc a b, f r = 0) :
    ∃ (g : ℝ → Amb n → ℝ) (d : ℝ → Amb n → Amb n),
      Measurable (Function.uncurry g) ∧ Measurable (Function.uncurry d) ∧
      (∀ t ∈ Ioc 0 T, VolumeHOne (g t) (d t)) ∧
      (∀ t x, x ∉ centralBand (a/4) (96*b) s S.scale t → g t x = 0 ∧ d t x = 0) ∧
      ∀ t ∈ Ioc 0 T,
        let V x := scalePrimitive S.scale t x/s
        let H x := f (V x)
        let dH x := deriv f (V x) • (s⁻¹ • scalePrimitiveGradient S.scale t x)
        (g t =ᵐ[weighted ρ] (fun x => S.weight x*H x)) ∧
        (d t =ᵐ[weighted ρ] (fun x => H x • Transport.commonGradient S x+S.weight x • dH x)) := by
  obtain ⟨g,d,hg,hd,hG,hBand,hPhys⟩ :=
    actual_common_central_supported_jet S hs hTU ha hab hCen hf hfC hSupp
  let D := {q : ℝ × Amb n | q.2 ∈ centralBand (a/4) (96*b) s S.scale q.1}
  let v : ℝ × Amb n → ℝ := Function.uncurry S.scale
  have hv : Measurable v := S.scale_joint_measurable hs.le
  have hD : MeasurableSet D := (measurableSet_le measurable_const hv).inter (measurableSet_le hv measurable_const)
  let g' (t : ℝ) (x : Amb n) := D.indicator (Function.uncurry g) (t,x)
  let d' (t : ℝ) (x : Amb n) := D.indicator (Function.uncurry d) (t,x)
  have hRep (t : ℝ) (ht : t ∈ Ioc 0 T) :
      g t =ᵐ[weighted ρ] g' t ∧ d t =ᵐ[weighted ρ] d' t := by
    have hStep : ∀ᵐ x ∂weighted ρ, g t x = g' t x ∧ d t x = d' t x := by
      filter_upwards [hBand t ht] with x hx
      change g t x = D.indicator (Function.uncurry g) (t,x) ∧ d t x = D.indicator (Function.uncurry d) (t,x)
      by_cases hI : x ∈ centralBand (a/4) (96*b) s S.scale t
      · exact ⟨(Set.indicator_of_mem (show (t,x) ∈ D from hI) (Function.uncurry g)).symm,
          (Set.indicator_of_mem (show (t,x) ∈ D from hI) (Function.uncurry d)).symm⟩
      · rw [Set.indicator_of_notMem (show (t,x) ∉ D from hI),Set.indicator_of_notMem (show (t,x) ∉ D from hI)]
        exact hx hI
    exact ⟨hStep.mono fun _ hx => hx.1,hStep.mono fun _ hx => hx.2⟩
  refine ⟨g',d',hg.indicator hD,hd.indicator hD,?_,?_,?_⟩
  · intro t ht
    have hAC : round n ≪ weighted ρ := Measure.absolutelyContinuous_of_le_smul p.le_weighted
    exact volumeHOne_congr_ae (hG t ht) (hAC (hRep t ht).1) (hAC (hRep t ht).2)
  · intro t x hx
    change D.indicator (Function.uncurry g) (t,x) = 0 ∧ D.indicator (Function.uncurry d) (t,x) = 0
    rw [Set.indicator_of_notMem (show (t,x) ∉ D from hx),Set.indicator_of_notMem (show (t,x) ∉ D from hx)]
    exact ⟨rfl,rfl⟩
  · intro t ht
    exact ⟨(hRep t ht).1.symm.trans (hPhys t ht).1,(hRep t ht).2.symm.trans (hPhys t ht).2⟩

end YauGap.Geometry
