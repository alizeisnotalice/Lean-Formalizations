module
public import R532.ActualCrossingPhysicalBounds

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

theorem actualCrossingPhysical_weighted_weak {α x b:ℝ}(hα:0<α)(hα1:α<1)(hx:2<x)(hxb:x<b)(hb3:b<3)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2})
    (B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B):
    ∃W:ℝ≥0∞,W≠⊤∧∀(T:ℝ→ℝ)(hT:Measurable T),(∀z,|T z|≤1)→
      ∀(E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)(I:Finset ℕ),
      ActualLorentzWeak
        (actualWeightedOperator I (3/2-α) ((α-1)/2)
          (actualCrossingPhysicalOperatorFamily α T hT χ hχ.continuous.measurable hs E hE hEV B hB hχB)) x W:=by
  obtain ⟨P⟩:=actualCrossingPhysicalBounds_exists hα hα1 (hx.trans hxb) hb3 χ hχ hs
  refine ⟨P.weakConstant x,ENNReal.ofReal_ne_top,?_⟩
  intro T hT ht E hE hEV I
  let G:=P.family hα1 hx hxb T hT ht E hE hEV B hB hχB
  have hv:G.v=actualCrossingV x:=actualCrossingTheta_v hx hxb
  have hg:G.v⁻¹<G.p:=by
    rw [hv]
    change (actualCrossingV x)⁻¹<actualCrossingDual x
    exact actualCrossingV_gap hx (hxb.trans hb3)
  have hW:ENNReal.ofReal (G.adjointSumConstant^G.p⁻¹)=P.weakConstant x:=
    P.family_constant hα1 hx hxb T hT ht E hE hEV B hB hχB
  rw [←hW]
  let A:=actualCrossingPhysicalOperatorFamily α T hT χ hχ.continuous.measurable hs E hE hEV B hB hχB
  have hPa:G.p.HolderConjugate x:=(actualCrossingDual_hc (by linarith:1<x)).symm
  have hV:1-G.v=actualCrossingOutputInv x:=by rw [hv];unfold actualCrossingV actualCrossingOutputInv;ring
  have hS:G.s=(α-1)/2+(3/2-α)/x:=by
    change actualCrossingOrder α x=_
    unfold actualCrossingOrder
    ring
  have hA:∀j:ℕ,G.B j=(2:ℝ)^(-(j:ℝ)*G.s)•A j:=fun j=>rfl
  exact actualWeighted_weak G hg I hPa hV A hS hA

theorem actualCrossingPhysical_weighted_lorentz {α p:ℝ}(hα:0<α)(hα1:α<1)(hp:2<p)(hp3:p<3)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2})
    (B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B):
    ∃K:ℝ≥0∞,K≠⊤∧∀(T:ℝ→ℝ)(hT:Measurable T),(∀z,|T z|≤1)→
      ∀(E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)(I:Finset ℕ),
      ∀u:ActualWeightedL2 I (3/2-α),
      MemLp (u:ActualInputSpace I→ℂ) (ENNReal.ofReal p) (actualInputMeasure I (3/2-α))→
      actualLorentzPower volume (actualWeightedOperator I (3/2-α) ((α-1)/2)
          (actualCrossingPhysicalOperatorFamily α T hT χ hχ.continuous.measurable hs E hE hEV B hB hχB) u:ℝ→ℂ) p≤
        K*(∫⁻x,‖u x‖ₑ^p∂actualInputMeasure I (3/2-α)):=by
  let b:ℝ:=(p+3)/2
  let x₀:ℝ:=(p+2)/2
  let x₁:ℝ:=(p+b)/2
  have hx₀:2<x₀:=by dsimp[x₀];linarith
  have hx₁:2<x₁:=by dsimp[x₁,b];linarith
  have hx₀p:x₀<p:=by dsimp[x₀];linarith
  have hpx₁:p<x₁:=by dsimp[x₁,b];linarith
  have hb3:b<3:=by dsimp[b];linarith
  have hxb₀:x₀<b:=by dsimp[x₀,b];linarith
  have hxb₁:x₁<b:=by dsimp[x₁,b];linarith
  obtain ⟨W₀,hW₀,H₀⟩:=actualCrossingPhysical_weighted_weak hα hα1 hx₀ hxb₀ hb3 χ hχ hs B hB hχB
  obtain ⟨W₁,hW₁,H₁⟩:=actualCrossingPhysical_weighted_weak hα hα1 hx₁ hxb₁ hb3 χ hχ hs B hB hχB
  let K:=actualLorentzContinuousConstant x₀ p x₁ W₀ W₁
  have hk:K≠⊤:=by
    have h:=actualLorentz_interpolation_continuous_fixed
      (actualWeightedOperator (∅:Finset ℕ) (3/2-α) ((α-1)/2)
        (actualCrossingPhysicalOperatorFamily α (fun _=>0) measurable_const χ hχ.continuous.measurable hs
         ∅ MeasurableSet.empty (by simp) B hB hχB))
      (by linarith:1<x₀) hx₀p hpx₁ hW₀ hW₁
      (H₀ (fun _=>0) measurable_const (by intro z;norm_num) ∅ MeasurableSet.empty (by simp) ∅)
      (H₁ (fun _=>0) measurable_const (by intro z;norm_num) ∅ MeasurableSet.empty (by simp) ∅)
    exact h.1
  refine ⟨K,hk,?_⟩
  intro T hT ht E hE hEV I u hu
  let A:=actualCrossingPhysicalOperatorFamily α T hT χ hχ.continuous.measurable hs E hE hEV B hB hχB
  have hw₀:=H₀ T hT ht E hE hEV I
  have hw₁:=H₁ T hT ht E hE hEV I
  exact (actualLorentz_interpolation_continuous_fixed
        (actualWeightedOperator I (3/2-α) ((α-1)/2) A)
        (by linarith:1<x₀) hx₀p hpx₁ hW₀ hW₁ hw₀ hw₁).2 u hu

end
end R532
