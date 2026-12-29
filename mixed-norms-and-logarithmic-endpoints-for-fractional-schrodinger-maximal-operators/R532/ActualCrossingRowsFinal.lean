module
public import R532.ActualCrossingRows

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem actualLorentzPower_congr_ae {X:Type*}[MeasurableSpace X]{μ:Measure X}{f g:X→ℂ}
    (h:f=ᵐ[μ]g)(p:ℝ):actualLorentzPower μ f p=actualLorentzPower μ g p:=by
  have hTail:actualTail μ f=actualTail μ g:=by
    funext t
    unfold actualTail
    apply measure_congr
    filter_upwards [h] with x hx
    simp [hx]
  have hQ:actualQuantile μ f=actualQuantile μ g:=by
    funext a
    unfold actualQuantile
    rw [hTail]
  unfold actualLorentzPower
  simp_rw [hQ]

def actualCrossingFiniteSum (I:Finset ℕ)(α p:ℝ)(T:ℝ→ℝ)(χ:ℝ→ℂ)(g:ℕ→SchwartzMap ℝ ℂ)(x:ℝ):ℂ:=
  ∑j:I,((2:ℝ)^(-(j.val:ℝ)*actualCrossingOrder α p)) • actualPhysicalAnnularOperator α ((2:ℝ)^j.val) T χ (g j.val) x

theorem actualCrossingPhysical_finite_lorentz {α p:ℝ}(hα:0<α)(hα1:α<1)(hp:2<p)(hp3:p<3)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2}):
    ∃K:ℝ≥0∞,K≠⊤∧∀(T:ℝ→ℝ),Measurable T→(∀z,|T z|≤1)→
      ∀(E:Set ℝ),MeasurableSet E→volume E≠⊤→∀(I:Finset ℕ)(g:ℕ→SchwartzMap ℝ ℂ),
      actualLorentzPower volume (E.indicator (actualCrossingFiniteSum I α p T χ g)) p≤
        K*(∑j:I,∫⁻x:ℝ,‖g j.val x‖ₑ^p):=by
  obtain ⟨B,hB,hχB⟩:=actualAnnulusCutoff_bounded χ hχ.continuous hs
  obtain ⟨K,hK,HK⟩:=actualCrossingPhysical_weighted_lorentz hα hα1 hp hp3 χ hχ hs B hB hχB
  refine ⟨K,hK,fun T hT ht E hE hEV I g=>?_⟩
  have hp0:0<p:=by linarith
  let A:=actualCrossingPhysicalOperatorFamily α T hT χ hχ.continuous.measurable hs E hE hEV B hB hχB
  let u:=actualCrossingRowVector I (3/2-α) p g
  have hu:=actualCrossingRowVector_memLp I (3/2-α) p hp0 g
  have H:=HK T hT ht E hE hEV I u hu
  change actualLorentzPower volume (actualWeightedOperator I (3/2-α) ((α-1)/2) A u:ℝ→ℂ) p≤_ at H
  rw [actualCrossingRowVector_output I α p g A,actualCrossingRowVector_power I (3/2-α) p hp0 g] at H
  let w(j:I):ActualL2:=(2:ℝ)^(-(j.val:ℝ)*actualCrossingOrder α p) • A j.val ((g j.val).toLp 2 volume)
  have hAj(j:I):(A j.val ((g j.val).toLp 2 volume):ℝ→ℂ)=ᵐ[volume]
      E.indicator (actualPhysicalAnnularOperator α ((2:ℝ)^j.val) T χ (g j.val)):=
        actualCrossingPhysicalData_schwartz_ae (N:=(2:ℝ)^j.val) (by positivity) α T hT χ hχ.continuous.measurable hs E hE hEV B hB hχB (g j.val)
  have hW(j:I):(w j:ℝ→ℂ)=ᵐ[volume]
      fun x=>((2:ℝ)^(-(j.val:ℝ)*actualCrossingOrder α p))•E.indicator (actualPhysicalAnnularOperator α ((2:ℝ)^j.val) T χ (g j.val)) x:=by
    filter_upwards [Lp.coeFn_smul ((2:ℝ)^(-(j.val:ℝ)*actualCrossingOrder α p)) (A j.val ((g j.val).toLp 2 volume)),hAj j] with x hx hy
    change w j x=_
    rw [hx,Pi.smul_apply,hy]
  have he:((∑j:I,w j:ActualL2):ℝ→ℂ)=ᵐ[volume] E.indicator (actualCrossingFiniteSum I α p T χ g):=by
    filter_upwards [Lp.coeFn_finsetSum (Finset.univ:Finset I) w,
      ae_all_iff.mpr hW] with x hx hy
    rw [hx]
    simp only [Finset.sum_apply]
    by_cases hxe:x∈E
    · rw [indicator_of_mem hxe,actualCrossingFiniteSum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hy j,indicator_of_mem hxe]
    · rw [indicator_of_notMem hxe]
      apply Finset.sum_eq_zero
      intro j hj
      rw [hy j,indicator_of_notMem hxe,smul_zero]
  exact (actualLorentzPower_congr_ae he p).symm ▸ H

end
end R532
