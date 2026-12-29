module
public import R532.ActualQuadraticTTstar
public import R532.ActualScaleInterpolation
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
namespace R532
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal NNReal Topology BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

abbrev ActualL2:=Lp ℂ 2 (volume:Measure ℝ)
abbrev ActualL2Operator:=ActualL2→L[ℂ]ActualL2

theorem actualSupportedTest_memLp {E:Set ℝ}{h:ℝ→ℂ}
    (hh:ActualSupportedTest E h)(hE:MeasurableSet E)(hV:volume E≠⊤):
    MemLp h 2 volume:=by
  let μ:=volume.restrict E
  haveI:IsFiniteMeasure μ:=⟨by simpa[μ] using hV.lt_top⟩
  have hLp:MemLp h 2 μ:=(memLp_const (1:ℝ)).mono' hh.1.aestronglyMeasurable
    (ae_of_all _ fun x=>by simpa using hh.2.1 x)
  have he:E.indicator h=h:=by
    funext x
    by_cases hx:x∈E
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,hh.2.2 x hx]
  rw [←he,memLp_indicator_iff_restrict hE.nullMeasurableSet]
  exact hLp

theorem actualSupportedTest_indicator {E S:Set ℝ}{h:ℝ→ℂ}
    (hh:ActualSupportedTest E h)(hS:MeasurableSet S)(hSub:S⊆E):
    ActualSupportedTest S (S.indicator h):=by
  refine ⟨hh.1.indicator hS,?_,fun x hx=>indicator_of_notMem hx _⟩
  intro x
  by_cases hx:x∈S
  · rw [indicator_of_mem hx];exact hh.2.1 x
  · rw [indicator_of_notMem hx,norm_zero];norm_num

theorem actualSupportedTest_diff {E S:Set ℝ}{h:ℝ→ℂ}
    (hh:ActualSupportedTest E h)(hE:MeasurableSet E)(hS:MeasurableSet S):
    ActualSupportedTest (E\S) ((E\S).indicator h):=
  actualSupportedTest_indicator hh (hE.diff hS) diff_subset

theorem actualSupportedTest_split {E S:Set ℝ}{h:ℝ→ℂ}
    (hh:ActualSupportedTest E h)(hSub:S⊆E):
    (E\S).indicator h+S.indicator h=h:=by
  funext x
  change (E\S).indicator h x+S.indicator h x=h x
  by_cases hS:x∈S
  · rw [indicator_of_notMem (show x∉E\S from fun h=>h.2 hS),indicator_of_mem hS,zero_add]
  · rw [indicator_of_notMem hS,add_zero]
    by_cases hx:x∈E
    · exact indicator_of_mem (show x∈E\S from ⟨hx,hS⟩) _
    · rw [indicator_of_notMem (show x∉E\S from fun z=>hx z.1),hh.2.2 x hx]

/-- True scaled Hilbert adjoint, on the actual Lebesgue L² space. -/
def actualAdjointScale (B:ActualL2Operator)(N s s₀:ℝ)(h:ActualL2):ActualL2:=
  N^(s-s₀)•B.adjoint h

theorem actualL2_integral_inner (f:ActualL2):
    (∫x:ℝ,‖f x‖^2)=(⟪f,f⟫_ℂ).re:=by
  change (∫x:ℝ,‖f x‖^2)=RCLike.re ⟪f,f⟫_ℂ
  rw [L2.inner_def,←integral_re (L2.integrable_inner f f)]
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by change ‖f x‖^2=RCLike.re ⟪f x,f x⟫_ℂ; rw [inner_self_eq_norm_sq_to_K];change ‖f x‖^2=((‖f x‖:ℂ)^2).re; rw [←Complex.ofReal_pow,Complex.ofReal_re]

/-- Actual kernel representation in the precise sense required by the
quadratic theorem: it is the TT-star Hilbert inner-product identity
for supported test functions. No endpoint bound is part of this
definition. -/
def ActualTTstarRepresentation (B:ActualL2Operator)(N s s₀:ℝ)(K:ℝ→ℝ→ℂ):Prop:=
  ∀ E (hE:MeasurableSet E)(hV:volume E≠⊤) h (hh:ActualSupportedTest E h),
    let u:ActualL2:=(actualSupportedTest_memLp hh hE hV).toLp h
    (⟪actualAdjointScale B N s s₀ u,actualAdjointScale B N s s₀ u⟫_ℂ).re=
      ∫x in E,∫y in E,actualTTstarPair K h x y

theorem actualTTstar_unscaled_ae (B:ActualL2Operator)(N s s₀:ℝ)(h:ActualL2):
    (actualAdjointScale B N s s₀ h:ℝ→ℂ)=ᵐ[volume]
      N^(s-s₀)•(B.adjoint h:ℝ→ℂ):=Lp.coeFn_smul _ _

theorem actualTTstar_norm_eq (B:ActualL2Operator)(N s s₀ p:ℝ)(h:ActualL2):
    eLpNorm' (actualAdjointScale B N s s₀ h:ℝ→ℂ) p volume=
      eLpNorm' (N^(s-s₀)•(B.adjoint h:ℝ→ℂ)) p volume:=
  eLpNorm'_congr_norm_ae ((actualTTstar_unscaled_ae B N s s₀ h).mono fun x hx=>congrArg norm hx)

theorem actualAdjoint_split {E S:Set ℝ}{h:ℝ→ℂ}
    (hh:ActualSupportedTest E h)(hE:MeasurableSet E)(hS:MeasurableSet S)(hSub:S⊆E)
    (hV:volume E≠⊤)(B:ActualL2Operator){p:ℝ}(hp:1≤p):
    let u:ActualL2:=(actualSupportedTest_memLp hh hE hV).toLp h
    let h₀:=(E\S).indicator h
    let h₁:=S.indicator h
    let u₀:ActualL2:=(actualSupportedTest_memLp (actualSupportedTest_diff hh hE hS) (hE.diff hS)
      (ne_top_of_le_ne_top hV (measure_mono diff_subset))).toLp h₀
    let u₁:ActualL2:=(actualSupportedTest_memLp (actualSupportedTest_indicator hh hS hSub) hS
      (ne_top_of_le_ne_top hV (measure_mono hSub))).toLp h₁
    eLpNorm' (B.adjoint u:ℝ→ℂ) p volume≤
      eLpNorm' (B.adjoint u₀:ℝ→ℂ) p volume+eLpNorm' (B.adjoint u₁:ℝ→ℂ) p volume:=by
  intro u h₀ h₁ u₀ u₁
  have hu:u₀+u₁=u:=by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add u₀ u₁,
      MemLp.coeFn_toLp (actualSupportedTest_memLp hh hE hV),
      MemLp.coeFn_toLp (actualSupportedTest_memLp (actualSupportedTest_diff hh hE hS) (hE.diff hS)
        (ne_top_of_le_ne_top hV (measure_mono diff_subset))),
      MemLp.coeFn_toLp (actualSupportedTest_memLp (actualSupportedTest_indicator hh hS hSub) hS
        (ne_top_of_le_ne_top hV (measure_mono hSub)))] with x hA hU hB hC
    change (u₀+u₁) x=u x
    rw [hA,Pi.add_apply]
    change u₀ x+u₁ x=u x
    rw [hB,hC,hU]
    exact congrFun (actualSupportedTest_split hh hSub) x
  have hB:B.adjoint u=B.adjoint u₀+B.adjoint u₁:=by rw [←map_add,hu]
  rw [hB]
  refine (eLpNorm'_congr_norm_ae ((Lp.coeFn_add _ _).mono (fun x hx=>congrArg norm hx))).trans_le ?_
  exact eLpNorm'_add_le (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hp

end
end R532
