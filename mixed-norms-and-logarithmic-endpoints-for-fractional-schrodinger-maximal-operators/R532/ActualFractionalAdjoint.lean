module
public import R532.ActualFractionalTTstarKernel
public import R532.ActualFiniteGram
public import R532.ActualQuadraticTTstar

@[expose] public section
namespace R532
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal Topology ComplexConjugate ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualFractionalFrequencyKernel (α N:ℝ)(χ:ℝ→ℂ)(T:ℝ→ℝ)(x ξ:ℝ):ℂ:=
  (Real.sqrt (Real.sqrt N/(2*Real.pi)):ℂ)*χ ξ*
    actualPhaseExp (fun η=>N*x*η+N^α*T x*|η|^α) ξ

def actualFractionalFrequencyAdjoint (α N:ℝ)(χ:ℝ→ℂ)(T:ℝ→ℝ)(E:Set ℝ)(h:ℝ→ℂ):ℝ→ℂ:=
  actualFiniteAdjoint (volume.restrict E) (actualFractionalFrequencyKernel α N χ T) h

theorem actualFractionalFrequencyKernel_measurable (α N:ℝ)(χ:ℝ→ℂ)(hχ:Measurable χ)
    (T:ℝ→ℝ)(hT:Measurable T):
    Measurable (uncurry (actualFractionalFrequencyKernel α N χ T)):=by
  unfold actualFractionalFrequencyKernel actualPhaseExp uncurry
  have hR:Measurable (fun q:ℝ×ℝ=>N*q.1*q.2+N^α*T q.1*|q.2|^α):=
    ((measurable_const.mul measurable_fst).mul measurable_snd).add
      ((measurable_const.mul (hT.comp measurable_fst)).mul ((continuous_abs.measurable.comp (show Measurable (fun q:ℝ×ℝ=>q.2) from measurable_snd)).pow_const _))
  exact (measurable_const.mul (hχ.comp measurable_snd)).mul
    (Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp hR).mul measurable_const))

theorem actualAnnulusCutoff_bounded (χ:ℝ→ℂ)(hχ:Continuous χ)
    (hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2}):
    ∃D:ℝ,0≤D∧∀ξ,‖χ ξ‖≤D:=by
  obtain ⟨D,hD,hB⟩:=actualContinuous_norm_bound (a:= -2) (b:=2) (by norm_num) χ hχ
  refine ⟨D,hD,fun ξ=>?_⟩
  by_cases h:ξ∈Icc (-2:ℝ) 2
  · exact hB ξ h
  · have hz:χ ξ=0:=by
      by_contra hn
      have H:=hs (subset_closure (show ξ∈Function.support χ from hn))
      exact h (abs_le.mp H.2)
    rw [hz,norm_zero];exact hD

theorem actualFractionalFrequencyKernel_norm (α N:ℝ)(χ:ℝ→ℂ)(T:ℝ→ℝ)(x ξ:ℝ):
    ‖actualFractionalFrequencyKernel α N χ T x ξ‖=Real.sqrt (Real.sqrt N/(2*Real.pi))*‖χ ξ‖:=by
  unfold actualFractionalFrequencyKernel
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),actualPhaseExp_norm,mul_one]

theorem actualFractionalFrequencyKernel_pair {N:ℝ}(hN:0<N)(α:ℝ)
    (χ:ℝ→ℂ)(T:ℝ→ℝ)(x y ξ:ℝ):
    actualFractionalFrequencyKernel α N χ T x ξ*
      (starRingEnd ℂ) (actualFractionalFrequencyKernel α N χ T y ξ)=
      ((Real.sqrt N/(2*Real.pi):ℝ):ℂ)*
        actualFractionalIntegrand α χ (N*(x-y)) (N^α*(T x-T y)) ξ:=by
  unfold actualFractionalFrequencyKernel actualFractionalIntegrand actualCutoffSquare actualPhaseExp
  rw [map_mul,map_mul,Complex.conj_ofReal,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  let D:=Real.sqrt (Real.sqrt N/(2*Real.pi))
  have hD:(D:ℂ)*(D:ℂ)=((Real.sqrt N/(2*Real.pi):ℝ):ℂ):=by
    rw [←Complex.ofReal_mul,Real.mul_self_sqrt (div_nonneg (Real.sqrt_nonneg _) (by positivity))]
  have hE:Complex.exp ((↑(N*x*ξ+N^α*T x*|ξ|^α):ℂ)*Complex.I)*
      Complex.exp ((↑(N*y*ξ+N^α*T y*|ξ|^α):ℂ)*(-Complex.I))=
      Complex.exp ((↑(N*(x-y)*ξ+N^α*(T x-T y)*|ξ|^α):ℂ)*Complex.I):=by
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  change ((D:ℂ)*χ ξ*Complex.exp ((↑(N*x*ξ+N^α*T x*|ξ|^α):ℂ)*Complex.I))*
    ((D:ℂ)*(starRingEnd ℂ) (χ ξ)*Complex.exp ((↑(N*y*ξ+N^α*T y*|ξ|^α):ℂ)*(-Complex.I)))=_
  calc
    _=((D:ℂ)*(D:ℂ))*(χ ξ*(starRingEnd ℂ) (χ ξ))*
        (Complex.exp ((↑(N*x*ξ+N^α*T x*|ξ|^α):ℂ)*Complex.I)*
          Complex.exp ((↑(N*y*ξ+N^α*T y*|ξ|^α):ℂ)*(-Complex.I))):=by ring
    _=_:=by rw [hD,hE,mul_assoc]

theorem actualFractionalFrequencyGram_eq {N:ℝ}(hN:0<N)(α:ℝ)
    (χ:ℝ→ℂ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2})(T:ℝ→ℝ)(x y:ℝ):
    actualFiniteGramKernel (volume.restrict (Icc (-2:ℝ) 2)) (actualFractionalFrequencyKernel α N χ T) x y=
      actualFractionalTTstarKernel α N χ T x y:=by
  unfold actualFiniteGramKernel actualFractionalTTstarKernel
  simp_rw [actualFractionalFrequencyKernel_pair hN α χ T x y]
  rw [integral_const_mul]
  congr 1
  let E:=Icc (-2:ℝ) 2
  let g:=actualFractionalIntegrand α χ (N*(x-y)) (N^α*(T x-T y))
  have hEq:E.indicator g=g:=by
    funext ξ
    by_cases h:ξ∈E
    · exact indicator_of_mem h _
    · have hz:χ ξ=0:=by
        by_contra hn
        exact h (abs_le.mp (hs (subset_closure (show ξ∈Function.support χ from hn))).2)
      rw [indicator_of_notMem h]
      simp [g,actualFractionalIntegrand,actualCutoffSquare,hz]
  exact (integral_indicator (f:=g) measurableSet_Icc).symm.trans (congrArg (fun f:ℝ→ℂ=>∫ξ,f ξ) hEq)

theorem actualFractionalFrequencyAdjoint_aeSupport {α N:ℝ}(χ:ℝ→ℂ)
    (hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2})(T:ℝ→ℝ)(E:Set ℝ)(h:ℝ→ℂ)
    (ξ:ℝ)(hξ:ξ∉Icc (-2:ℝ) 2):actualFractionalFrequencyAdjoint α N χ T E h ξ=0:=by
  have hz:χ ξ=0:=by
    by_contra hn
    exact hξ (abs_le.mp (hs (subset_closure (show ξ∈Function.support χ from hn))).2)
  simp [actualFractionalFrequencyAdjoint,actualFiniteAdjoint,actualFractionalFrequencyKernel,hz]

theorem actualFractionalFrequencyAdjoint_memLp {α N:ℝ}(χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)
    (hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2})(T:ℝ→ℝ)(hT:Measurable T)
    (E:Set ℝ)(hE:MeasurableSet E)(hV:volume E≠⊤)(h:ℝ→ℂ)(hh:ActualSupportedTest E h):
    MemLp (actualFractionalFrequencyAdjoint α N χ T E h) 2 volume:=by
  let μ:=volume.restrict E
  let ν:=volume.restrict (Icc (-2:ℝ) 2)
  haveI:IsFiniteMeasure μ:=⟨by simpa [μ] using hV.lt_top⟩
  haveI:IsFiniteMeasure ν:=by dsimp[ν];infer_instance
  obtain ⟨D,hD,hB⟩:=actualAnnulusCutoff_bounded χ hχ.continuous hs
  let B:=Real.sqrt (Real.sqrt N/(2*Real.pi))*D
  have hB0:0≤B:=mul_nonneg (Real.sqrt_nonneg _) hD
  have hK(x ξ):‖actualFractionalFrequencyKernel α N χ T x ξ‖≤B:=by
    rw [actualFractionalFrequencyKernel_norm]
    exact mul_le_mul_of_nonneg_left (hB ξ) (Real.sqrt_nonneg _)
  have hMeas:Measurable (actualFractionalFrequencyAdjoint α N χ T E h):=
    actualFiniteAdjoint_measurable μ _ _ (actualFractionalFrequencyKernel_measurable α N χ hχ.continuous.measurable T hT) hh.1
  have hBound(ξ:ℝ):‖actualFractionalFrequencyAdjoint α N χ T E h ξ‖≤B*μ.real univ:=by
    unfold actualFractionalFrequencyAdjoint actualFiniteAdjoint
    exact norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ fun x=>by
      rw [norm_mul,Complex.norm_conj]
      exact (mul_le_mul (hK x ξ) (hh.2.1 x) (norm_nonneg _) hB0).trans_eq (by ring))
  have hLp:MemLp (actualFractionalFrequencyAdjoint α N χ T E h) 2 ν:=
    (memLp_const (B*μ.real univ)).mono' hMeas.aestronglyMeasurable
      (ae_of_all _ fun ξ=>by simpa [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hB0 ENNReal.toReal_nonneg)] using hBound ξ)
  have hEq:(Icc (-2:ℝ) 2).indicator (actualFractionalFrequencyAdjoint α N χ T E h)=
      actualFractionalFrequencyAdjoint α N χ T E h:=by
    funext ξ
    by_cases hξ:ξ∈Icc (-2:ℝ) 2
    · exact indicator_of_mem hξ _
    · rw [indicator_of_notMem hξ,actualFractionalFrequencyAdjoint_aeSupport χ hs T E h ξ hξ]
  rw [←hEq,memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
  exact hLp

theorem actualFractionalFrequencyAdjoint_quadratic {α N:ℝ}(hN:0<N)(χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)
    (hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2})(T:ℝ→ℝ)(hT:Measurable T)
    (E:Set ℝ)(hE:MeasurableSet E)(hV:volume E≠⊤)(h:ℝ→ℂ)(hh:ActualSupportedTest E h):
    (∫ξ,‖actualFractionalFrequencyAdjoint α N χ T E h ξ‖^2)=
      ∫x in E,∫y in E,actualTTstarPair (actualFractionalTTstarKernel α N χ T) h x y:=by
  let μ:=volume.restrict E
  let ν:=volume.restrict (Icc (-2:ℝ) 2)
  haveI:IsFiniteMeasure μ:=⟨by simpa [μ] using hV.lt_top⟩
  haveI:IsFiniteMeasure ν:=by dsimp[ν];infer_instance
  obtain ⟨D,hD,hB⟩:=actualAnnulusCutoff_bounded χ hχ.continuous hs
  let B:=Real.sqrt (Real.sqrt N/(2*Real.pi))*D
  have hB0:0≤B:=mul_nonneg (Real.sqrt_nonneg _) hD
  have hK(x ξ):‖actualFractionalFrequencyKernel α N χ T x ξ‖≤B:=by
    rw [actualFractionalFrequencyKernel_norm]
    exact mul_le_mul_of_nonneg_left (hB ξ) (Real.sqrt_nonneg _)
  have H:=actualFiniteGram_identity μ ν (actualFractionalFrequencyKernel α N χ T) h
    (actualFractionalFrequencyKernel_measurable α N χ hχ.continuous.measurable T hT) hh.1 hB0 (by norm_num:(0:ℝ)≤1)
      hK hh.2.1
  dsimp [ν] at H
  simp_rw [actualFractionalFrequencyGram_eq hN α χ hs T] at H
  have hEq:(Icc (-2:ℝ) 2).indicator (fun ξ=>‖actualFractionalFrequencyAdjoint α N χ T E h ξ‖^2)=
      (fun ξ=>‖actualFractionalFrequencyAdjoint α N χ T E h ξ‖^2):=by
    funext ξ
    by_cases hξ:ξ∈Icc (-2:ℝ) 2
    · exact indicator_of_mem hξ _
    · rw [indicator_of_notMem hξ]
      simp [actualFractionalFrequencyAdjoint_aeSupport χ hs T E h ξ hξ]
  change (∫ξ,‖actualFractionalFrequencyAdjoint α N χ T E h ξ‖^2∂ν)=_ at H
  rw [←integral_indicator measurableSet_Icc,hEq] at H
  exact H

end
end R532
