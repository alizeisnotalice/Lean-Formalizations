module
public import R532.ActualWeightedRows

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

/-- Exactly the exponent relations of the original crossing, expressed
in terms of the two dual indices in the time-family data. -/
def ActualCrossingExponents (F:ActualTimeFamily)(p p₀:ℝ):Prop:=
  2<p∧p<p₀∧p₀<3∧F.p.HolderConjugate p∧F.p₁.HolderConjugate p₀∧
    F.v₁=1-actualCrossingOutputInv p₀

theorem actualCrossingExponents_v {F:ActualTimeFamily}{p p₀:ℝ}
    (h:ActualCrossingExponents F p p₀):
    1-F.v=actualCrossingOutputInv p:=by
  obtain ⟨hp,hpp₀,hp₀,hP,hP₀,hv⟩:=h
  have hR:=hP.inv_add_inv_eq_one
  have hR₀:=hP₀.inv_add_inv_eq_one
  have hR':1/p=1-F.p⁻¹:=by simp only [one_div];linarith
  have hR₀':1/p₀=1-F.p₁⁻¹:=by simp only [one_div];linarith
  unfold actualCrossingOutputInv at hv ⊢
  unfold ActualTimeFamily.v
  rw [hv,hR',hR₀',F.hpRel]
  simp only [one_div,div_eq_mul_inv]
  ring

theorem actualCrossingExponents_gap {F:ActualTimeFamily}{p p₀:ℝ}
    (h:ActualCrossingExponents F p p₀):F.v⁻¹<F.p:=by
  have hV:=actualCrossingExponents_v h
  obtain ⟨hp,hpp₀,hp₀,hP,hP₀,hv⟩:=h
  have hR:=hP.inv_add_inv_eq_one
  have hi:1/3<1/p:=one_div_lt_one_div_of_lt (by linarith) (hpp₀.trans hp₀)
  have hF:0<F.p:=hP.pos
  have hB:F.p⁻¹<F.v:=by
    unfold actualCrossingOutputInv at hV
    simp only [one_div] at hi hV
    linarith
  exact (inv_lt_comm₀ F.v_pos hF).2 hB

theorem actualCrossingExponents_q {F:ActualTimeFamily}{p p₀:ℝ}
    (h:ActualCrossingExponents F p p₀):
    0<2*F.p∧p≤2*F.p∧actualCrossingOutputInv p*(2*F.p)=1:=by
  have hV:=actualCrossingExponents_v h
  obtain ⟨hp,hpp₀,hp₀,hP,hP₀,hv⟩:=h
  have hR:=hP.inv_add_inv_eq_one
  have hp3:p<3:=hpp₀.trans hp₀
  have hP0:0<F.p:=hP.pos
  have hp0:0<p:=by linarith
  have hEq:actualCrossingOutputInv p*(2*F.p)=1:=by
    unfold actualCrossingOutputInv
    rw [show 1-1/p=F.p⁻¹ by simp only [one_div];linarith]
    field_simp
  have hGe:p≤2*F.p:=by
    have hPos:0<actualCrossingOutputInv p:=by
      unfold actualCrossingOutputInv
      have H:1/p<1:=(div_lt_one hp0).2 (by linarith)
      linarith
    apply (mul_le_mul_iff_right₀ hPos).mp
    rw [hEq]
    unfold actualCrossingOutputInv
    calc
      _=(p-1)/2:=by field_simp <;> ring
      _≤1:=by linarith
  exact ⟨by positivity,hGe,hEq⟩

/-- Literal Theorem 4.2 adjoint and weak-type conclusions with the
original critical exponent relations, on the actual dense L² input
realization. The kernel and second endpoint hypotheses are exactly the
two hypotheses of the manuscript. -/
theorem actual_theorem4_2_adjoint_weak (F:ActualTimeFamily){p p₀:ℝ}
    (h:ActualCrossingExponents F p p₀):
    (∀(E:Set ℝ)(hE:MeasurableSet E)(hV:volume E≠⊤)(h:ℝ→ℂ)(hh:ActualSupportedTest E h),
      let u:ActualL2:=(actualSupportedTest_memLp hh hE hV).toLp h
      (∀j,F.adjointENorm u j≠⊤)∧
      Summable (fun j=>(F.adjointENorm u j).toReal^F.p)∧
      (∑'j,(F.adjointENorm u j).toReal^F.p)≤F.adjointSumConstant*(volume E).toReal^(F.v*F.p))∧
    (∀(I:Finset ℕ)(g:ℕ→ActualL2),
      (∀j∈I,MemLp (g j:ℝ→ℂ) (ENNReal.ofReal p) volume)→∀t>0,
      t*(volume {x|t≤‖F.finiteOutput I g x‖}).toReal^(actualCrossingOutputInv p)≤
        F.adjointSumConstant^F.p⁻¹*
          (∑j∈I,(eLpNorm' (g j:ℝ→ℂ) p volume).toReal^p)^p⁻¹):=by
  have hGap:=actualCrossingExponents_gap h
  have hv:=actualCrossingExponents_v h
  refine ⟨fun E hE hV g hg=>F.actual_adjoint_summation hGap E hE hV g hg,?_⟩
  intro I g hg t ht
  have hv0:0<1-F.v:=by
    rw [hv,actualCrossingOutputInv]
    have hp:=h.1
    have H:1/p<1:=(div_lt_one (by linarith)).2 (by linarith)
    linarith
  rw [←hv]
  exact F.actual_weak_output hGap h.2.2.2.1 I g hg (by linarith) ht

/-- Uniform Lorentz and strong-type conclusion of Theorem 4.2 on the
crossing: two genuinely proved neighboring weak estimates for the same
unscaled A_j, and the affine s=b+c/p, suffice for the actual full finite
family, with constants chosen before its index set. -/
theorem actual_theorem4_2_lorentz (F F₀ F₁:ActualTimeFamily)
    {a p b p₀ a₀ b₀ c sBase:ℝ}
    (h:ActualCrossingExponents F p p₀)(h₀:ActualCrossingExponents F₀ a a₀)
    (h₁:ActualCrossingExponents F₁ b b₀)(hap:a<p)(hpb:p<b)
    (A:ℕ→ActualL2Operator)(hs:F.s=sBase+c/p)(hs₀:F₀.s=sBase+c/a)(hs₁:F₁.s=sBase+c/b)
    (hA:∀j,F.B j=(2:ℝ)^(-(j:ℝ)*F.s)•A j)
    (hA₀:∀j,F₀.B j=(2:ℝ)^(-(j:ℝ)*F₀.s)•A j)
    (hA₁:∀j,F₁.B j=(2:ℝ)^(-(j:ℝ)*F₁.s)•A j):
    ∃K C:ℝ≥0∞,K≠⊤∧C≠⊤∧∀(I:Finset ℕ)(g:ℕ→ActualL2),
      (∀j∈I,MemLp (g j:ℝ→ℂ) (ENNReal.ofReal p) volume)→
      actualLorentzPower volume (F.finiteOutput I g:ℝ→ℂ) p≤K*(∑j∈I,(eLpNorm' (g j:ℝ→ℂ) p volume)^p)∧
      (∫⁻x,‖F.finiteOutput I g x‖ₑ^(2*F.p))≤C*(∑j∈I,(eLpNorm' (g j:ℝ→ℂ) p volume)^p)^(2*F.p/p):=by
  let C₀:=ENNReal.ofReal (F₀.adjointSumConstant^F₀.p⁻¹)
  let C₁:=ENNReal.ofReal (F₁.adjointSumConstant^F₁.p⁻¹)
  let D:=actualLorentzConstant a p b C₀ C₁
  let K:=actualLorentzContinuousConstant a p b C₀ C₁
  let q:=2*F.p
  have ha:1<a:=by have H:=h₀.1;linarith
  have hp:1<p:=ha.trans hap
  obtain ⟨hq,hpq,hRel⟩:=actualCrossingExponents_q h
  have hD:∀I:Finset ℕ,D≠⊤∧∀u:ActualWeightedL2 I c,
      MemLp (u:ActualInputSpace I→ℂ) (ENNReal.ofReal p) (actualInputMeasure I c)→
      actualLorentzDiscrete volume (actualWeightedOperator I c sBase A u:ℝ→ℂ) p≤D*(∫⁻x,‖u x‖ₑ^p∂actualInputMeasure I c):=by
    intro I
    exact actualLorentz_interpolation_fixed (actualWeightedOperator I c sBase A) ha hap hpb ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (actualWeighted_weak F₀ (actualCrossingExponents_gap h₀) I h₀.2.2.2.1 (actualCrossingExponents_v h₀) A hs₀ hA₀)
      (actualWeighted_weak F₁ (actualCrossingExponents_gap h₁) I h₁.2.2.2.1 (actualCrossingExponents_v h₁) A hs₁ hA₁)
  have hK:∀I:Finset ℕ,K≠⊤∧∀u:ActualWeightedL2 I c,
      MemLp (u:ActualInputSpace I→ℂ) (ENNReal.ofReal p) (actualInputMeasure I c)→
      actualLorentzPower volume (actualWeightedOperator I c sBase A u:ℝ→ℂ) p≤K*(∫⁻x,‖u x‖ₑ^p∂actualInputMeasure I c):=by
    intro I
    exact actualLorentz_interpolation_continuous_fixed (actualWeightedOperator I c sBase A) ha hap hpb ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (actualWeighted_weak F₀ (actualCrossingExponents_gap h₀) I h₀.2.2.2.1 (actualCrossingExponents_v h₀) A hs₀ hA₀)
      (actualWeighted_weak F₁ (actualCrossingExponents_gap h₁) I h₁.2.2.2.1 (actualCrossingExponents_v h₁) A hs₁ hA₁)
  let C:ℝ≥0∞:=16*D^(q/p)
  have hC:C≠⊤:=ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg (div_nonneg hq.le (zero_lt_one.trans hp).le) (hD ∅).1)
  refine ⟨K,C,(hK ∅).1,hC,?_⟩
  intro I g hg
  let u:=actualInputFromRows I c p g
  have hu:=actualInputFromRows_memLp (zero_lt_one.trans hp) c g hg
  have ho:=actualInputFromRows_output F I (zero_lt_one.trans hp) A hs hA g
  have hi:=actualInputFromRows_power (I:=I) (zero_lt_one.trans hp) c g
  have HK:=(hK I).2 u hu
  have HD:=(hD I).2 u hu
  change actualLorentzPower volume (actualWeightedOperator I c sBase A (actualInputFromRows I c p g):ℝ→ℂ) p≤_ at HK
  change actualLorentzDiscrete volume (actualWeightedOperator I c sBase A (actualInputFromRows I c p g):ℝ→ℂ) p≤_ at HD
  rw [ho] at HK HD
  change _≤K*(∫⁻x,‖actualInputFromRows I c p g x‖ₑ^p∂actualInputMeasure I c) at HK
  change _≤D*(∫⁻x,‖actualInputFromRows I c p g x‖ₑ^p∂actualInputMeasure I c) at HD
  rw [hi] at HK HD
  refine ⟨HK,?_⟩
  have H:=actualLorentzStrong hp hq hpq hRel (Lp.memLp (F.finiteOutput I g))
    (Lp.stronglyMeasurable (F.finiteOutput I g)).measurable
  refine H.trans ((mul_le_mul_right (ENNReal.rpow_le_rpow HD (div_nonneg hq.le (zero_lt_one.trans hp).le)) 16).trans_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hq.le (zero_lt_one.trans hp).le),←mul_assoc]

end
end R532
