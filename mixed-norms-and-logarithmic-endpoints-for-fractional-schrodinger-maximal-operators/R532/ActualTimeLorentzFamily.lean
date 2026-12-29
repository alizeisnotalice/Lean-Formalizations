module
public import R532.ActualWeightedInput

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def actualWeightedOperator (I:Finset ℕ)(c b:ℝ)(A:ℕ→ActualL2Operator):
    ActualWeightedL2 I c→ₗ[ℂ]ActualL2:=
  ∑j:I,((2:ℝ)^(-(j.val:ℝ)*b))•((A j.val).toLinearMap.comp (actualInputRowLinear j))

def actualInputAllRows {I:Finset ℕ}{c:ℝ}(a:ℝ)(u:ActualWeightedL2 I c)(j:ℕ):ActualL2:=
  if hj:j∈I then actualInputScaledRow a ⟨j,hj⟩ u else 0

theorem actualInputAllRows_memLp {I:Finset ℕ}{c a:ℝ}(ha:0<a)
    (u:ActualWeightedL2 I c)(hu:MemLp (u:ActualInputSpace I→ℂ) (ENNReal.ofReal a) (actualInputMeasure I c)):
    ∀j∈I,MemLp (actualInputAllRows a u j:ℝ→ℂ) (ENNReal.ofReal a) volume:=by
  intro j hj
  unfold actualInputAllRows
  rw [dif_pos hj]
  exact actualInputScaledRow_memLp ha u hu ⟨j,hj⟩

theorem actualWeighted_sum_crosswalk (F:ActualTimeFamily)(I:Finset ℕ)(a c b:ℝ)(A:ℕ→ActualL2Operator)
    (ha:0<a)(hs:F.s=b+c/a)(hA:∀j,F.B j=(2:ℝ)^(-(j:ℝ)*F.s)•A j)
    (u:ActualWeightedL2 I c):
    actualWeightedOperator I c b A u=F.finiteOutput I (actualInputAllRows a u):=by
  unfold actualWeightedOperator ActualTimeFamily.finiteOutput
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [←Finset.sum_attach I (fun j=>F.B j (actualInputAllRows a u j))]
  apply Finset.sum_congr rfl
  intro j hj
  have hJ:j.val∈I:=j.property
  rw [hA j.val]
  change (2:ℝ)^(-(j.val:ℝ)*b)•A j.val (actualInputRow j u)=
    (2:ℝ)^(-(j.val:ℝ)*F.s)•A j.val (actualInputAllRows a u j.val)
  unfold actualInputAllRows actualInputScaledRow
  rw [dif_pos hJ]
  have hS: A j.val (((2:ℝ)^((j.val:ℝ)*c/a))•actualInputRow j u)=
      ((2:ℝ)^((j.val:ℝ)*c/a))•A j.val (actualInputRow j u):=
    ((A j.val).restrictScalars ℝ).map_smul _ _
  rw [hS,smul_smul]
  rw [hs,←Real.rpow_add (by norm_num:0<(2:ℝ))]
  have hScale:-(j.val:ℝ)*(b+c/a)+(j.val:ℝ)*c/a=-(j.val:ℝ)*b:=by ring
  rw [hScale]

theorem actualWeighted_norm_crosswalk {I:Finset ℕ}{a c:ℝ}(ha:0<a)
    (u:ActualWeightedL2 I c)(hu:MemLp (u:ActualInputSpace I→ℂ) (ENNReal.ofReal a) (actualInputMeasure I c)):
    ENNReal.ofReal ((∑j∈I,(eLpNorm' (actualInputAllRows a u j:ℝ→ℂ) a volume).toReal^a)^a⁻¹)=
      eLpNorm' (u:ActualInputSpace I→ℂ) a (actualInputMeasure I c):=by
  rw [←one_div,←Finset.sum_attach I]
  have hEq:(∑j:I,(eLpNorm' (actualInputAllRows a u j.val:ℝ→ℂ) a volume).toReal^a)=
    ∑j:I,(eLpNorm' (actualInputScaledRow a j u:ℝ→ℂ) a volume).toReal^a:=by
    apply Finset.sum_congr rfl
    intro j _
    unfold actualInputAllRows
    rw [dif_pos j.property]
  change ENNReal.ofReal ((∑j:I,(eLpNorm' (actualInputAllRows a u j.val:ℝ→ℂ) a volume).toReal^a)^(1/a))=_
  rw [hEq,actualInputScaledRow_real_power ha u hu,eLpNorm'_eq_lintegral_eNorm]

theorem actualWeighted_weak (F:ActualTimeFamily)(hpq:F.v⁻¹<F.p)(I:Finset ℕ)
    {a c b:ℝ}(hpa:F.p.HolderConjugate a)(hv:1-F.v=actualCrossingOutputInv a)
    (A:ℕ→ActualL2Operator)(hs:F.s=b+c/a)(hA:∀j,F.B j=(2:ℝ)^(-(j:ℝ)*F.s)•A j):
    ActualLorentzWeak (actualWeightedOperator I c b A) a (ENNReal.ofReal (F.adjointSumConstant^F.p⁻¹)):=by
  intro u hu k
  have hW:=F.actual_weak_quantile hpq hpa I (actualInputAllRows a u)
    (actualInputAllRows_memLp hpa.symm.pos u hu) hv k
  rw [actualWeighted_sum_crosswalk F I a c b A hpa.symm.pos hs hA u]
  refine hW.trans_eq ?_
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg F.adjointSumConstant_nonneg _),actualWeighted_norm_crosswalk hpa.symm.pos u hu]

/-- The precise fixed-operator weighted-space interpolation argument in
the original Theorem 4.2. Both neighboring endpoint families have
the given TT-star and second-adjoint estimates. Their A_j are the same
actual operators, and the input measure is exactly 2^(jc) dx. -/
theorem actualTime_lorentz_interpolation
    (F₀ F₁:ActualTimeFamily)(hgap₀:F₀.v⁻¹<F₀.p)(hgap₁:F₁.v⁻¹<F₁.p)
    (I:Finset ℕ){a p b c sBase:ℝ}(ha:1<a)(hap:a<p)(hpb:p<b)
    (hpa:F₀.p.HolderConjugate a)(hpb':F₁.p.HolderConjugate b)
    (hv₀:1-F₀.v=actualCrossingOutputInv a)(hv₁:1-F₁.v=actualCrossingOutputInv b)
    (A:ℕ→ActualL2Operator)(hs₀:F₀.s=sBase+c/a)(hs₁:F₁.s=sBase+c/b)
    (hA₀:∀j,F₀.B j=(2:ℝ)^(-(j:ℝ)*F₀.s)•A j)
    (hA₁:∀j,F₁.B j=(2:ℝ)^(-(j:ℝ)*F₁.s)•A j):
    ∃K:ℝ≥0∞,K≠⊤∧∀u:ActualWeightedL2 I c,
      MemLp (u:ActualInputSpace I→ℂ) (ENNReal.ofReal p) (actualInputMeasure I c)→
      actualLorentzPower volume (actualWeightedOperator I c sBase A u:ℝ→ℂ) p≤
        K*(∫⁻x,‖u x‖ₑ^p∂actualInputMeasure I c):=
  actualLorentz_interpolation_continuous (actualWeightedOperator I c sBase A) ha hap hpb
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (actualWeighted_weak F₀ hgap₀ I hpa hv₀ A hs₀ hA₀)
    (actualWeighted_weak F₁ hgap₁ I hpb' hv₁ A hs₁ hA₁)

end
end R532
