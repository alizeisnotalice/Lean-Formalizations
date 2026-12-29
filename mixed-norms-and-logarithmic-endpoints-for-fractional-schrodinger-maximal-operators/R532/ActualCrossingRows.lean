module
public import R532.ActualCrossingPhysicalFamily

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

def actualCrossingRowInput (I:Finset ℕ)(c p:ℝ)(g:ℕ→SchwartzMap ℝ ℂ)(z:ActualInputSpace I):ℂ:=
  ((2:ℝ)^(-((z.1.val:ℝ)*c/p))) • g z.1.val z.2

theorem actualCrossingRowInput_measurable (I:Finset ℕ)(c p:ℝ)(g:ℕ→SchwartzMap ℝ ℂ):
    Measurable (actualCrossingRowInput I c p g):=by
  apply measurable_from_prod_countable_right
  intro j
  exact (g j.val).continuous.measurable.const_smul ((2:ℝ)^(-((j.val:ℝ)*c/p)))

theorem actualCrossingRowInput_lintegral (I:Finset ℕ)(c p r:ℝ)(hr:0<r)(g:ℕ→SchwartzMap ℝ ℂ):
    (∫⁻z,‖actualCrossingRowInput I c p g z‖ₑ^r∂actualInputMeasure I c)=
      ∑j:I,ENNReal.ofReal ((2:ℝ)^((j.val:ℝ)*c-((j.val:ℝ)*c/p)*r))*
        (∫⁻x:ℝ,‖g j.val x‖ₑ^r):=by
  rw [actualInput_lintegral I c _ ((actualCrossingRowInput_measurable I c p g).enorm.pow_const _)]
  apply Finset.sum_congr rfl
  intro j hj
  unfold actualCrossingRowInput actualInputWeight
  have H:∀x:ℝ,‖((2:ℝ)^(-((j.val:ℝ)*c/p))) • g j.val x‖ₑ^r=
    ENNReal.ofReal ((2:ℝ)^(-((j.val:ℝ)*c/p)*r))*‖g j.val x‖ₑ^r:=by
      intro x
      rw [enorm_smul,ENNReal.mul_rpow_of_nonneg _ _ hr.le,←ofReal_norm,Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by norm_num) _),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le,←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
  simp_rw [H]
  rw [lintegral_const_mul _ ((g j.val).continuous.enorm.measurable.pow_const _),←mul_assoc,
    ←ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),←Real.rpow_add (by norm_num : (0:ℝ)<2)]
  congr 2
  ring

theorem actualCrossingRowInput_memLp (I:Finset ℕ)(c p:ℝ){r:ℝ}(hr:0<r)(g:ℕ→SchwartzMap ℝ ℂ):
    MemLp (actualCrossingRowInput I c p g) (ENNReal.ofReal r) (actualInputMeasure I c):=by
  have hr0:ENNReal.ofReal r≠0:=ENNReal.ofReal_ne_zero_iff.mpr hr
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top hr0 ENNReal.ofReal_ne_top
    (actualCrossingRowInput_measurable I c p g).aestronglyMeasurable,ENNReal.toReal_ofReal hr.le,actualCrossingRowInput_lintegral I c p r hr g]
  apply ENNReal.sum_lt_top.mpr
  intro j _
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  have H:MemLp (g j.val) (ENNReal.ofReal r) volume:=(g j.val).memLp _ hr0 volume
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top hr0 ENNReal.ofReal_ne_top
    (g j.val).continuous.aestronglyMeasurable,ENNReal.toReal_ofReal hr.le] at H
  exact H

def actualCrossingRowVector (I:Finset ℕ)(c p:ℝ)(g:ℕ→SchwartzMap ℝ ℂ):ActualWeightedL2 I c:=
  (show MemLp (actualCrossingRowInput I c p g) 2 (actualInputMeasure I c) from by
    simpa using actualCrossingRowInput_memLp I c p (r:=2) (by norm_num) g).toLp (actualCrossingRowInput I c p g)

theorem actualCrossingRowVector_ae (I:Finset ℕ)(c p:ℝ)(g:ℕ→SchwartzMap ℝ ℂ):
    (actualCrossingRowVector I c p g:ActualInputSpace I→ℂ)=ᵐ[actualInputMeasure I c] actualCrossingRowInput I c p g:=
  MemLp.coeFn_toLp _

theorem actualCrossingRowVector_memLp (I:Finset ℕ)(c p:ℝ)(hp:0<p)(g:ℕ→SchwartzMap ℝ ℂ):
    MemLp (actualCrossingRowVector I c p g:ActualInputSpace I→ℂ) (ENNReal.ofReal p) (actualInputMeasure I c):=
  (actualCrossingRowInput_memLp I c p hp g).ae_eq (actualCrossingRowVector_ae I c p g).symm

theorem actualCrossingRowVector_power (I:Finset ℕ)(c p:ℝ)(hp:0<p)(g:ℕ→SchwartzMap ℝ ℂ):
    (∫⁻z,‖actualCrossingRowVector I c p g z‖ₑ^p∂actualInputMeasure I c)=∑j:I,∫⁻x:ℝ,‖g j.val x‖ₑ^p:=by
  rw [lintegral_congr_ae ((actualCrossingRowVector_ae I c p g).mono (fun z hz=>by rw [hz])),
    actualCrossingRowInput_lintegral I c p p hp g]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show (j.val:ℝ)*c-(j.val:ℝ)*c/p*p=0 by field_simp [hp.ne'] <;> ring,Real.rpow_zero,ENNReal.ofReal_one,one_mul]

theorem actualCrossingRowVector_row (I:Finset ℕ)(c p:ℝ)(g:ℕ→SchwartzMap ℝ ℂ)(j:I):
    actualInputRow j (actualCrossingRowVector I c p g)=((2:ℝ)^(-((j.val:ℝ)*c/p)))•(g j.val).toLp 2 volume:=by
  apply Lp.ext
  filter_upwards [actualInputRow_ae j (actualCrossingRowVector I c p g),
    actualInputMap_ae I c j (actualCrossingRowVector_ae I c p g),
    Lp.coeFn_smul ((2:ℝ)^(-((j.val:ℝ)*c/p))) ((g j.val).toLp 2 volume),
    SchwartzMap.coeFn_toLp (g j.val) (by norm_num:(2:ℝ≥0∞)≠0) volume] with x h1 h2 h3 h4
  rw [h1,h2,h3,Pi.smul_apply,h4]
  rfl

theorem actualCrossingRowVector_output (I:Finset ℕ)(α p:ℝ)(g:ℕ→SchwartzMap ℝ ℂ)(A:ℕ→ActualL2Operator):
    actualWeightedOperator I (3/2-α) ((α-1)/2) A (actualCrossingRowVector I (3/2-α) p g)=
      ∑j:I,(2:ℝ)^(-(j.val:ℝ)*actualCrossingOrder α p) • A j.val ((g j.val).toLp 2 volume):=by
  unfold actualWeightedOperator
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [LinearMap.smul_apply,LinearMap.comp_apply,ContinuousLinearMap.coe_coe]
  change (2:ℝ)^(-(j.val:ℝ)*((α-1)/2))•A j.val (actualInputRow j (actualCrossingRowVector I (3/2-α) p g))=_
  rw [actualCrossingRowVector_row]
  have hA:=((A j.val).restrictScalars ℝ).map_smul ((2:ℝ)^(-((j.val:ℝ)*(3/2-α)/p))) ((g j.val).toLp 2 volume)
  change A j.val (((2:ℝ)^(-((j.val:ℝ)*(3/2-α)/p))) • ((g j.val).toLp 2 volume)) =
    ((2:ℝ)^(-((j.val:ℝ)*(3/2-α)/p))) • A j.val ((g j.val).toLp 2 volume) at hA
  rw [hA,smul_smul,←Real.rpow_add (by norm_num:0<(2:ℝ))]
  congr 2
  unfold actualCrossingOrder
  ring

end
end R532
