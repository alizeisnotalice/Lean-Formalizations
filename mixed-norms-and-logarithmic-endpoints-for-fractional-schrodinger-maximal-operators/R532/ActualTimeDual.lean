module
public import R532.ActualTimeAdjointSum
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

theorem actualNorm_toReal_integral {X:Type*}[MeasurableSpace X](μ:Measure X)
    {f:X→ℂ}(hf:AEStronglyMeasurable f μ){p:ℝ}(hp:0<p):
    (eLpNorm' f p μ).toReal=(∫x,‖f x‖^p∂μ)^(1/p):=by
  rw [eLpNorm'_eq_lintegral_eNorm,←ENNReal.toReal_rpow]
  congr 1
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x=>Real.rpow_nonneg (norm_nonneg _) _)
    (hf.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable]
  congr 1
  apply lintegral_congr
  intro x
  rw [← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

theorem actualL2_holder {p q:ℝ}(hpq:p.HolderConjugate q)(f g:ActualL2)
    (hf:MemLp (f:ℝ→ℂ) (ENNReal.ofReal p) volume)
    (hg:MemLp (g:ℝ→ℂ) (ENNReal.ofReal q) volume):
    ‖⟪f,g⟫_ℂ‖≤(eLpNorm' (f:ℝ→ℂ) p volume).toReal*(eLpNorm' (g:ℝ→ℂ) q volume).toReal:=by
  rw [L2.inner_def,actualNorm_toReal_integral volume hf.aestronglyMeasurable hpq.pos,
    actualNorm_toReal_integral volume hg.aestronglyMeasurable hpq.symm.pos]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae (L2.integrable_inner f g).norm ?_
    (ae_of_all _ fun x=>norm_inner_le_norm (f x) (g x))).trans (integral_mul_norm_le_Lp_mul_Lq hpq hf hg)
  have hh:MemLp (fun x=>‖f x‖*‖g x‖) 1 volume:=(Lp.memLp f).norm.mul (Lp.memLp g).norm
  exact memLp_one_iff_integrable.mp hh

theorem actualTimeDual_memLp (F:ActualTimeFamily)
    (E:Set ℝ)(hE:MeasurableSet E)(hV:volume E≠⊤)(h:ℝ→ℂ)(hh:ActualSupportedTest E h)(j:ℕ):
    let u:ActualL2:=(actualSupportedTest_memLp hh hE hV).toLp h
    MemLp ((F.B j).adjoint u:ℝ→ℂ) (ENNReal.ofReal F.p) volume:=by
  intro u
  apply (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr (zero_lt_one.trans F.hp))).2
  rw [actualNorm_finite volume (Lp.aestronglyMeasurable _) (zero_lt_one.trans F.hp)]
  exact lt_of_le_of_lt (F.full E hE hV h hh j) ENNReal.ofReal_lt_top

def actualPhaseTest (E:Set ℝ)(f:ActualL2):ℝ→ℂ:=
  E.indicator (fun x=>‖f x‖⁻¹ • f x)

theorem actualPhaseTest_supported (E:Set ℝ)(f:ActualL2)(hE:MeasurableSet E):
    ActualSupportedTest E (actualPhaseTest E f):=by
  refine ⟨(((Lp.stronglyMeasurable f).measurable.norm.inv).smul (Lp.stronglyMeasurable f).measurable).indicator hE,
    ?_,fun x hx=>indicator_of_notMem hx _⟩
  intro x
  unfold actualPhaseTest
  by_cases hx:x∈E
  · rw [indicator_of_mem hx,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    by_cases hz:f x=0
    · simp [hz]
    · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  · rw [indicator_of_notMem hx,norm_zero];norm_num

theorem actualPhaseTest_pair (E:Set ℝ)(f:ActualL2)(hE:MeasurableSet E)(hV:volume E≠⊤):
    let u:ActualL2:=(actualSupportedTest_memLp (actualPhaseTest_supported E f hE) hE hV).toLp (actualPhaseTest E f)
    (⟪u,f⟫_ℂ).re=∫x in E,‖f x‖:=by
  intro u
  change RCLike.re ⟪u,f⟫_ℂ=_
  rw [L2.inner_def,←integral_re (L2.integrable_inner u f),←integral_indicator hE]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (actualSupportedTest_memLp (actualPhaseTest_supported E f hE) hE hV)] with x hx
  change (⟪u x,f x⟫_ℂ).re=E.indicator (fun x=>‖f x‖) x
  rw [hx]
  unfold actualPhaseTest
  by_cases h:x∈E
  · rw [indicator_of_mem h,indicator_of_mem h]
    change RCLike.re ⟪‖f x‖⁻¹ • f x,f x⟫_ℂ=‖f x‖
    rw [←real_inner_eq_re_inner,real_inner_smul_left,real_inner_self_eq_norm_sq]
    by_cases hz:f x=0
    · simp [hz]
    · field_simp [norm_ne_zero_iff.mpr hz]
  · simp [indicator_of_notMem h]

namespace ActualTimeFamily

def finiteOutput (F:ActualTimeFamily)(I:Finset ℕ)(g:ℕ→ActualL2):ActualL2:=
  ∑j∈I,F.B j (g j)

theorem actual_restricted_dual (F:ActualTimeFamily)(hpq:F.v⁻¹<F.p)
    {a:ℝ}(hpa:F.p.HolderConjugate a)(I:Finset ℕ)(g:ℕ→ActualL2)
    (hg:∀j∈I,MemLp (g j:ℝ→ℂ) (ENNReal.ofReal a) volume)
    (E:Set ℝ)(hE:MeasurableSet E)(hV:volume E≠⊤)(h:ℝ→ℂ)(hh:ActualSupportedTest E h):
    let u:ActualL2:=(actualSupportedTest_memLp hh hE hV).toLp h
    ‖⟪u,F.finiteOutput I g⟫_ℂ‖≤
      F.adjointSumConstant^F.p⁻¹*(volume E).toReal^F.v*
        (∑j∈I,(eLpNorm' (g j:ℝ→ℂ) a volume).toReal^a)^a⁻¹:=by
  intro u
  obtain ⟨hfin,hS,hSum⟩:=F.actual_adjoint_summation hpq E hE hV h hh
  let z:ℕ→ℝ:=fun j=>(F.adjointENorm u j).toReal
  let w:ℕ→ℝ:=fun j=>(eLpNorm' (g j:ℝ→ℂ) a volume).toReal
  have hZn:∀j,0≤z j:=fun j=>ENNReal.toReal_nonneg
  have hWn:∀j,0≤w j:=fun j=>ENNReal.toReal_nonneg
  have hZ:∑j∈I,z j^F.p≤F.adjointSumConstant*(volume E).toReal^(F.v*F.p):=
    (hS.sum_le_tsum I (fun j _=>Real.rpow_nonneg (hZn j) _)).trans hSum
  unfold finiteOutput
  rw [inner_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    (∑j∈I,‖⟪u,F.B j (g j)⟫_ℂ‖)≤∑j∈I,z j*w j:=by
      apply Finset.sum_le_sum
      intro j hj
      rw [←ContinuousLinearMap.adjoint_inner_left]
      exact actualL2_holder hpa _ _ (actualTimeDual_memLp F E hE hV h hh j) (hg j hj)
    _≤(∑j∈I,z j^F.p)^(1/F.p)*(∑j∈I,w j^a)^(1/a):=
      Real.inner_le_Lp_mul_Lq_of_nonneg I hpa (fun j _=>hZn j) (fun j _=>hWn j)
    _≤_:=by
      have hW:0≤(∑j∈I,w j^a)^(1/a):=Real.rpow_nonneg
        (Finset.sum_nonneg fun j _=>Real.rpow_nonneg (hWn j) _) _
      have hB:=Real.rpow_le_rpow (Finset.sum_nonneg fun j _=>Real.rpow_nonneg (hZn j) _) hZ (one_div_nonneg.mpr hpa.pos.le)
      rw [Real.mul_rpow F.adjointSumConstant_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _),
        ←Real.rpow_mul ENNReal.toReal_nonneg,show F.v*F.p*(1/F.p)=F.v by field_simp [hpa.pos.ne']] at hB
      simp only [one_div] at hB hW ⊢
      exact mul_le_mul_of_nonneg_right hB hW

theorem actual_restricted_output (F:ActualTimeFamily)(hpq:F.v⁻¹<F.p)
    {a:ℝ}(hpa:F.p.HolderConjugate a)(I:Finset ℕ)(g:ℕ→ActualL2)
    (hg:∀j∈I,MemLp (g j:ℝ→ℂ) (ENNReal.ofReal a) volume)
    (E:Set ℝ)(hE:MeasurableSet E)(hV:volume E≠⊤):
    (∫x in E,‖F.finiteOutput I g x‖)≤
      F.adjointSumConstant^F.p⁻¹*(volume E).toReal^F.v*
        (∑j∈I,(eLpNorm' (g j:ℝ→ℂ) a volume).toReal^a)^a⁻¹:=by
  let f:=F.finiteOutput I g
  have hh:=actualPhaseTest_supported E f hE
  have H:=F.actual_restricted_dual hpq hpa I g hg E hE hV (actualPhaseTest E f) hh
  rw [←actualPhaseTest_pair E f hE hV]
  exact (Complex.re_le_norm _).trans H

end ActualTimeFamily
end
end R532
