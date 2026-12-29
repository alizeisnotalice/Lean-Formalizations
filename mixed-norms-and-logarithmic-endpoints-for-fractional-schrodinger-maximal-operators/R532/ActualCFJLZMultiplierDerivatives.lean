module
public import R532.ActualCFJLZTreeMultiplier

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem smoothTransition_iterated_zero {j:ℕ}(hj:0<j){x:ℝ}(hx:x∉Icc (0:ℝ) 1):
    iteratedDeriv j Real.smoothTransition x=0:=by
  have H:x<0∨1<x:=by simpa only [Set.mem_Icc,not_and_or,not_le] using hx
  rcases H with h|h
  · have he:Real.smoothTransition=ᶠ[𝓝 x](fun _:ℝ=>0):=by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [he.iteratedDeriv_eq j,iteratedDeriv_const]
    simp [Nat.ne_of_gt hj]
  · have he:Real.smoothTransition=ᶠ[𝓝 x](fun _:ℝ=>1):=by
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [he.iteratedDeriv_eq j,iteratedDeriv_const]
    simp [Nat.ne_of_gt hj]

theorem smoothTransition_iterated_bound (j:ℕ):
    ∃C:ℝ,1 ≤ C∧∀x,|iteratedDeriv j Real.smoothTransition x| ≤ C:=by
  by_cases hj:j=0
  · subst j
    exact ⟨1,le_rfl,fun x=>by simp [abs_of_nonneg (Real.smoothTransition.nonneg x),Real.smoothTransition.le_one]⟩
  · have hc:Continuous (fun x=>|iteratedDeriv j Real.smoothTransition x|):=
      (ContDiff.continuous_iteratedDeriv' j Real.smoothTransition.contDiff).abs
    obtain ⟨x,hx,hmax⟩:=isCompact_Icc.exists_isMaxOn (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by simp⟩) hc.continuousOn
    refine ⟨max 1 |iteratedDeriv j Real.smoothTransition x|,le_max_left _ _,?_⟩
    intro y
    by_cases hy:y ∈ Icc (0:ℝ) 1
    · exact (hmax hy).trans (le_max_right _ _)
    · rw [smoothTransition_iterated_zero (Nat.pos_of_ne_zero hj) hy,abs_zero]
      exact zero_le_one.trans (le_max_left _ _)

theorem smoothTransition_affine_derivative (j:ℕ)(H a:ℝ):
    iteratedDeriv j (fun x=>Real.smoothTransition (H*(x-a)+1)) =
      fun x=>H^j*iteratedDeriv j Real.smoothTransition (H*(x-a)+1):=by
  let b:=1-H*a
  let f:=fun x:ℝ=>Real.smoothTransition (x+b)
  have hf:ContDiff ℝ j f:=Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  have he:(fun x=>Real.smoothTransition (H*(x-a)+1))=(fun x=>f (H*x)):=by
    funext x
    unfold f b
    congr 1
    ring
  rw [he,iteratedDeriv_comp_const_mul hf]
  unfold f
  rw [iteratedDeriv_comp_add_const]
  funext x
  congr 2
  unfold b
  ring

theorem smoothTransition_affine_derivative_support (j:ℕ)(hj:0<j){H:ℝ}(hH:0<H)(a:ℝ):
    Function.support (iteratedDeriv j (fun x=>Real.smoothTransition (H*(x-a)+1)))⊆Icc (a-1/H) a:=by
  intro x hx
  by_contra! h
  have hh:H*(x-a)+1∉Icc (0:ℝ) 1:=by
    intro hmem
    have hm:0 ≤ H*(x-a)+1∧H*(x-a)+1 ≤ 1:=hmem
    apply h
    refine ⟨?_,?_⟩
    · apply (sub_le_iff_le_add).mpr
      have hL: -(1:ℝ) ≤ H*(x-a):=by linarith
      have hL':-(1/H) ≤ x-a:=by
        apply (le_of_mul_le_mul_left _ hH)
        have H':H*(-(1/H))= -1:=by field_simp [hH.ne']
        rwa [H']
      linarith
    · exact sub_nonpos.mp (nonpos_of_mul_nonpos_left (by linarith only [hm.2]) hH)
  apply hx
  rw [smoothTransition_affine_derivative]
  change H^j*iteratedDeriv j Real.smoothTransition (H*(x-a)+1)=0
  rw [smoothTransition_iterated_zero hj hh,mul_zero]

theorem smoothTransition_affine_derivative_L1 (j:ℕ){H:ℝ}(hH:0<H)(a C:ℝ)
    (hC:0 ≤ C)(hBound:∀x,|iteratedDeriv (j+1) Real.smoothTransition x| ≤ C):
    Integrable (iteratedDeriv (j+1) (fun x=>Real.smoothTransition (H*(x-a)+1))) ∧
      ∫x,|iteratedDeriv (j+1) (fun x=>Real.smoothTransition (H*(x-a)+1)) x|  ≤  C*H^j :=by
  let f:=iteratedDeriv (j+1) (fun x=>Real.smoothTransition (H*(x-a)+1))
  let I:=Icc (a-1/H) a
  have hS:Function.support f⊆I:=smoothTransition_affine_derivative_support (j+1) (by omega) hH a
  have hf:Continuous f:=by
    apply ContDiff.continuous_iteratedDeriv'
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const)
  have hComp:HasCompactSupport f:=HasCompactSupport.of_support_subset_isCompact isCompact_Icc hS
  have hint:Integrable f:=hf.integrable_of_hasCompactSupport hComp
  refine ⟨hint,?_⟩
  have hB:∀x,|f x| ≤ H^(j+1)*C:=by
    intro x
    unfold f
    rw [smoothTransition_affine_derivative]
    change |H^(j+1)*iteratedDeriv (j+1) Real.smoothTransition (H*(x-a)+1)| ≤ _
    rw [abs_mul,abs_of_nonneg (pow_nonneg hH.le _)]
    exact mul_le_mul_of_nonneg_left (hBound _) (pow_nonneg hH.le _)
  have hM:MeasurableSet I:=measurableSet_Icc
  have he:(fun x=>|f x|)=I.indicator (fun x=>|f x|):=by
    funext x
    by_cases hx:x ∈ I
    · simp [Set.indicator_of_mem hx]
    · have h0:f x=0:=by by_contra! HH;exact hx (hS HH)
      simp [Set.indicator_of_notMem hx,h0]
  change (∫x,|f x|) ≤ _
  rw [he,integral_indicator hM]
  calc
    _ ≤ ∫_ in I,H^(j+1)*C:=setIntegral_mono_on hint.norm.integrableOn
      (integrableOn_const (by unfold I;exact measure_Icc_lt_top.ne)) hM (fun x _=>hB x)
    _=(1/H)*(H^(j+1)*C):=by
      rw [setIntegral_const,smul_eq_mul]
      congr 1
      unfold I Measure.real
      rw [Real.volume_Icc,ENNReal.toReal_ofReal (by linarith [show 0 ≤ 1/H by positivity])]
      ring
    _=_:=by rw [pow_succ];field_simp [hH.ne']

end R532.CFJLZSelection
