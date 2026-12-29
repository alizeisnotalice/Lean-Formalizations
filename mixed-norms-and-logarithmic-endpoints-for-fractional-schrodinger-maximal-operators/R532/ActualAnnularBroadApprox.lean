module
public import R532.ActualAnnularBroadBase

@[expose] public section
namespace R532
open Set MeasureTheory
open scoped BigOperators NNReal
noncomputable section

theorem annularFreq_sum_partition (F:ℝ→ℂ)(hF:Integrable F)(j n:ℕ):
    ∑k∈Finset.range n,annularFreqIntegral F j k=∫x in Ico (annularFreqLeft j 0) (annularFreqLeft j n),F x:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw[Finset.sum_range_succ,ih,annularFreqIntegral,annularFreqCell,
      ←setIntegral_union (by
        apply Set.disjoint_left.mpr
        intro x hx hy
        exact (not_le_of_gt hx.2) hy.1) measurableSet_Ico hF.integrableOn hF.integrableOn]
    congr 2
    ext x
    simp only [mem_union,mem_Ico]
    have h0:=annularFreqLeft_mono j (show 0≤n by omega)
    have h1:=annularFreqLeft_mono j (show n≤n+1 by omega)
    constructor
    · intro h
      rcases h with h|h
      · exact ⟨h.1,h.2.trans_le h1⟩
      · exact ⟨h0.trans h.1,h.2⟩
    · intro h
      by_cases H:x<annularFreqLeft j n
      · exact Or.inl ⟨h.1,H⟩
      · exact Or.inr ⟨le_of_not_gt H,h.2⟩

theorem annularFreqLeft_start (j:ℕ):annularFreqLeft j 0= -2:=by simp[annularFreqLeft]
theorem annularFreqLeft_end (j:ℕ):annularFreqLeft j (2^j)=2:=by
  unfold annularFreqLeft annularFreqWidth
  push_cast
  field_simp
  <;> ring

theorem annularFreq_sum (F:ℝ→ℂ)(hF:Integrable F)(j:ℕ):
    ∑k∈Finset.range (2^j),annularFreqIntegral F j k=∫x in Ico (-2:ℝ) 2,F x:=by
  rw[annularFreq_sum_partition F hF,annularFreqLeft_start,annularFreqLeft_end]

theorem annularFreq_sum_real (F:ℝ→ℝ)(hF:Integrable F)(j n:ℕ):
    ∑k∈Finset.range n,∫x in annularFreqCell j k,F x=
      ∫x in Ico (annularFreqLeft j 0) (annularFreqLeft j n),F x:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw[Finset.sum_range_succ,ih,annularFreqCell,
      ←setIntegral_union (by
        apply Set.disjoint_left.mpr
        intro x hx hy
        exact (not_le_of_gt hx.2) hy.1) measurableSet_Ico hF.integrableOn hF.integrableOn]
    congr 2
    ext x
    simp only [mem_union,mem_Ico]
    have h0:=annularFreqLeft_mono j (show 0≤n by omega)
    have h1:=annularFreqLeft_mono j (show n≤n+1 by omega)
    constructor
    · intro h
      rcases h with h|h
      · exact ⟨h.1,h.2.trans_le h1⟩
      · exact ⟨h0.trans h.1,h.2⟩
    · intro h
      by_cases H:x<annularFreqLeft j n
      · exact Or.inl ⟨h.1,H⟩
      · exact Or.inr ⟨le_of_not_gt H,h.2⟩

/-- Fine cutoff error follows directly from actual Lipschitz control
and the integral on the true dyadic partition. -/
theorem annularStep_approx (m F:ℝ→ℂ)(hF:Integrable F)(hMF:Integrable (fun x=>m x*F x))
    (j:ℕ)(L:ℝ≥0)(hm:LipschitzWith L m):
    ‖(∫x in Ico (-2:ℝ) 2,m x*F x)-annularStepIntegral m F j‖≤
      (L:ℝ)*annularFreqWidth j*(∫x,‖F x‖):=by
  rw[←annularFreq_sum (fun x=>m x*F x) hMF j,annularStepIntegral,←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm:∀k,‖annularFreqIntegral (fun x=>m x*F x) j k-
      m (annularFreqLeft j k)*annularFreqIntegral F j k‖ ≤
      ((L:ℝ)*annularFreqWidth j)*(∫x in annularFreqCell j k,‖F x‖):=by
    intro k
    unfold annularFreqIntegral
    rw[←integral_const_mul,←integral_sub hMF.integrableOn (hF.const_mul _).integrableOn]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw[←integral_const_mul]
    apply setIntegral_mono_on
    · exact (hMF.sub (hF.const_mul _)).norm.integrableOn
    · exact (hF.norm.const_mul _).integrableOn
    · exact annularFreqCell_measurable _ _
    · intro x hx
      rw[←sub_mul,norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hLip:=hm.dist_le_mul x (annularFreqLeft j k)
      rw[dist_eq_norm,Real.dist_eq] at hLip
      refine hLip.trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
      have hl:annularFreqLeft j k≤x:=hx.1
      have hr:x<annularFreqLeft j (k+1):=hx.2
      rw[abs_of_nonneg (sub_nonneg.mpr hl)]
      unfold annularFreqLeft at *
      push_cast at hr
      linarith
  calc
    _≤∑k∈Finset.range (2^j),((L:ℝ)*annularFreqWidth j)*(∫x in annularFreqCell j k,‖F x‖):=
      Finset.sum_le_sum fun k _=>hterm k
    _=((L:ℝ)*annularFreqWidth j)*(∫x in Ico (-2:ℝ) 2,‖F x‖):=by
      rw[←Finset.mul_sum,annularFreq_sum_real _ hF.norm,annularFreqLeft_start,annularFreqLeft_end]
    _≤_:=mul_le_mul_of_nonneg_left (setIntegral_le_integral hF.norm (ae_of_all _ fun _=>norm_nonneg _))
      (mul_nonneg L.coe_nonneg (annularFreqWidth_pos _).le)

end
end R532
