module
public import R532.ActualAnnularDyadicFrequency
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace R532
open Set MeasureTheory
open scoped BigOperators
noncomputable section

theorem annular_sum_pairs {A:Type*}[AddCommMonoid A](f:ℕ→A)(n:ℕ):
    (∑k∈Finset.range (2*n),f k)=∑k∈Finset.range n,(f (2*k)+f (2*k+1)):=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [show 2*(n+1)=2*n+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_succ,ih]
    ac_rfl

def annularStepIntegral (m F:ℝ→ℂ)(j:ℕ):ℂ:=
  ∑k∈Finset.range (2^j),m (annularFreqLeft j k)*annularFreqIntegral F j k

theorem annularStepIntegral_difference (m F:ℝ→ℂ)(hF:Integrable F)(j:ℕ):
    annularStepIntegral m F (j+1)-annularStepIntegral m F j=
      ∑k∈Finset.range (2^j),
        (m (annularFreqLeft (j+1) (2*k+1))-m (annularFreqLeft j k))*
          annularFreqIntegral F (j+1) (2*k+1):=by
  unfold annularStepIntegral
  rw[pow_succ,mul_comm (2^j) 2,annular_sum_pairs,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [annularFreqLeft_even,annularFreqIntegral_split F hF j k]
  ring

/-- Disjoint parent left halves exhaust at most the full variation, so
one bound controls every dyadic refinement with no cardinality loss. -/
theorem annularStep_variation (m:ℝ→ℂ)(hm:ContDiff ℝ 1 m)
    (hInt:Integrable (deriv m))(j:ℕ):
    ∑k∈Finset.range (2^j),‖m (annularFreqLeft (j+1) (2*k+1))-m (annularFreqLeft j k)‖ ≤
      ∫x,‖deriv m x‖:=by
  let S(k:ℕ):Set ℝ:=annularFreqCell (j+1) (2*k)
  have hS:∀k,MeasurableSet (S k):=fun k=>annularFreqCell_measurable _ _
  have hdis:((Finset.range (2^j)):Set ℕ).PairwiseDisjoint S:=by
    intro k hk l hl hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact annularFreqCell_disjoint _ (by omega)
    · exact (annularFreqCell_disjoint (j+1) (k:=2*l) (l:=2*k) (by omega)).symm
  have hterm:∀k,‖m (annularFreqLeft (j+1) (2*k+1))-m (annularFreqLeft j k)‖≤∫x in S k,‖deriv m x‖:=by
    intro k
    let a:=annularFreqLeft j k
    let b:=annularFreqLeft (j+1) (2*k+1)
    have hab:a≤b:=by dsimp[a,b];rw[annularFreqLeft_odd];have H:=annularFreqWidth_pos j;linarith
    have hFTC: ∫x in a..b,deriv m x=m b-m a:=
      intervalIntegral.integral_deriv_eq_sub (fun x _=>hm.differentiable (by norm_num) x) hInt.intervalIntegrable
    change ‖m b-m a‖≤_
    rw[←hFTC,intervalIntegral.integral_of_le hab]
    have h0:‖∫x in Ioc a b,deriv m x‖≤∫x in Ioc a b,‖deriv m x‖:=norm_integral_le_integral_norm _
    refine h0.trans_eq ?_
    have hI:S k=Ico a b:=by unfold S annularFreqCell a b;rw[annularFreqLeft_even]
    rw[hI]
    exact integral_Ico_eq_integral_Ioc.symm
  calc
    _≤∑k∈Finset.range (2^j),∫x in S k,‖deriv m x‖:=Finset.sum_le_sum fun k _=>hterm k
    _=∫x in ⋃k∈Finset.range (2^j),S k,‖deriv m x‖:=by
      rw[integral_biUnion_finset _ (fun k _=>hS k) hdis (fun _ _=>hInt.norm.integrableOn)]
    _≤_:=setIntegral_le_integral hInt.norm (ae_of_all _ fun _=>norm_nonneg _)

theorem annularStep_difference_bound (m F:ℝ→ℂ)(hF:Integrable F)(hm:ContDiff ℝ 1 m)
    (hmInt:Integrable (deriv m))(j:ℕ)(B:ℝ)(hB:0≤B)
    (hProj:∀k<2^(j+1),‖annularFreqIntegral F (j+1) k‖≤B):
    ‖annularStepIntegral m F (j+1)-annularStepIntegral m F j‖≤B*(∫x,‖deriv m x‖):=by
  rw[annularStepIntegral_difference m F hF j]
  refine (norm_sum_le _ _).trans ?_
  calc
    _≤∑k∈Finset.range (2^j),
      ‖m (annularFreqLeft (j+1) (2*k+1))-m (annularFreqLeft j k)‖*B:=by
        apply Finset.sum_le_sum
        intro k hk
        rw[norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply hProj
        rw[pow_succ]
        have H:=Finset.mem_range.mp hk
        omega
    _=B*(∑k∈Finset.range (2^j),‖m (annularFreqLeft (j+1) (2*k+1))-m (annularFreqLeft j k)‖):=by
      rw[←Finset.sum_mul,mul_comm]
    _≤_:=mul_le_mul_of_nonneg_left (annularStep_variation m hm hmInt j) hB

end
end R532
