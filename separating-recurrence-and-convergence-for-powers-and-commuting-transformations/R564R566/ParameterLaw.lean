module
public import R564R566.DiscreteLaw
@[expose] public section
noncomputable section
open scoped BigOperators
open Set Finset MeasureTheory
namespace PTZ.R564R566

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite signed expectation of a genuine integer law. -/
def intAverage (w : IntWeights) (f : ℤ→E) : E :=
  w.coeff.sum (fun n c => c • f n)

theorem intAverage_eq_sum (w : IntWeights) (f : ℤ→E) (S : Finset ℤ)
    (hS : w.coeff.support ⊆ S) :
    intAverage w f = ∑ n∈S,w.coeff n • f n := by
  unfold intAverage Finsupp.sum
  exact sum_subset hS (fun n hn hns => by simp [Finsupp.notMem_support_iff.mp hns])

theorem intAverage_add (w v : IntWeights) (f : ℤ→E) :
    intAverage (w+v) f = intAverage w f + intAverage v f := by
  let S := w.coeff.support ∪ v.coeff.support
  have hS : (w+v).coeff.support ⊆ S := by simpa [S] using Finsupp.support_add (g₁:=w.coeff) (g₂:=v.coeff)
  rw [intAverage_eq_sum _ _ S hS,intAverage_eq_sum _ _ S subset_union_left,
    intAverage_eq_sum _ _ S subset_union_right,←sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  simp [add_smul]

theorem intAverage_neg (w : IntWeights) (f : ℤ→E) :
    intAverage (-w) f = -intAverage w f := by
  unfold intAverage Finsupp.sum
  simp [←sum_neg_distrib]

theorem intAverage_sub (w v : IntWeights) (f : ℤ→E) :
    intAverage (w-v) f = intAverage w f - intAverage v f := by
  simp [sub_eq_add_neg,intAverage_add,intAverage_neg]

theorem intAverage_single (n : ℤ) (c : ℝ) (f : ℤ→E) :
    intAverage (AddMonoidAlgebra.single n c) f = c • f n := by
  unfold intAverage
  rw [AddMonoidAlgebra.sum_single_index (by simp)]

theorem intAverage_sum {ι : Type*} (S : Finset ι) (w : ι→IntWeights) (f : ℤ→E) :
    intAverage (∑ i∈S,w i) f = ∑ i∈S,intAverage (w i) f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [intAverage]
  | @insert i S hi ih => simp [hi,sum_insert,intAverage_add,ih]

theorem intAverage_convolution (w v : IntWeights) (f : ℤ→E) :
    intAverage (w*v) f = intAverage w (fun d => intAverage v (fun h=>f (d+h))) := by
  rw [AddMonoidAlgebra.mul_def]
  unfold Finsupp.sum
  simp_rw [intAverage_sum,intAverage_single]
  unfold intAverage Finsupp.sum
  simp_rw [smul_sum,mul_smul]

theorem intAverage_translate (d : ℤ) (w : IntWeights) (f : ℤ→E) :
    intAverage (lawTranslate d w) f = intAverage w (fun h=>f (d+h)) := by
  rw [lawTranslate,intAverage_convolution,intAverage_single,one_smul]

theorem intAverage_norm_le (w : IntWeights) (f : ℤ→E) (B : ℝ)
    (hb : ∀ n, ‖f n‖ ≤ B) : ‖intAverage w f‖ ≤ lawL1 w * B := by
  unfold intAverage lawL1 Finsupp.sum
  refine (norm_sum_le _ _).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro n hn
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hb n) (abs_nonneg _)

theorem intAverage_prob_norm_le (w : IntWeights) (hw : IsFiniteProb w)
    (f : ℤ→E) (B : ℝ) (hb : ∀ n, ‖f n‖ ≤ B) :
    ‖intAverage w f‖ ≤ B := by
  have h := intAverage_norm_le w f B hb
  rwa [lawL1_eq_mass hw.1,hw.2,one_mul] at h

/-- Signed law replacement error, exactly the manuscript's l1 cost. -/
theorem intAverage_translation_error (w : IntWeights) (f : ℤ→E) (h : ℤ)
    (hb : ∀ s,‖f s‖≤1) :
    ‖intAverage w (fun s=>f (s+h))-intAverage w f‖ ≤
      lawL1 (lawTranslate h w-w) := by
  simp_rw [add_comm _ h]
  rw [←intAverage_translate,←intAverage_sub]
  simpa using intAverage_norm_le (lawTranslate h w-w) f 1 hb

/-- Exact expectation as a countable sum, despite parameter-dependent finite support. -/
theorem intAverage_eq_tsum (w : IntWeights) (f : ℤ→E) :
    intAverage w f = ∑' n, w.coeff n • f n := by
  unfold intAverage Finsupp.sum
  symm
  exact tsum_eq_sum (s:=w.coeff.support) (fun n hn=>by simp [Finsupp.notMem_support_iff.mp hn])

theorem intAverage_aestronglyMeasurable {P:Type*} [MeasurableSpace P] (μ:Measure P)
    (w:P→IntWeights) (f:ℤ→E) (hw:∀ n,Measurable (fun u=>(w u).coeff n)) :
    AEStronglyMeasurable (fun u=>intAverage (w u) f) μ := by
  classical
  let F : Finset ℤ → P → E := fun S u => ∑ n∈S,(w u).coeff n • f n
  apply aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter (Finset ℤ)) (f:=F)
  · intro S
    have H := Finset.aestronglyMeasurable_sum (μ:=μ) S (fun n _ => (hw n).aestronglyMeasurable.smul (aestronglyMeasurable_const (b:=f n)))
    convert H using 1
    ext u
    simp [F,Finset.sum_apply,Pi.smul_apply]
  · filter_upwards with u
    refine Filter.Tendsto.congr' ?_ (tendsto_const_nhds (x:=intAverage (w u) f))
    filter_upwards [Filter.eventually_ge_atTop (w u).coeff.support] with S hS
    exact intAverage_eq_sum (w u) f S hS

end PTZ.R564R566
