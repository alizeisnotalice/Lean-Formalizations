module
public import R532.ActualABCSlopeToWeak
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
namespace R532.OS29
open Set Finset MeasureTheory
open scoped Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1200000

/-- Actual interval probability law, with half width d/4. -/
def abcCell (d x:ℝ):Measure ℝ :=
  (ENNReal.ofReal (d/2))⁻¹ • volume.restrict (Icc (x-d/4) (x+d/4))

/-- Uniform mixture of literal interval probabilities, retaining all
index multiplicities. -/
def abcSmear {ι:Type*}(d:ℝ)(S:Finset ι)(f:ι→ℝ):Measure ℝ :=
  ((S.card:ℝ≥0∞)⁻¹) • ∑i∈S,abcCell d (f i)

theorem abcCell_probability {d:ℝ}(hd:0<d)(x:ℝ):IsProbabilityMeasure (abcCell d x):=by
  constructor
  unfold abcCell
  rw [smul_apply,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Icc]
  rw [show x + d/4-(x-d/4)=d/2 by ring]
  exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top

theorem abcSmear_probability {ι:Type*}{d:ℝ}(hd:0<d)(S:Finset ι)(hS:S.Nonempty)(f:ι→ℝ):
    IsProbabilityMeasure (abcSmear d S f):=by
  constructor
  unfold abcSmear
  rw [smul_apply,Measure.finsetSum_apply,smul_eq_mul]
  have hEq:∀i∈S,abcCell d (f i) univ=1:=fun i hi=>(abcCell_probability hd (f i)).measure_univ
  rw [Finset.sum_congr rfl hEq,Finset.sum_const,nsmul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hS.card_ne_zero) (ENNReal.natCast_ne_top _)

theorem abcCell_support {d:ℝ}(hd:0<d)(x:ℝ):
    abcCell d x (Icc (x-d/4) (x+d/4))ᶜ=0:=by
  unfold abcCell
  rw [smul_apply,Measure.restrict_apply measurableSet_Icc.compl,Set.compl_inter_self,measure_empty,smul_zero]

theorem abcCell_ball_small {d:ℝ}(hd:0<d)(x y r:ℝ):
    abcCell d x (Icc (y-r) (y+r))≤(ENNReal.ofReal (d/2))⁻¹*ENNReal.ofReal (2*r):=by
  unfold abcCell
  rw [smul_apply,Measure.restrict_apply measurableSet_Icc,smul_eq_mul]
  gcongr
  refine (measure_mono Set.inter_subset_left).trans_eq ?_
  rw [Real.volume_Icc,show y+r-(y-r)=2*r by ring]

theorem abcCell_ball_zero {d:ℝ}(hd:0<d)(x y r:ℝ)(h: r+d/4 < |x-y|):
    abcCell d x (Icc (y-r) (y+r))=0:=by
  unfold abcCell
  rw [smul_apply,Measure.restrict_apply measurableSet_Icc,smul_eq_mul]
  have he:Icc (y-r) (y+r) ∩ Icc (x-d/4) (x+d/4)=∅:=by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hy:|z-y|≤r:=abs_le.mpr ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩
    have hx:|x-z|≤d/4:=abs_le.mpr ⟨by linarith [hz.2.2],by linarith [hz.2.1]⟩
    exact (not_lt_of_ge ((abs_sub_le x z y).trans (by linarith))) h
  rw [he,measure_empty,mul_zero]

/-- ENNReal mass of the true interval mixture is bounded by the
number of contributing centers times the actual single-cell bound. -/
theorem abcSmear_ball_count {ι:Type*}{d:ℝ}(hd:0<d)(S:Finset ι)(f:ι→ℝ)
    (y r:ℝ){R:ℝ}(hR:r+d/4≤R) (M:ℝ≥0∞)
    (hM:∀i∈S,abcCell d (f i) (Icc (y-r) (y+r))≤M):
    abcSmear d S f (Icc (y-r) (y+r)) ≤
      (S.card:ℝ≥0∞)⁻¹*((S.filter fun i=>|f i-y|≤R).card:ℝ≥0∞)*M:=by
  unfold abcSmear
  rw [smul_apply,Measure.finsetSum_apply,smul_eq_mul,mul_assoc]
  gcongr
  calc
    _≤∑i∈S,if |f i-y|≤R then M else 0:=by
      apply Finset.sum_le_sum
      intro i hi
      split_ifs with h
      · exact hM i hi
      · rw [abcCell_ball_zero hd _ _ _ (hR.trans_lt (lt_of_not_ge h))]
    _=_:=by rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    
end
end R532.OS29
