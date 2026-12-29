module
public import R532.ActualCrossingRowsFinal
public import R532.ActualMixedPacketBasic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def actualCrossingLowBump:ContDiffBump (0:ℝ):=⟨6/5,9/5,by norm_num,by norm_num⟩
def actualCrossingBigBump:ContDiffBump (0:ℝ):=⟨9/5,2,by norm_num,by norm_num⟩
def actualCrossingSmallBump:ContDiffBump (0:ℝ):=⟨1/2,3/5,by norm_num,by norm_num⟩

def actualCrossingLowCutoff (ξ:ℝ):ℂ:=(actualCrossingLowBump ξ:ℂ)
def actualCrossingDyadicCutoff (ξ:ℝ):ℂ:=actualCrossingLowCutoff ξ-actualCrossingLowCutoff (2*ξ)
def actualCrossingOuterCutoff (ξ:ℝ):ℂ:=((actualCrossingBigBump ξ-actualCrossingSmallBump ξ:ℝ):ℂ)

theorem actualCrossing_bump_zero (b:ContDiffBump (0:ℝ)){ξ:ℝ}(h:b.rOut≤|ξ|):b ξ=0:=by
  by_contra hn
  have hz:ξ∈Function.support b:=hn
  rw [b.support_eq] at hz
  rw [mem_ball,Real.dist_eq,sub_zero] at hz
  exact not_lt_of_ge h hz

theorem actualCrossing_bump_one (b:ContDiffBump (0:ℝ)){ξ:ℝ}(h:|ξ|≤b.rIn):b ξ=1:=
  b.one_of_mem_closedBall (by rwa [mem_closedBall,Real.dist_eq,sub_zero])

theorem actualCrossingLowCutoff_one {ξ:ℝ}(h:|ξ|≤6/5):actualCrossingLowCutoff ξ=1:=by
  unfold actualCrossingLowCutoff
  rw [actualCrossing_bump_one actualCrossingLowBump h,Complex.ofReal_one]

theorem actualCrossingLowCutoff_zero {ξ:ℝ}(h:9/5≤|ξ|):actualCrossingLowCutoff ξ=0:=by
  unfold actualCrossingLowCutoff
  rw [actualCrossing_bump_zero actualCrossingLowBump h,Complex.ofReal_zero]

theorem actualCrossingLowCutoff_smooth:ContDiff ℝ ∞ actualCrossingLowCutoff:=
  Complex.ofRealCLM.contDiff.comp actualCrossingLowBump.contDiff

theorem actualCrossingDyadicCutoff_smooth:ContDiff ℝ ∞ actualCrossingDyadicCutoff:=
  actualCrossingLowCutoff_smooth.sub (actualCrossingLowCutoff_smooth.comp (contDiff_const.mul contDiff_id))

theorem actualCrossingOuterCutoff_smooth:ContDiff ℝ ∞ actualCrossingOuterCutoff:=
  Complex.ofRealCLM.contDiff.comp (actualCrossingBigBump.contDiff.sub actualCrossingSmallBump.contDiff)

theorem actualCrossingDyadicCutoff_nonzero {ξ:ℝ}(h:actualCrossingDyadicCutoff ξ≠0):
    3/5≤|ξ|∧|ξ|≤9/5:=by
  constructor
  · by_contra! h'
    have h1:|ξ|≤6/5:=by linarith
    have h2:|2*ξ|≤6/5:=by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)];linarith
    exact h (by unfold actualCrossingDyadicCutoff;rw [actualCrossingLowCutoff_one h1,actualCrossingLowCutoff_one h2,sub_self])
  · by_contra! h'
    have h2:9/5≤|2*ξ|:=by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)];linarith
    exact h (by unfold actualCrossingDyadicCutoff;rw [actualCrossingLowCutoff_zero h'.le,actualCrossingLowCutoff_zero h2,sub_zero])

theorem actualCrossingDyadicCutoff_support:
    FractionalAnnularSupport actualCrossingDyadicCutoff:=by
  intro ξ hξ
  by_contra hn
  have H:=actualCrossingDyadicCutoff_nonzero hn
  exact hξ ⟨by linarith [H.1],by linarith [H.2]⟩

theorem actualCrossingOuterCutoff_one {ξ:ℝ}(h:3/5≤|ξ|∧|ξ|≤9/5):actualCrossingOuterCutoff ξ=1:=by
  unfold actualCrossingOuterCutoff
  rw [actualCrossing_bump_one actualCrossingBigBump h.2,actualCrossing_bump_zero actualCrossingSmallBump h.1,sub_zero,Complex.ofReal_one]

theorem actualCrossingOuterCutoff_support:
    tsupport actualCrossingOuterCutoff⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2}:=by
  apply closure_minimal
  · intro ξ h
    have hn:actualCrossingOuterCutoff ξ≠0:=h
    constructor
    · by_contra! h'
      have hb:|ξ|≤9/5:=by linarith
      exact hn (by unfold actualCrossingOuterCutoff;rw [actualCrossing_bump_one actualCrossingBigBump hb,
        actualCrossing_bump_one actualCrossingSmallBump h'.le,sub_self,Complex.ofReal_zero])
    · by_contra! h'
      have hl:3/5≤|ξ|:=by linarith
      exact hn (by unfold actualCrossingOuterCutoff;rw [actualCrossing_bump_zero actualCrossingBigBump h'.le,
        actualCrossing_bump_zero actualCrossingSmallBump hl,sub_zero,Complex.ofReal_zero])
  · exact (isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs continuous_const)

theorem actualCrossingCutoff_product (ξ:ℝ):
    actualCrossingOuterCutoff ξ*actualCrossingDyadicCutoff ξ=actualCrossingDyadicCutoff ξ:=by
  by_cases hz:actualCrossingDyadicCutoff ξ=0
  · rw [hz,mul_zero]
  · rw [actualCrossingOuterCutoff_one (actualCrossingDyadicCutoff_nonzero hz),one_mul]

theorem actualCrossingDyadic_sum (n:ℕ)(ξ:ℝ):
    (∑j∈Finset.range n,actualCrossingDyadicCutoff (ξ/(2:ℝ)^j))=
      actualCrossingLowCutoff (2*ξ/(2:ℝ)^n)-actualCrossingLowCutoff (2*ξ):=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Finset.sum_range_succ,ih,actualCrossingDyadicCutoff]
    have h1:2*ξ/(2:ℝ)^(n+1)=ξ/(2:ℝ)^n:=by rw [pow_succ];ring
    have h2:2*(ξ/(2:ℝ)^n)=2*ξ/(2:ℝ)^n:=by ring
    rw [h1,h2]
    ring

theorem actualCrossingLowCutoff_norm (ξ:ℝ):‖actualCrossingLowCutoff ξ‖≤1:=by
  unfold actualCrossingLowCutoff
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg actualCrossingLowBump.nonneg]
  exact actualCrossingLowBump.le_one

end
end R532
