module
public import R532.ActualDiagonalFiniteStrong
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Finset Metric
open scoped Classical ENNReal NNReal Topology ContDiff BigOperators
noncomputable section

def diagonalLowBump:ContDiffBump (0:ℝ):=⟨5/4,3/2,by norm_num,by norm_num⟩
def diagonalOuterBump:ContDiffBump (0:ℝ):=⟨3/2,2,by norm_num,by norm_num⟩
def diagonalInnerBump:ContDiffBump (0:ℝ):=⟨1/2,5/8,by norm_num,by norm_num⟩

def diagonalLow (ξ:ℝ):ℂ:=(diagonalLowBump ξ:ℂ)
def diagonalPartition (ξ:ℝ):ℂ:=diagonalLow ξ-diagonalLow (2*ξ)
def diagonalWider (ξ:ℝ):ℂ:=(diagonalOuterBump ξ:ℂ)*(1-(diagonalInnerBump ξ:ℂ))

theorem diagonalLow_smooth:ContDiff ℝ ∞ diagonalLow:=Complex.ofRealCLM.contDiff.comp diagonalLowBump.contDiff
theorem diagonalPartition_smooth:ContDiff ℝ ∞ diagonalPartition:=
  diagonalLow_smooth.sub (diagonalLow_smooth.comp (contDiff_const.mul contDiff_id))
theorem diagonalWider_smooth:ContDiff ℝ ∞ diagonalWider:=
  (Complex.ofRealCLM.contDiff.comp diagonalOuterBump.contDiff).mul
    (contDiff_const.sub (Complex.ofRealCLM.contDiff.comp diagonalInnerBump.contDiff))

theorem diagonalLow_one {ξ:ℝ}(h:|ξ|≤5/4):diagonalLow ξ=1:=by
  unfold diagonalLow
  rw[diagonalLowBump.one_of_mem_closedBall (by simpa [diagonalLowBump,Real.dist_eq] using h)]
  norm_num

theorem diagonalLow_zero {ξ:ℝ}(h:3/2≤ |ξ|):diagonalLow ξ=0:=by
  unfold diagonalLow
  rw[diagonalLowBump.zero_of_le_dist (by simpa [diagonalLowBump,Real.dist_eq] using h)]
  norm_num

theorem diagonalLow_norm (ξ:ℝ):‖diagonalLow ξ‖≤1:=by
  unfold diagonalLow
  rw[Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg diagonalLowBump.nonneg]
  exact diagonalLowBump.le_one

theorem diagonalPartition_zero {ξ:ℝ}(h:|ξ|<5/8∨3/2 < |ξ|):diagonalPartition ξ=0:=by
  unfold diagonalPartition
  rcases h with h|h
  · rw[diagonalLow_one (by linarith),diagonalLow_one (by rw[abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))];linarith)]
    ring
  · rw[diagonalLow_zero h.le,diagonalLow_zero (by rw[abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))];linarith)]
    ring

theorem diagonalPartition_support:FractionalAnnularSupport diagonalPartition:=by
  intro x h
  by_cases H:|x|<5/8
  · exact diagonalPartition_zero (Or.inl H)
  · have H':(3/2:ℝ) < |x|:=by by_contra hn;exact h ⟨by linarith,by linarith[le_of_not_gt hn]⟩
    exact diagonalPartition_zero (Or.inr H')

theorem diagonalWider_support:tsupport diagonalWider⊆{ξ:ℝ|1/2≤ |ξ|∧|ξ|≤2}:=by
  have H:IsClosed {ξ:ℝ|1/2≤ |ξ|∧|ξ|≤2}:=(isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs continuous_const)
  apply H.closure_subset_iff.mpr
  intro x hx
  by_contra hn
  have hz:diagonalWider x=0:=by
    unfold diagonalWider
    by_cases h:|x|≤1/2
    · rw[diagonalInnerBump.one_of_mem_closedBall (by simpa[Real.dist_eq,diagonalInnerBump] using h)]
      simp
    · have hh:2 < |x|:=by by_contra h';exact hn ⟨(lt_of_not_ge h).le,le_of_not_gt h'⟩
      rw[diagonalOuterBump.zero_of_le_dist (by simpa[Real.dist_eq,diagonalOuterBump] using hh.le)]
      simp
  exact hx hz

theorem diagonalWider_partition (ξ:ℝ):diagonalWider ξ*diagonalPartition ξ=diagonalPartition ξ:=by
  by_cases H:5/8≤ |ξ|∧|ξ|≤3/2
  · have he:diagonalWider ξ=1:=by
      unfold diagonalWider
      rw[diagonalOuterBump.one_of_mem_closedBall (by simpa[Real.dist_eq,diagonalOuterBump] using H.2),
        diagonalInnerBump.zero_of_le_dist (by simpa[Real.dist_eq,diagonalInnerBump] using H.1)]
      simp
    rw[he,one_mul]
  · have H':|ξ|<5/8∨3/2 < |ξ|:=by
      by_cases hx:|ξ|<5/8
      · exact Or.inl hx
      · right
        by_contra hn
        exact H ⟨le_of_not_gt hx,le_of_not_gt hn⟩
    rw[diagonalPartition_zero H',mul_zero]

theorem diagonalPartition_norm (ξ:ℝ):‖diagonalPartition ξ‖≤2:=
  (norm_sub_le _ _).trans (by linarith[diagonalLow_norm ξ,diagonalLow_norm (2*ξ)])

theorem diagonalPartition_telescope (ξ:ℝ)(n:ℕ):
    ∑j∈Finset.range n,diagonalPartition (ξ/(2:ℝ)^j)=diagonalLow (2*ξ/(2:ℝ)^n)-diagonalLow (2*ξ):=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw[Finset.sum_range_succ,ih,diagonalPartition,pow_succ,show 2*ξ/((2:ℝ)^n*2)=ξ/(2:ℝ)^n by ring,
      show 2*(ξ/(2:ℝ)^n)=2*ξ/(2:ℝ)^n by ring]
    ring

theorem diagonalPartition_tendsto (ξ:ℝ):
    Tendsto (fun n:ℕ=>∑j∈Finset.range n,diagonalPartition (ξ/(2:ℝ)^j)) atTop (𝓝 (1-diagonalLow (2*ξ))) :=by
  simp_rw[diagonalPartition_telescope]
  have H:Tendsto (fun n:ℕ=>2*ξ/(2:ℝ)^n) atTop (𝓝 0):=by
    have H:=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num:1/2<(1:ℝ))
    simp_rw[one_div,inv_pow] at H
    simpa only[div_eq_mul_inv,mul_zero] using H.const_mul (2*ξ)
  have H':Tendsto (fun n:ℕ=>diagonalLow (2*ξ/(2:ℝ)^n)) atTop (𝓝 (diagonalLow 0)):=
    diagonalLow_smooth.continuous.continuousAt.tendsto.comp H
  rw[diagonalLow_one (by norm_num:|(0:ℝ)|≤5/4)] at H'
  exact H'.sub_const _
end
end R532
