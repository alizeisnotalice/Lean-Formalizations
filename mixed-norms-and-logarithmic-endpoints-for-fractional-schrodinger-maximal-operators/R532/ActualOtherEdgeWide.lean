module
public import R532.ActualOtherEdgeKernelEnvelope
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 2000000

def otherEdgeOuterBump:ContDiffBump (0:ℝ):=⟨3,7/2,by norm_num,by norm_num⟩
def otherEdgeInnerBump:ContDiffBump (0:ℝ):=⟨1/4,1/2,by norm_num,by norm_num⟩

def otherEdgeWideRoot (ξ:ℝ):ℂ:=(otherEdgeOuterBump ξ:ℂ)*(1-(otherEdgeInnerBump ξ:ℂ))
def otherEdgeWide (ξ:ℝ):ℂ:=actualCutoffSquare otherEdgeWideRoot ξ

theorem otherEdgeWideRoot_smooth:ContDiff ℝ ∞ otherEdgeWideRoot:=
  (Complex.ofRealCLM.contDiff.comp otherEdgeOuterBump.contDiff).mul
    (contDiff_const.sub (Complex.ofRealCLM.contDiff.comp otherEdgeInnerBump.contDiff))
theorem otherEdgeWide_smooth:ContDiff ℝ ∞ otherEdgeWide:=actualCutoffSquare_smooth _ otherEdgeWideRoot_smooth

theorem otherEdgeWideRoot_zero {ξ:ℝ}(h:|ξ|≤1/4∨7/2≤|ξ|):otherEdgeWideRoot ξ=0:=by
  unfold otherEdgeWideRoot
  rcases h with h|h
  · rw[otherEdgeInnerBump.one_of_mem_closedBall (by simpa[Real.dist_eq,otherEdgeInnerBump] using h)]
    simp
  · rw[otherEdgeOuterBump.zero_of_le_dist (by simpa[Real.dist_eq,otherEdgeOuterBump] using h)]
    simp

theorem otherEdgeWideRoot_support:tsupport otherEdgeWideRoot⊆{ξ:ℝ|1/4≤|ξ|∧|ξ|≤4}:=by
  have H:IsClosed {ξ:ℝ|1/4≤|ξ|∧|ξ|≤4}:=(isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs continuous_const)
  apply H.closure_subset_iff.mpr
  intro x hx
  by_contra hn
  apply hx
  by_cases h:|x|≤1/4
  · exact otherEdgeWideRoot_zero (Or.inl h)
  · have h':4 < |x|:=by by_contra H;exact hn ⟨(lt_of_not_ge h).le,le_of_not_gt H⟩
    exact otherEdgeWideRoot_zero (Or.inr (by linarith))

theorem otherEdgeWide_support:tsupport otherEdgeWide⊆{ξ:ℝ|1/4≤|ξ|∧|ξ|≤4}:=by
  intro x hx
  by_contra hn
  exact actualCutoffSquare_notMem (fun h=>hn (otherEdgeWideRoot_support h)) hx

theorem otherEdgeWide_one {ξ:ℝ}(h₁:1/2≤|ξ|)(h₂:|ξ|≤3):otherEdgeWide ξ=1:=by
  have H:otherEdgeWideRoot ξ=1:=by
    unfold otherEdgeWideRoot
    rw[otherEdgeOuterBump.one_of_mem_closedBall (by simpa[Real.dist_eq,otherEdgeOuterBump] using h₂),
      otherEdgeInnerBump.zero_of_le_dist (by simpa[Real.dist_eq,otherEdgeInnerBump] using h₁)]
    simp
  simp[otherEdgeWide,actualCutoffSquare,H]

theorem otherEdgeWide_norm (ξ:ℝ):‖otherEdgeWide ξ‖≤1:=by
  unfold otherEdgeWide
  rw[actualCutoffSquare_eq,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_one₀ (norm_nonneg _)
  unfold otherEdgeWideRoot
  rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg otherEdgeOuterBump.nonneg,
    ←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr otherEdgeInnerBump.le_one)]
  exact (mul_le_of_le_one_right otherEdgeOuterBump.nonneg (by linarith[otherEdgeInnerBump.nonneg (x:=ξ)])).trans otherEdgeOuterBump.le_one

theorem otherEdgeWide_real (ξ:ℝ):starRingEnd ℂ (otherEdgeWide ξ)=otherEdgeWide ξ:=by
  rw[otherEdgeWide,actualCutoffSquare_eq];simp
end
end R532
