module
public import R545.ActualWeightedANC
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000

def evenLattice:Set ℝ:=range (fun k:ℤ=>2*(k:ℝ))
def foldLine (x:ℝ):ℝ:=infDist x evenLattice

theorem foldLine_lipschitz:LipschitzWith 1 foldLine:=lipschitz_infDist_pt _

theorem foldLine_left (k:ℤ){x:ℝ}(h:2*(k:ℝ) ≤ x∧x ≤ 2*(k:ℝ)+1):
    foldLine x=x-2*(k:ℝ):=by
  unfold foldLine
  apply le_antisymm
  · refine (infDist_le_dist_of_mem (show (2*(k:ℝ))∈evenLattice from ⟨k,rfl⟩)).trans_eq ?_
    rw[Real.dist_eq,abs_of_nonneg (by linarith)]
  · apply (le_infDist (show evenLattice.Nonempty from ⟨0,⟨0,by norm_num⟩⟩)).mpr
    rintro y ⟨l,rfl⟩
    rw[Real.dist_eq]
    by_cases hl:l ≤ k
    · have hh:(l:ℝ) ≤ k:=by exact_mod_cast hl
      exact (show x-2*(k:ℝ) ≤ x-2*(l:ℝ) by linarith).trans (le_abs_self _)
    · have hh:(k:ℝ)+1 ≤ l:=by exact_mod_cast (show k+1 ≤ l by omega)
      exact (show x-2*(k:ℝ) ≤ -(x-2*(l:ℝ)) by linarith[h.2]).trans (neg_le_abs _)

theorem foldLine_right (k:ℤ){x:ℝ}(h:2*(k:ℝ)+1 ≤ x∧x ≤ 2*(k:ℝ)+2):
    foldLine x=2*(k:ℝ)+2-x:=by
  unfold foldLine
  apply le_antisymm
  · refine (infDist_le_dist_of_mem (show (2*((k+1:ℤ):ℝ))∈evenLattice from ⟨k+1,rfl⟩)).trans_eq ?_
    rw[Real.dist_eq,Int.cast_add,Int.cast_one,abs_of_nonpos (by linarith)]
    ring
  · apply (le_infDist (show evenLattice.Nonempty from ⟨0,⟨0,by norm_num⟩⟩)).mpr
    rintro y ⟨l,rfl⟩
    rw[Real.dist_eq]
    by_cases hl:l ≤ k
    · have hh:(l:ℝ) ≤ k:=by exact_mod_cast hl
      exact (show 2*(k:ℝ)+2-x ≤ x-2*(l:ℝ) by linarith[h.1]).trans (le_abs_self _)
    · have hh:(k:ℝ)+1 ≤ l:=by exact_mod_cast (show k+1 ≤ l by omega)
      exact (show 2*(k:ℝ)+2-x ≤ -(x-2*(l:ℝ)) by linarith).trans (neg_le_abs _)

def foldHalfCell (k:ℤ) (a:Bool):Set ℝ:=
  if a then Ico (2*(k:ℝ)+1) (2*(k:ℝ)+2) else Ico (2*(k:ℝ)) (2*(k:ℝ)+1)

def foldBranch (k:ℤ) (a:Bool) (x:ℝ):ℝ:=if a then 2*(k:ℝ)+2-x else x-2*(k:ℝ)

theorem foldHalfCell_measurable (k:ℤ) (a:Bool):MeasurableSet (foldHalfCell k a):=by
  cases a <;> simp[foldHalfCell,measurableSet_Ico]

theorem foldBranch_eq (k:ℤ) (a:Bool){x:ℝ}(hx:x∈foldHalfCell k a):
    foldLine x=foldBranch k a x:=by
  cases a
  · simp only[foldHalfCell,Bool.false_eq_true,if_false,mem_Ico] at hx
    simpa[foldBranch] using foldLine_left k ⟨hx.1,hx.2.le⟩
  · simp only[foldHalfCell,if_true,mem_Ico] at hx
    simpa[foldBranch] using foldLine_right k ⟨hx.1,hx.2.le⟩

theorem foldHalfCell_cover (x:ℝ):∃k:ℤ,∃a:Bool,x∈foldHalfCell k a:=by
  let k:ℤ:=⌊x/2⌋
  have h1:2*(k:ℝ) ≤ x:=by dsimp[k];linarith[Int.floor_le (x/2)]
  have h2:x < 2*(k:ℝ)+2:=by dsimp[k];linarith[Int.lt_floor_add_one (x/2)]
  by_cases hx:x < 2*(k:ℝ)+1
  · exact ⟨k,false,by simp[foldHalfCell,h1,hx]⟩
  · exact ⟨k,true,by simp[foldHalfCell,le_of_not_gt hx,h2]⟩

theorem foldLine_range (x:ℝ):foldLine x∈Icc (0:ℝ) 1:=by
  obtain ⟨k,a,hx⟩:=foldHalfCell_cover x
  rw[foldBranch_eq k a hx]
  cases a <;> simp[foldHalfCell,foldBranch,mem_Ico] at hx ⊢ <;> constructor <;> linarith

theorem foldLine_identity {x:ℝ}(hx:x∈Icc (0:ℝ) 1):foldLine x=x:=by
  simpa using foldLine_left 0 (by simpa using hx)

end
end R545.Actual
