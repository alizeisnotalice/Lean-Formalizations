module
public import R532.ActualCFJLZAncestorWindows
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

/-- Actual nonnegative, smooth frequency partition, with the translates
telescoping exactly. -/
def cfjlzPartition (x:ℝ):ℝ:=Real.smoothTransition (x+1)-Real.smoothTransition x

theorem cfjlzPartition_nonneg (x:ℝ):0 ≤ cfjlzPartition x:=
  sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))

theorem cfjlzPartition_le_one (x:ℝ):cfjlzPartition x ≤ 1:=by
  unfold cfjlzPartition
  linarith only [Real.smoothTransition.nonneg x,Real.smoothTransition.le_one (x+1)]

theorem cfjlzPartition_support : Function.support cfjlzPartition⊆Icc (-1) 1:=by
  intro x hx
  by_contra! h
  have H:x< -1∨1<x:=by simpa only [Set.mem_Icc,not_and_or,not_le] using h
  apply hx
  rcases H with h|h
  · unfold cfjlzPartition
    rw [Real.smoothTransition.zero_of_nonpos (by linarith),Real.smoothTransition.zero_of_nonpos (by linarith),sub_self]
  · unfold cfjlzPartition
    rw [Real.smoothTransition.one_of_one_le (by linarith),Real.smoothTransition.one_of_one_le h.le,sub_self]

theorem cfjlzPartition_smooth : ContDiff ℝ (↑(⊤:ℕ∞)) cfjlzPartition:=by
  unfold cfjlzPartition
  have h:ContDiff ℝ (↑(⊤:ℕ∞)) (fun x:ℝ=>x+1):=contDiff_id.add contDiff_const
  exact (Real.smoothTransition.contDiff.comp h).sub Real.smoothTransition.contDiff

theorem cfjlzPartition_telescopes (t:ℝ)(m n:ℕ):
    ∑j ∈ Finset.range n,cfjlzPartition (t-(m+j:ℕ)) =
      Real.smoothTransition (t-m+1)-Real.smoothTransition (t-m-n+1) :=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Finset.sum_range_succ,ih,cfjlzPartition]
    push_cast
    rw [show t-(m:ℝ)-((n:ℝ)+1)+1=t-m-n by ring,
      show t-((m:ℝ)+n)+1=t-m-n+1 by ring,
      show t-((m:ℝ)+n)=t-m-n by ring]
    ring

def treePartitionMultiplier (T:BetaFrequencyTree)(I:FrequencyNode)(ξ:ℝ):ℝ:=
  ∑i ∈ T.freqKeys.filter (fun i=>T.freq i ∈ T.nodeInterval I),
    cfjlzPartition (T.H*(ξ-T.freq i))

theorem treePartitionMultiplier_interval (T:BetaFrequencyTree)(I:FrequencyNode)
    (hI:T.validNode I):
    treePartitionMultiplier T I =
      fun ξ=>Real.smoothTransition (T.H*(ξ-T.left I.1 I.2)+1)-
        Real.smoothTransition (T.H*(ξ-T.right I.1 I.2)+1):=by
  let N:=4*T.branching^I.1
  let m:=N*I.2
  have hH:=T.H_pos
  have hN:0<N:=by unfold N;exact Nat.mul_pos (by decide) (pow_pos (by have:=T.branching_ge;omega) _)
  have hbound:m+N ≤ 4*T.Hnat:=by
    have h: I.2+1 ≤ T.nodeCount I.1:=Nat.succ_le_of_lt hI.2
    have hh:=Nat.mul_le_mul_left N h
    have hMul:N*T.nodeCount I.1=4*T.Hnat:=by
      unfold N BetaFrequencyTree.nodeCount BetaFrequencyTree.Hnat
      rw [mul_assoc,←pow_add,show I.1+(T.depth-I.1)=T.depth by have:=hI.1;omega]
    rw [Nat.mul_add,Nat.mul_one,hMul] at hh
    exact hh
  have hkey:T.freqKeys.filter (fun i=>T.freq i ∈ T.nodeInterval I)=
      (Finset.range N).image (fun j=>m+j):=by
    ext i
    rw [Finset.mem_filter,Finset.mem_image]
    have hIff:=T.freq_mem_interval_iff hI.1 I.2 i
    change _∧T.freq i ∈ T.interval I.1 I.2 ↔ _
    rw [hIff]
    change (i ∈ Finset.range (4*T.Hnat) ∧ I.2*T.branching^I.1 ≤ i/4 ∧ i/4<(I.2+1)*T.branching^I.1)↔_
    rw [Finset.mem_range]
    have he₁:I.2*T.branching^I.1*4=m:=by unfold m N;ring
    have he₂:(I.2+1)*T.branching^I.1*4=m+N:=by unfold m N;ring
    rw [Nat.le_div_iff_mul_le (by norm_num:0<4),
      Nat.div_lt_iff_lt_mul (by norm_num:0<4),he₁,he₂]
    constructor
    · rintro ⟨_,hlo,hhi⟩
      exact ⟨i-m,Finset.mem_range.mpr (by omega),by omega⟩
    · rintro ⟨j,hj,rfl⟩
      have h:=Finset.mem_range.mp hj
      omega
  funext ξ
  unfold treePartitionMultiplier
  rw [hkey,Finset.sum_image (fun i _ j _ h=>by omega)]
  have he:∀j:ℕ,T.H*(ξ-T.freq (m+j))=T.H*(ξ+2)-(m+j:ℕ):=by
    intro j
    unfold BetaFrequencyTree.freq
    field_simp [hH.ne'];ring
  simp_rw [he,cfjlzPartition_telescopes]
  have hScale:=T.scale_mul hI.1
  have hLeft:T.H*(ξ-T.left I.1 I.2)=T.H*(ξ+2)-m:=by
    unfold BetaFrequencyTree.left m N
    push_cast
    rw [←hScale]
    field_simp [(T.scale_pos I.1).ne'];ring
  have hRight:T.H*(ξ-T.right I.1 I.2)=T.H*(ξ+2)-m-N:=by
    unfold BetaFrequencyTree.right m N
    push_cast
    rw [←hScale]
    field_simp [(T.scale_pos I.1).ne'];ring
  rw [hLeft,hRight]

theorem treePartitionMultiplier_smooth (T:BetaFrequencyTree)(I:FrequencyNode)(hI:T.validNode I):
    ContDiff ℝ (↑(⊤:ℕ∞)) (treePartitionMultiplier T I):=by
  rw [treePartitionMultiplier_interval T I hI]
  have h (a:ℝ):ContDiff ℝ (↑(⊤:ℕ∞)) (fun x:ℝ=>T.H*(x-a)+1):=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const
  exact (Real.smoothTransition.contDiff.comp (h (T.left I.1 I.2))).sub
    (Real.smoothTransition.contDiff.comp (h (T.right I.1 I.2)))

theorem treePartitionMultiplier_range (T:BetaFrequencyTree)(I:FrequencyNode)(hI:T.validNode I)(ξ:ℝ):
    0 ≤ treePartitionMultiplier T I ξ ∧ treePartitionMultiplier T I ξ ≤ 1:=by
  rw [treePartitionMultiplier_interval T I hI]
  have H:T.left I.1 I.2 ≤ T.right I.1 I.2:=le_of_lt ((T.center_mem I.1 I.2).1.trans_lt (T.center_mem I.1 I.2).2)
  refine ⟨sub_nonneg.mpr (Real.smoothTransition.monotone (by nlinarith only [mul_le_mul_of_nonneg_left H T.H_pos.le])),?_⟩
  linarith only [Real.smoothTransition.le_one (T.H*(ξ-T.left I.1 I.2)+1),
    Real.smoothTransition.nonneg (T.H*(ξ-T.right I.1 I.2)+1)]

theorem treePartitionMultiplier_zero (T:BetaFrequencyTree)(I:FrequencyNode)(hI:T.validNode I){ξ:ℝ}
    (h:ξ ≤ T.left I.1 I.2-1/T.H∨T.right I.1 I.2 ≤ ξ):
    treePartitionMultiplier T I ξ=0:=by
  rw [treePartitionMultiplier_interval T I hI]
  dsimp only
  have hLR:T.left I.1 I.2 ≤ T.right I.1 I.2:=le_of_lt ((T.center_mem I.1 I.2).1.trans_lt (T.center_mem I.1 I.2).2)
  have hH:=T.H_pos
  rcases h with h|h
  · have H:T.H*(ξ-T.left I.1 I.2)+1 ≤ 0:=by
      have hh:=mul_le_mul_of_nonneg_left h hH.le
      rw [mul_sub,mul_one_div,div_self hH.ne'] at hh
      linarith
    have H':T.H*(ξ-T.right I.1 I.2)+1 ≤ 0:=by nlinarith only [H,mul_le_mul_of_nonneg_left hLR hH.le]
    rw [Real.smoothTransition.zero_of_nonpos H,Real.smoothTransition.zero_of_nonpos H',sub_self]
  · have H:1 ≤ T.H*(ξ-T.right I.1 I.2)+1:=by linarith only [mul_nonneg hH.le (sub_nonneg.mpr h)]
    have H':1 ≤ T.H*(ξ-T.left I.1 I.2)+1:=by nlinarith only [H,mul_le_mul_of_nonneg_left hLR hH.le]
    rw [Real.smoothTransition.one_of_one_le H,Real.smoothTransition.one_of_one_le H',sub_self]

end R532.CFJLZSelection
