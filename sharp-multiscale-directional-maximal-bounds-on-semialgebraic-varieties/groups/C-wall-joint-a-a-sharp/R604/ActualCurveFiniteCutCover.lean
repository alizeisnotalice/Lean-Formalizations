module
public import R604.ActualUnivariateComponents
public import R604.ActualSamplingDescent

@[expose] public section
namespace R604
open Set Metric
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

/-- A compact interval inside an open real set admits a bounded open
interval enlargement still inside that set. The real extremes are
retained; no original label is discarded. -/
theorem actual_open_interval_enlargement {S:Set ℝ}(hS:IsOpen S){l r:ℝ}(hlr:l≤r)
    (hI:Icc l r⊆S):∃a c:ℝ,a<l∧r<c∧Ioo a c⊆S:=by
  have hl:l∈S:=hI ⟨le_rfl,hlr⟩
  have hr:r∈S:=hI ⟨hlr,le_rfl⟩
  obtain ⟨ε,hε,hB⟩:=Metric.isOpen_iff.mp hS l hl
  obtain ⟨δ,hδ,hC⟩:=Metric.isOpen_iff.mp hS r hr
  refine ⟨l-ε/2,r+δ/2,by linarith,by linarith,?_⟩
  intro t ht
  by_cases hL:t<l
  · apply hB
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hL)]
    linarith [ht.1]
  · by_cases hR:r<t
    · apply hC
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hR)]
      linarith [ht.2]
    · exact hI ⟨le_of_not_gt hL,le_of_not_gt hR⟩

/-- Partition finite observed labels by a real cut roster. Every group
is either coincident at one physical parameter or contained in a
bounded open cut-free interval. Number of groups is independent of
the original number of labels. -/
theorem actual_curve_finite_cut_cover {α:Type*}(E:Finset α)(t:α→ℝ)
    (T:Finset ℝ)(S:Set ℝ)(hS:IsOpen S)(hT:∀z∈E,t z∈S)
    (hConnected:∀u v:ℝ,u∈S→v∈S→u≤v→(∀w∈Icc u v,w∉T)→Icc u v⊆S):
    let g:=fun z=>cutLabel T (t z)
    (E.image g).card≤2*(T.card+1)∧
      ∀B∈E.image g,(∃u:ℝ,∀z∈comparisonGroup g E B,t z=u)∨
        ∃a c:ℝ,a<c∧Ioo a c⊆S∧(∀u∈Ioo a c,u∉T)∧
          ∀z∈comparisonGroup g E B,t z∈Ioo a c:=by
  dsimp only
  let g:=fun z=>cutLabel T (t z)
  refine ⟨?_,?_⟩
  · have H:=Finset.card_le_univ (E.image g)
    simpa [Fintype.card_prod,mul_comm] using H
  · intro B hB
    let J:=comparisonGroup g E B
    have hJ:J.Nonempty:=by
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hB
      exact ⟨z,Finset.mem_filter.mpr ⟨hz,rfl⟩⟩
    obtain ⟨z₀,hz₀,hMin⟩:=Finset.exists_min_image J t hJ
    obtain ⟨z₁,hz₁,hMax⟩:=Finset.exists_max_image J t hJ
    have hLo:t z₀≤t z₁:=hMin z₁ hz₁
    have hLab:g z₀=g z₁:=(Finset.mem_filter.mp hz₀).2.trans (Finset.mem_filter.mp hz₁).2.symm
    by_cases hEq:t z₀=t z₁
    · left
      exact ⟨t z₀,fun z hz=>le_antisymm ((hMax z hz).trans_eq hEq.symm) (hMin z hz)⟩
    · right
      have hLt:t z₀<t z₁:=lt_of_le_of_ne hLo hEq
      have hNo:∀w∈Icc (t z₀) (t z₁),w∉T:=cutLabel_equal_no_root hLt hLab
      have hIS:Icc (t z₀) (t z₁)⊆S:=hConnected _ _
        (hT _ (Finset.mem_filter.mp hz₀).1) (hT _ (Finset.mem_filter.mp hz₁).1) hLo hNo
      have hOpen:IsOpen (S \ (T:Set ℝ)):=hS.sdiff T.finite_toSet.isClosed
      have hCov:Icc (t z₀) (t z₁)⊆S \ (T:Set ℝ):=fun w hw=>⟨hIS hw,hNo w hw⟩
      obtain ⟨a,c,ha,hc,hAC⟩:=actual_open_interval_enlargement hOpen hLo hCov
      refine ⟨a,c,ha.trans (hLo.trans_lt hc),fun w hw=>(hAC hw).1,fun w hw=>(hAC hw).2,?_⟩
      intro z hz
      exact ⟨ha.trans_le (hMin z hz),(hMax z hz).trans_lt hc⟩

end
end R604
