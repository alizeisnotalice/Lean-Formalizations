module
public import R532.ActualCFJLZFirstHeavyCounts

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem BetaFrequencyTree.root_valid (T:BetaFrequencyTree):T.validNode (T.depth,0):=by
  simp [BetaFrequencyTree.validNode,BetaFrequencyTree.nodeCount]

theorem BetaFrequencyTree.root_ancestor (T:BetaFrequencyTree){I:FrequencyNode}(hI:T.validNode I):
    T.ancestor I (T.depth,0):=by
  refine ⟨hI.1,Nat.div_eq_of_lt ?_⟩
  exact hI.2

theorem firstHeavy_count_root {ι X:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)
    (e:ι→X→ℝ)(β Λ τ:ℝ)(hΛ:0<Λ)(hτ:0<τ)(he:∀i∈S,∀z,0≤e i z)(z:X)
    (r:ℕ)(hr:r≤T.depth)
    (hroot:betaTreeWeight T S leaf e β Λ T.depth 0 z≤T.H^(-τ)*Λ):
    (((firstHeavyNodes T S leaf e β Λ (T.H^(-(τ/100))) z).filter
        (fun I=>I.1=r)).card:ℝ)≤T.H^(-τ/2)*(T.scale r)^β:=by
  have hH:1≤T.H:=by rw [←T.scale_zero];exact T.scale_one_le _
  have hθ:T.H^(-(τ/100))≤1:=Real.rpow_le_one_of_one_le_of_nonpos hH (by linarith)
  have hraw:=firstHeavy_weight_count_raw T S leaf e β Λ (T.H^(-(τ/100))) hΛ.le hθ he z r
    (T.depth,0) T.root_valid hr
  have hEq:((firstHeavyNodes T S leaf e β Λ (T.H^(-(τ/100))) z).filter
        (fun I=>I.1=r∧T.ancestor I (T.depth,0)))=
      ((firstHeavyNodes T S leaf e β Λ (T.H^(-(τ/100))) z).filter (fun I=>I.1=r)):=by
    ext I
    simp only [Finset.mem_filter]
    constructor
    · exact fun h=>⟨h.1,h.2.1⟩
    · intro h
      exact ⟨h.1,h.2,T.root_ancestor ((T.nodes_mem_iff I).mp (Finset.mem_filter.mp h.1).1)⟩
  rw [hEq] at hraw
  have hp:0<T.H^(-(τ/100))*betaTreeCap T β Λ r:=mul_pos (Real.rpow_pos_of_pos T.H_pos _) (betaTreeCap_pos T β hΛ r)
  have hProd:T.H^(-τ)*Λ≤(T.H^(-τ/2)*(T.scale r)^β)*(T.H^(-(τ/100))*betaTreeCap T β Λ r):=by
    have hPow:T.H^(-τ)≤T.H^(-τ/2-(τ/100)):=Real.rpow_le_rpow_of_exponent_le hH (by linarith)
    have hh:=mul_le_mul_of_nonneg_right hPow hΛ.le
    rw [Real.rpow_sub T.H_pos] at hh
    refine hh.trans_eq ?_
    unfold betaTreeCap
    rw [Real.rpow_neg (T.scale_pos r).le,Real.rpow_neg T.H_pos.le (τ/100)]
    field_simp [(Real.rpow_pos_of_pos T.H_pos (τ/100)).ne',(Real.rpow_pos_of_pos (T.scale_pos r) β).ne']
  exact le_of_mul_le_mul_right (hraw.trans (hroot.trans hProd)) hp

/-- The selected first-heavy family, empty away from the good Borel
set, satisfies both genuine counts (2.14). -/
theorem firstHeavy_actual_counts {ι X:Type*}[MeasurableSpace X]
    (T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)(e:ι→X→ℝ)(β Λ τ:ℝ)
    (hΛ:0<Λ)(hτ:0<τ)(he:∀i∈S,∀z,0≤e i z)(hMeas:∀i∈S,Measurable (e i))
    (E:Set X)(hE:MeasurableSet E)
    (hroot:∀z ∈ E,betaTreeWeight T S leaf e β Λ T.depth 0 z≤T.H^(-τ)*Λ):
    ∃D:X→Finset FrequencyNode,
      (∀z,D z ⊆ T.nodes) ∧ (∀I,MeasurableSet {z|I∈D z}) ∧
      (∀z ∈ E,D z=firstHeavyNodes T S leaf e β Λ (T.H^(-(τ/100))) z) ∧
      (∀z ∈ E,∀r ≤ T.depth,(((D z).filter (fun I=>I.1=r)).card:ℝ)≤T.H^(-τ/2)*(T.scale r)^β) ∧
      (∀z ∈ E,∀r ≤ T.depth,∀J,T.validNode J → r ≤ J.1 → 
        (((D z).filter (fun I=>I.1=r∧T.ancestor I J)).card:ℝ)≤T.H^(τ/100)*(T.scale r/T.scale J.1)^β):=by
  classical
  let D:=fun z=>if z∈E then firstHeavyNodes T S leaf e β Λ (T.H^(-(τ/100))) z else ∅
  refine ⟨D,?_,?_,?_,?_,?_⟩
  · intro z
    by_cases hz:z∈E
    · simpa [D,hz,firstHeavyNodes] using Finset.filter_subset (fun I=>T.H^(-(τ/100))*betaTreeCap T β Λ I.1<betaTreeMass T S leaf e β Λ I.1 I.2 z ∧
        ∀J∈T.nodes,I≠J→T.ancestor I J→betaTreeMass T S leaf e β Λ J.1 J.2 z<betaTreeCap T β Λ J.1) T.nodes
    · simp [D,hz]
  · intro I
    have H:{z|I∈D z}=E∩{z|I∈firstHeavyNodes T S leaf e β Λ (T.H^(-(τ/100))) z}:=by
      ext z
      by_cases hz:z∈E <;> simp [D,hz]
    rw [H]
    exact hE.inter (firstHeavyNodes_mem_measurable T S leaf e β Λ _ hMeas I)
  · intro z hz; simp [D,hz]
  · intro z hz r hr
    simp only [D,if_pos hz]
    exact firstHeavy_count_root T S leaf e β Λ τ hΛ hτ he z r hr (hroot z hz)
  · intro z hz r hr J hJ hrJ
    simp only [D,if_pos hz]
    exact firstHeavy_count_relative T S leaf e β Λ (τ/100) hΛ (by positivity) he z r J hJ hrJ

end R532.CFJLZSelection
