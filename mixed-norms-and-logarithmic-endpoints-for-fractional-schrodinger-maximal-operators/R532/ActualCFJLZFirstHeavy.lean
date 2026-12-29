module
public import R532.ActualCFJLZUncappedPath

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

/-- Exactly the first-heavy family after upward capping in the proof of
Proposition 2.2. theta is H^(-kappa), not a new selection parameter. -/
def firstHeavyNodes {ι X:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)
    (e:ι→X→ℝ)(β Λ θ:ℝ)(z:X):Finset FrequencyNode:=
  T.nodes.filter (fun I=>θ*betaTreeCap T β Λ I.1<betaTreeMass T S leaf e β Λ I.1 I.2 z ∧
    ∀J∈T.nodes,I≠J→T.ancestor I J→betaTreeMass T S leaf e β Λ J.1 J.2 z<betaTreeCap T β Λ J.1)

theorem firstHeavyNodes_mem_measurable {ι X:Type*}[MeasurableSpace X]
    (T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)(e:ι→X→ℝ)(β Λ θ:ℝ)
    (he:∀i∈S,Measurable (e i))(I:FrequencyNode):
    MeasurableSet {z|I∈firstHeavyNodes T S leaf e β Λ θ z}:=by
  classical
  by_cases hI:I∈T.nodes
  · let F:=T.nodes.filter (fun J=>I≠J∧T.ancestor I J)
    have H:{z|I∈firstHeavyNodes T S leaf e β Λ θ z}=
        {z|θ*betaTreeCap T β Λ I.1<betaTreeMass T S leaf e β Λ I.1 I.2 z}∩
          ⋂J∈F,{z|betaTreeMass T S leaf e β Λ J.1 J.2 z<betaTreeCap T β Λ J.1}:=by
      ext z
      simp only [firstHeavyNodes,Finset.mem_filter,hI,true_and,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,F]
      aesop
    rw [H]
    exact (measurableSet_lt measurable_const (betaTreeMassWeight_measurable T S leaf e β Λ he _ _).1).inter
      (MeasurableSet.biInter (F.countable_toSet) (fun J _=>measurableSet_lt (betaTreeMassWeight_measurable T S leaf e β Λ he _ _).1 measurable_const))
  · have H:{z|I∈firstHeavyNodes T S leaf e β Λ θ z}=∅:=by ext z;simp [firstHeavyNodes,hI]
    simpa [H]

theorem firstHeavy_weight_lower {ι X:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)
    (e:ι→X→ℝ)(β Λ θ:ℝ)(hΛ:0≤Λ)(hθ:θ≤1)(z:X){I:FrequencyNode}
    (hI:I∈firstHeavyNodes T S leaf e β Λ θ z):
    θ*betaTreeCap T β Λ I.1≤betaTreeWeight T S leaf e β Λ I.1 I.2 z:=by
  rw [betaTreeWeight_min]
  exact le_min (Finset.mem_filter.mp hI).2.1.le
    (by have H:0≤betaTreeCap T β Λ I.1:=mul_nonneg hΛ (Real.rpow_nonneg (T.scale_pos _).le _)
        simpa using mul_le_mul_of_nonneg_right hθ H)

theorem firstHeavy_path_eq {ι X:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)
    (e:ι→X→ℝ)(β Λ θ:ℝ)(hΛ:0≤Λ)(he:∀i∈S,∀z,0≤e i z)(z:X)
    {I:FrequencyNode}(hI:I∈firstHeavyNodes T S leaf e β Λ θ z)
    (i:ι)(hi:i∈treeDesc T S leaf I.1 I.2){q:ℕ}(hq:I.1≤q)(hq':q≤T.depth):
    betaPathMass T S leaf e β Λ q i z=betaPathMass T S leaf e β Λ I.1 i z:=by
  apply betaPathMass_uncapped_range T S leaf e β Λ hΛ he i (Finset.mem_filter.mp hi).1 z hq
  intro s hs hs'
  let J:FrequencyNode:=(s,leaf i/T.branching^s)
  have ha:T.ancestor I J:=T.leaf_ancestor _ _ (Finset.mem_filter.mp hi).2 hs.le
  have hJ:T.validNode J:=T.ancestor_valid ((T.nodes_mem_iff I).mp (Finset.mem_filter.mp hI).1) (hs'.trans hq') ha
  have hn:I≠J:=fun H=>by have:=congrArg Prod.fst H;dsimp [J] at this;omega
  exact ((Finset.mem_filter.mp hI).2.2 J ((T.nodes_mem_iff J).mpr hJ) hn ha).le

theorem firstHeavy_weight_count_raw {ι X:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)
    (e:ι→X→ℝ)(β Λ θ:ℝ)(hΛ:0≤Λ)(hθ:θ≤1)(he:∀i∈S,∀z,0≤e i z)(z:X)
    (r:ℕ)(J:FrequencyNode)(hJ:T.validNode J)(hr:r≤J.1):
    (((firstHeavyNodes T S leaf e β Λ θ z).filter (fun I=>I.1=r∧T.ancestor I J)).card:ℝ)*
        (θ*betaTreeCap T β Λ r)≤betaTreeWeight T S leaf e β Λ J.1 J.2 z:=by
  let F:Finset FrequencyNode:=(firstHeavyNodes T S leaf e β Λ θ z).filter (fun I=>I.1=r∧T.ancestor I J)
  let D:=fun I:FrequencyNode=>treeDesc T S leaf I.1 I.2
  have hDis:(↑F:Set FrequencyNode).PairwiseDisjoint D:=by
    intro I hI Q hQ hne
    apply Finset.disjoint_left.mpr
    intro i hi hq
    have hI':I.1=r:=(Finset.mem_filter.mp hI).2.1
    have hQ':Q.1=r:=(Finset.mem_filter.mp hQ).2.1
    have h1:=T.block_quotient _ _ (leaf i) (Finset.mem_filter.mp hi).2
    have h2:=T.block_quotient _ _ (leaf i) (Finset.mem_filter.mp hq).2
    rw [hI'] at h1
    rw [hQ'] at h2
    exact hne (Prod.ext (hI'.trans hQ'.symm) (h1.symm.trans h2))
  have hsub:F.biUnion D⊆treeDesc T S leaf J.1 J.2:=by
    intro i hi
    obtain ⟨I,hI,hm⟩:=Finset.mem_biUnion.mp hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1,T.ancestor_block
      (Finset.mem_filter.mp hI).2.2 (Finset.mem_filter.mp hm).2⟩
  calc
    _=∑I∈F,θ*betaTreeCap T β Λ r:=by simp [F]
    _≤∑I∈F,betaTreeWeight T S leaf e β Λ I.1 I.2 z:=by
      apply Finset.sum_le_sum
      intro I hI
      rw [←(Finset.mem_filter.mp hI).2.1]
      exact firstHeavy_weight_lower T S leaf e β Λ θ hΛ hθ z (Finset.mem_filter.mp hI).1
    _=∑I∈F,∑i∈D I,betaPathMass T S leaf e β Λ J.1 i z:=by
      apply Finset.sum_congr rfl
      intro I hI
      rw [←betaPathMass_sum T S leaf e β Λ hΛ he I.1 I.2 z]
      exact Finset.sum_congr rfl (fun i hi=>(firstHeavy_path_eq T S leaf e β Λ θ hΛ he z
        (Finset.mem_filter.mp hI).1 i hi (Finset.mem_filter.mp hI).2.2.1 hJ.1).symm)
    _=∑i∈F.biUnion D,betaPathMass T S leaf e β Λ J.1 i z:=by rw [Finset.sum_biUnion hDis]
    _≤∑i∈treeDesc T S leaf J.1 J.2,betaPathMass T S leaf e β Λ J.1 i z:=by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _=>
        (betaPathMass_nonneg_le T S leaf e β Λ hΛ he i (Finset.mem_filter.mp hi).1 z _).1)
    _=_:=betaPathMass_sum T S leaf e β Λ hΛ he _ _ _

end R532.CFJLZSelection
