module
public import R532.ActualCFJLZFreePieces

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def recordAncestorChildren (T:BetaFrequencyTree)(R:Finset FrequencyNode):Finset FrequencyNode:=
  ((R.product (Finset.Icc 1 T.depth)).product (Finset.range T.branching)).image
    (fun p=> (p.1.2-1,T.child (p.1.1.2/T.branching^(p.1.2-p.1.1.1)) p.2))

theorem freeFrequencyPieces_count (T:BetaFrequencyTree)(R:Finset FrequencyNode)
    (hR:∀J∈R,T.validNode J):
    (freeFrequencyPieces T R).card≤1+T.branching*T.depth*R.card:=by
  have hsub:freeFrequencyPieces T R⊆insert (T.depth,0) (recordAncestorChildren T R):=by
    intro P hP
    by_cases hroot:P=(T.depth,0)
    · simp [hroot]
    · apply Finset.mem_insert_of_mem
      have hvalid:=freeFrequencyPieces_valid T R hP
      have hlt:P.1<T.depth:=by
        by_contra! HH
        have he:P.1=T.depth:=le_antisymm hvalid.1 HH
        have hk:=hvalid.2
        rw [he] at hk
        simp [BetaFrequencyTree.nodeCount] at hk
        exact hroot (Prod.ext he (by omega))
      let Q:FrequencyNode:=(P.1+1,P.2/T.branching)
      have hA:T.ancestor P Q:=by simp [BetaFrequencyTree.ancestor,Q]
      have hv:T.validNode Q:=T.ancestor_valid hvalid (by dsimp [Q];omega) hA
      have hne:P≠Q:=fun he=>by have:=congrArg Prod.fst he;dsimp [Q] at this;omega
      have hn:Q∉freeFrequencyNodes T R:=fun hh=>(Finset.mem_filter.mp hP).2 ⟨Q,hh,hne,hA⟩
      have hEx:∃J∈R,¬Disjoint (T.nodeInterval Q) (T.nodeInterval J):=by
        by_contra! hAll
        exact hn (Finset.mem_filter.mpr ⟨(T.nodes_mem_iff Q).mpr hv,hAll⟩)
      obtain ⟨J,hJ,hnd⟩:=hEx
      have hJQ:T.ancestor J Q:=by
        rcases T.node_laminar hv.1 (hR J hJ).1 with H|H|H
        · have H':=T.ancestor_trans hA H
          have hDis:=freeFrequencyPieces_disjoint_record T R hP hJ
          have hx:=T.center_mem P.1 P.2
          exact (Set.disjoint_left.mp hDis hx (T.ancestor_interval H' (hR J hJ).1 hx)).elim
        · exact H
        · exact (hnd H).elim
      let j:=P.2%T.branching
      have hj:j<T.branching:=Nat.mod_lt _ (by have:=T.branching_ge;omega)
      have hq:Q.1∈Finset.Icc 1 T.depth:=Finset.mem_Icc.mpr ⟨by dsimp [Q];omega,hv.1⟩
      apply Finset.mem_image.mpr
      refine ⟨((J,Q.1),j),Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hJ,hq⟩,Finset.mem_range.mpr hj⟩,?_⟩
      change (Q.1-1,T.child (J.2/T.branching^(Q.1-J.1)) j)=P
      rw [hJQ.2]
      apply Prod.ext
      · simp [Q]
      · simp [Q,BetaFrequencyTree.child,j,Nat.div_add_mod]
  calc
    _≤(insert (T.depth,0) (recordAncestorChildren T R)).card:=Finset.card_le_card hsub
    _≤(recordAncestorChildren T R).card+1:=Finset.card_insert_le _ _
    _≤R.card*T.depth*T.branching+1:=by
      apply Nat.add_le_add_right
      unfold recordAncestorChildren
      refine Finset.card_image_le.trans ?_
      simp
    _=_:=by ring

theorem freeFrequencyPieces_intersection_counted (T:BetaFrequencyTree)(R D:Finset FrequencyNode)
    (hR:∀J∈R,T.validNode J)(P:FrequencyNode)(hP:P∈freeFrequencyPieces T R)
    (I:FrequencyNode)(hI:I∈D)(hMeet:(T.nodeInterval I∩T.nodeInterval P).Nonempty):
    I∈D.filter (fun I=>∀J∈R,¬T.ancestor I J):=by
  refine Finset.mem_filter.mpr ⟨hI,?_⟩
  intro J hJ hA
  obtain ⟨x,hx⟩:=hMeet
  have hDepth: J.1≤T.depth:=(hR J hJ).1
  exact Set.disjoint_left.mp (freeFrequencyPieces_disjoint_record T R hP hJ) hx.2
    (T.ancestor_interval hA hDepth hx.1)

end R532.CFJLZSelection
