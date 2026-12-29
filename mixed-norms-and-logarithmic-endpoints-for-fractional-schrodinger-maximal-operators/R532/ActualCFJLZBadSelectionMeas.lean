module
public import R532.ActualCFJLZBadSelectionData

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem actualGroupRecords_mem_measurable (T:BetaFrequencyTree){K θ η:ℝ}(hK:0<K)(J:ℕ)
    (D:Plane→Finset FrequencyNode)(hD:∀z,D z⊆T.nodes)(hDM:∀I∈T.nodes,MeasurableSet {z|I∈D z})
    (A:FrequencyNode→Plane→ℝ)(hAM:∀I,Measurable (A I))(q:ℝ)(I:FrequencyNode):
    MeasurableSet {z|I∈actualGroupRecords T (θ:=θ) (η:=η) hK J (D z) (fun I=>A I z) q}:=by
  by_cases hI:T.validNode I
  · have hEq:{z|I∈actualGroupRecords T (θ:=θ) (η:=η) hK J (D z) (fun I=>A I z) q}=
      ⋃g∈T.groupRoster J,{z|T.nodeEncode I∈(T.deleteGroup (θ:=θ) (η:=η) hK (actualFrequencyGroup (D z) (fun I=>A I z) q g)).1}:=by
      ext z
      simp only [Set.mem_iUnion,Set.mem_ofPred_eq,actualGroupRecords,Finset.mem_biUnion]
      constructor
      · rintro ⟨g,hg,hg'⟩
        obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hg'
        have hj':j=T.nodeEncode I:=T.nodeDecode_injective (he.trans (T.nodeDecode_encode I hI).symm)
        exact ⟨g,hg,hj' ▸ List.mem_toFinset.mp hj⟩
      · rintro ⟨g,hg,hj⟩
        exact ⟨g,hg,Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr hj,T.nodeDecode_encode I hI⟩⟩
    rw [hEq]
    apply (T.groupRoster J).finite_toSet.measurableSet_biUnion
    intro g hg
    let G:=fun z=>actualFrequencyGroup (D z) (fun I=>A I z) q g
    have hG:∀z,G z⊆T.nodes:=fun z=>(Finset.filter_subset _ _).trans (hD z)
    have hGM:∀Q∈T.nodes,MeasurableSet {z|Q∈G z}:=by
      intro Q hQ
      by_cases H:Q.1=g.1∧Q.2%25=g.2.2
      · have he:{z|Q∈G z}={z|Q∈D z}∩{z|q*2^g.2.1≤A Q z}∩{z|A Q z<q*2^(g.2.1+1)}:=by
          ext z
          simp [G,actualFrequencyGroup,H.1,H.2,and_assoc]
        rw [he]
        exact ((hDM Q hQ).inter (measurableSet_le measurable_const (hAM Q))).inter (measurableSet_lt (hAM Q) measurable_const)
      · have he:{z|Q∈G z}=∅:=by ext z;simp [G,actualFrequencyGroup,show ¬(Q.1=g.1∧Q.2%25=g.2.2) from H,←and_assoc]
        rw [he];exact MeasurableSet.empty
    exact (deleteGroup_measurable T hK G hG hGM).2.1 (T.nodeEncode I)
  · have he:{z|I∈actualGroupRecords T (θ:=θ) (η:=η) hK J (D z) (fun I=>A I z) q}=∅:=by
      ext z
      simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
      intro hz
      exact hI (actualGroupRecords_valid T hK J (D z) (fun I hI=>(T.nodes_mem_iff I).mp (hD z hI)) _ _ I hz)
    rw [he];exact MeasurableSet.empty

theorem uncoveredBad_mem_measurable (T:BetaFrequencyTree){K θ η:ℝ}(hK:0<K)(J:ℕ)
    (D:Plane→Finset FrequencyNode)(hD:∀z,D z⊆T.nodes)(hDM:∀I∈T.nodes,MeasurableSet {z|I∈D z})
    (A:FrequencyNode→Plane→ℝ)(hAM:∀I,Measurable (A I))(q:ℝ)(I:FrequencyNode)(hI:I∈T.nodes):
    MeasurableSet {z|I∈T.uncoveredBad (θ:=θ) (η:=η) hK J (D z) (fun I=>A I z) q}:=by
  let F:=fun z=>actualGroupRecords T (θ:=θ) (η:=η) hK J (D z) (fun I=>A I z) q
  have hF:∀z,F z⊆T.nodes:=fun z Q hQ=>(T.nodes_mem_iff Q).mpr
    (actualGroupRecords_valid T hK J (D z) (fun Q hQ=>(T.nodes_mem_iff Q).mp (hD z hQ)) _ _ Q hQ)
  have hEq:{z|I∈T.uncoveredBad (θ:=θ) (η:=η) hK J (D z) (fun I=>A I z) q}
      ={z|I∈D z}∩{z|∀Q∈F z,¬T.ancestor I Q}:=by
    ext z
    simp only [BetaFrequencyTree.uncoveredBad,Finset.mem_filter,Set.mem_ofPred_eq,Set.mem_inter_iff]
    constructor
    · rintro ⟨hI,hAvoid⟩
      refine ⟨hI,?_⟩
      intro Q hQ hA
      obtain ⟨R,hR,hQR⟩:=maximalFrequencyRecords_cover T (F z) Q hQ
      exact hAvoid R hR (T.ancestor_trans hA hQR)
    · rintro ⟨hI,hAvoid⟩
      exact ⟨hI,fun Q hQ=>hAvoid Q (Finset.mem_filter.mp hQ).1⟩
  rw [hEq]
  exact (hDM I hI).inter (finiteChoice_property_measurable T.nodes F hF
    (fun Q _=>actualGroupRecords_mem_measurable T hK J D hD hDM A hAM q Q) (fun R=>∀Q∈R,¬T.ancestor I Q))

theorem uncoveredBad_sum_measurable (T:BetaFrequencyTree){K θ η:ℝ}(hK:0<K)(J:ℕ)
    (D:Plane→Finset FrequencyNode)(hD:∀z,D z⊆T.nodes)(hDM:∀I∈T.nodes,MeasurableSet {z|I∈D z})
    (A:FrequencyNode→Plane→ℝ)(hAM:∀I,Measurable (A I))(q:ℝ):
    Measurable (fun z=>∑I∈T.uncoveredBad (θ:=θ) (η:=η) hK J (D z) (fun I=>A I z) q,A I z):=by
  let F:=fun z=>T.uncoveredBad (θ:=θ) (η:=η) hK J (D z) (fun I=>A I z) q
  have hSub:∀z,F z⊆T.nodes:=fun z=>(Finset.filter_subset _ _).trans (hD z)
  have hEq:(fun z=>∑I∈F z,A I z)=fun z=>∑I∈T.nodes,({z|I∈F z}:Set Plane).indicator (A I) z:=by
    funext z
    simp only [Set.indicator,Set.mem_ofPred_eq]
    have H:=Finset.sum_filter (s:=T.nodes) (p:=fun I=>I∈F z) (f:=fun I=>A I z)
    calc
      _=∑I∈T.nodes.filter (fun I=>I∈F z),A I z:=by
        congr 1
        ext I;exact ⟨fun h=>Finset.mem_filter.mpr ⟨hSub z h,h⟩,fun h=>(Finset.mem_filter.mp h).2⟩
      _=_:=by
        apply H.trans
        apply Finset.sum_congr rfl
        intro I hI
        by_cases h:I∈F z <;> simp [h]
  rw [hEq]
  exact Finset.measurable_fun_sum _ (fun I hI=>(hAM I).indicator (uncoveredBad_mem_measurable T hK J D hD hDM A hAM q I hI))

end R532.CFJLZSelection
