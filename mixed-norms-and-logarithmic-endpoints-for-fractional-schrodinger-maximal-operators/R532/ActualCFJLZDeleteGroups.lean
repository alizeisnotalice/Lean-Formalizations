module
public import R532.ActualCFJLZRecordBudgets

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal

abbrev GroupIndex := ℕ×ℕ×ℕ

def BetaFrequencyTree.groupRoster (T:BetaFrequencyTree)(J:ℕ):Finset GroupIndex :=
  Finset.range (T.depth+1) ×ˢ (Finset.range J ×ˢ Finset.range 25)

def actualFrequencyGroup (D:Finset FrequencyNode)(A:FrequencyNode → ℝ)(q:ℝ)(g:GroupIndex):Finset FrequencyNode :=
  D.filter (fun I=>I.1=g.1 ∧ I.2%25=g.2.2 ∧ q*2^g.2.1 ≤ A I ∧ A I<q*2^(g.2.1+1))

theorem actualFrequencyGroup_cover (T:BetaFrequencyTree)(J:ℕ)
    (D:Finset FrequencyNode)(hD:∀I∈D,T.validNode I)(A:FrequencyNode → ℝ){q:ℝ}(hq:0<q)
    (hUp:∀I∈D,A I<q*2^J)(I:FrequencyNode)(hi:I∈D)(ha:q ≤ A I):
    ∃g∈T.groupRoster J,I∈actualFrequencyGroup D A q g :=by
  obtain ⟨j,hj,hlo,hhi⟩:=dyadic_bin_exists hq ha J (hUp I hi)
  let g:GroupIndex:=(I.1,j,I.2%25)
  refine ⟨g,?_,Finset.mem_filter.mpr ⟨hi,rfl,rfl,hlo,hhi⟩⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by change I.1<T.depth+1;have H:=(hD I hi).1;omega),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hj,Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))⟩⟩

theorem actualFrequencyGroup_card {T:BetaFrequencyTree}
    (D:Finset FrequencyNode)(hD:∀I∈D,T.validNode I)(A:FrequencyNode → ℝ)(q:ℝ)(g:GroupIndex):
    (actualFrequencyGroup D A q g).card ≤ T.Hnat :=
  T.group_card_le _ g.1 (fun I hI=>⟨hD I (Finset.mem_filter.mp hI).1,(Finset.mem_filter.mp hI).2.1⟩)

theorem actualFrequencyGroup_mod_sep (D:Finset FrequencyNode)(A:FrequencyNode → ℝ)(q:ℝ)(g:GroupIndex)
    {I J:FrequencyNode}(hI:I∈actualFrequencyGroup D A q g)(hJ:J∈actualFrequencyGroup D A q g)(hne:I≠J):
    I.1=J.1 ∧ (25 ≤ I.2-J.2 ∨ 25 ≤ J.2-I.2):=by
  have h1:=(Finset.mem_filter.mp hI).2
  have h2:=(Finset.mem_filter.mp hJ).2
  have hr:I.1=J.1:=h1.1.trans h2.1.symm
  have hne':I.2≠J.2:=fun h=>hne (Prod.ext hr h)
  have hmod:I.2%25=J.2%25:=h1.2.1.trans h2.2.1.symm
  exact ⟨hr,by omega⟩

def actualGroupRecords (T:BetaFrequencyTree){K θ η:ℝ}(hK:0<K)(J:ℕ)
    (D:Finset FrequencyNode)(A:FrequencyNode → ℝ)(q:ℝ):Finset FrequencyNode:=
  (T.groupRoster J).biUnion (fun g=>
    ((T.deleteGroup (θ:=θ) (η:=η) hK (actualFrequencyGroup D A q g)).1.toFinset).image T.nodeDecode)

def actualMaximalRecords (T:BetaFrequencyTree){K θ η:ℝ}(hK:0<K)(J:ℕ)
    (D:Finset FrequencyNode)(A:FrequencyNode → ℝ)(q:ℝ):Finset FrequencyNode :=
  maximalFrequencyRecords T (actualGroupRecords T (θ:=θ) (η:=η) hK J D A q)

def actualGroupSurvivors (T:BetaFrequencyTree){K θ η:ℝ}(hK:0<K)(J:ℕ)
    (D:Finset FrequencyNode)(A:FrequencyNode → ℝ)(q:ℝ):Finset FrequencyNode :=
  (T.groupRoster J).biUnion (fun g=>(T.deleteGroup (θ:=θ) (η:=η) hK (actualFrequencyGroup D A q g)).2)

theorem actualGroupRecords_valid (T:BetaFrequencyTree){K θ η:ℝ}(hK:0<K)(J:ℕ)
    (D:Finset FrequencyNode)(hD:∀I∈D,T.validNode I)(A:FrequencyNode → ℝ)(q:ℝ):
    ∀I∈actualGroupRecords T (θ:=θ) (η:=η) hK J D A q,T.validNode I :=by
  intro I hi
  obtain ⟨g,hg,hi⟩:=Finset.mem_biUnion.mp hi
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
  have HG:=T.deleteGroup_spec (θ:=θ) (η:=η) hK (actualFrequencyGroup D A q g)
    (fun I hI=>hD I (Finset.mem_filter.mp hI).1)
  exact HG.2.1 j (List.mem_toFinset.mp hj)

theorem actualMaximalRecords_disjoint (T:BetaFrequencyTree){K θ η:ℝ}(hK:0<K)(J:ℕ)
    (D:Finset FrequencyNode)(hD:∀I∈D,T.validNode I)(A:FrequencyNode → ℝ)(q:ℝ):
    (↑(actualMaximalRecords T (θ:=θ) (η:=η) hK J D A q):Set FrequencyNode).PairwiseDisjoint T.nodeInterval :=
  maximalFrequencyRecords_disjoint T _ (fun I hi=>(actualGroupRecords_valid T hK J D hD A q I hi).1)

/-- Every original non-negligible bad interval either survives its
actual group or is contained in an actual maximal record. -/
theorem actualGroupSurvivors_cover (T:BetaFrequencyTree){K θ η:ℝ}(hK:0<K)(J:ℕ)
    (D:Finset FrequencyNode)(hD:∀I∈D,T.validNode I)(A:FrequencyNode → ℝ){q:ℝ}(hq:0<q)
    (hUp:∀I∈D,A I<q*2^J)(I:FrequencyNode)(hi:I∈D)(ha:q ≤ A I):
    I∈actualGroupSurvivors T (θ:=θ) (η:=η) hK J D A q ∨
      ∃Q∈actualMaximalRecords T (θ:=θ) (η:=η) hK J D A q,T.ancestor I Q :=by
  obtain ⟨g,hg,hig⟩:=actualFrequencyGroup_cover T J D hD A hq hUp I hi ha
  let F:=actualFrequencyGroup D A q g
  have H:=T.deleteGroup_spec (θ:=θ) (η:=η) hK F
    (fun I hI=>hD I (Finset.mem_filter.mp hI).1)
  by_cases hI:I∈(T.deleteGroup (θ:=θ) (η:=η) hK F).2
  · exact Or.inl (Finset.mem_biUnion.mpr ⟨g,hg,hI⟩)
  · have hEx:∃j∈(T.deleteGroup (θ:=θ) (η:=η) hK F).1,T.ancestor I (T.nodeDecode j):=by
      by_contra! h
      exact hI ((H.2.2.2 I hig).mpr h)
    obtain ⟨j,hj,hij⟩:=hEx
    have hRec:T.nodeDecode j∈actualGroupRecords T (θ:=θ) (η:=η) hK J D A q:=
      Finset.mem_biUnion.mpr ⟨g,hg,Finset.mem_image.mpr ⟨j,List.mem_toFinset.mpr hj,rfl⟩⟩
    obtain ⟨Q,hQ,hAQ⟩:=maximalFrequencyRecords_cover T _ _ hRec
    exact Or.inr ⟨Q,hQ,T.ancestor_trans hij hAQ⟩

end R532.CFJLZSelection
