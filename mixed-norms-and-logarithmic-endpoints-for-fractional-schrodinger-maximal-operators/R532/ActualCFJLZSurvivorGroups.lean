module
public import R532.ActualCFJLZRecordBroadBudget
public import R532.ActualCFJLZSupDyadicBridge

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def BetaFrequencyTree.survivingGroup (T:BetaFrequencyTree){K θ η:ℝ}(hK:0<K)
    (D:Finset FrequencyNode)(A:FrequencyNode → ℝ)(q:ℝ)(g:GroupIndex):Finset FrequencyNode:=
  (T.deleteGroup (θ:=θ) (η:=η) hK (actualFrequencyGroup D A q g)).2

theorem BetaFrequencyTree.survivingGroup_subset (T:BetaFrequencyTree){K θ η:ℝ}(hK:0<K)
    (D:Finset FrequencyNode)(hD:∀I ∈ D,T.validNode I)(A:FrequencyNode → ℝ)(q:ℝ)(g:GroupIndex):
    T.survivingGroup (θ:=θ) (η:=η) hK D A q g⊆actualFrequencyGroup D A q g:=
  (T.deleteGroup_spec hK _ (fun I hI=>hD I (Finset.mem_filter.mp hI).1)).1

def BetaFrequencyTree.uncoveredBad (T:BetaFrequencyTree){K θ η:ℝ}(hK:0<K)(J:ℕ)
    (D:Finset FrequencyNode)(A:FrequencyNode → ℝ)(q:ℝ):Finset FrequencyNode:=
  D.filter (fun I=>∀R∈actualMaximalRecords T (θ:=θ) (η:=η) hK J D A q,¬ T.ancestor I R)

theorem uncoveredBad_sum_le (T:BetaFrequencyTree){K θ η:ℝ}(hK:0<K)(J:ℕ)
    (D:Finset FrequencyNode)(hD:∀I∈D,T.validNode I)(A:FrequencyNode → ℝ){q:ℝ}(hq:0<q)
    (hA:∀I,0 ≤ A I)(hUp:∀I∈D,A I<q*2^J):
    ∑I∈T.uncoveredBad (θ:=θ) (η:=η) hK J D A q,A I ≤ D.card*q+
      ∑g∈T.groupRoster J,∑I∈T.survivingGroup (θ:=θ) (η:=η) hK D A q g,A I:=by
  let F:=T.uncoveredBad (θ:=θ) (η:=η) hK J D A q
  have hS:F.filter (fun I=>q≤A I)⊆actualGroupSurvivors T (θ:=θ) (η:=η) hK J D A q:=by
    intro I hi
    have hi':=Finset.mem_filter.mp hi
    have hf:=Finset.mem_filter.mp hi'.1
    rcases actualGroupSurvivors_cover T hK J D hD A hq hUp I hf.1 hi'.2 with hs|⟨R,hR,hAnc⟩
    · exact hs
    · exact (hf.2 R hR hAnc).elim
  have hL:∑I∈F.filter (fun I=>¬ q≤A I),A I ≤ D.card*q:=by
    calc
      _ ≤ ∑I∈F.filter (fun I=>¬ q≤A I),q:=Finset.sum_le_sum (fun I hi=>le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2))
      _=(((F.filter (fun I=>¬ q≤A I)).card:ℝ))*q:=by simp
      _ ≤ _:=mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))) hq.le
  have hG:∑I∈F.filter (fun I=>q≤A I),A I ≤
      ∑g∈T.groupRoster J,∑I∈T.survivingGroup (θ:=θ) (η:=η) hK D A q g,A I:=
    (Finset.sum_le_sum_of_subset_of_nonneg hS (fun I _ _=>hA I)).trans
      (nonneg_sum_biUnion_le _ _ _ hA)
  have hSplit:=Finset.sum_filter_add_sum_filter_not F (fun I=>q≤A I) A
  change ∑I∈F,A I ≤ _
  linarith only [hSplit,hL,hG]

theorem survivingGroup_measurable (T:BetaFrequencyTree){K θ η:ℝ}(hK:0<K)
    (D:Plane → Finset FrequencyNode)(hD:∀z,D z⊆T.nodes)
    (hDM:∀I∈T.nodes,MeasurableSet {z|I∈D z})(A:FrequencyNode → Plane → ℝ)
    (hAM:∀I,Measurable (A I))(q:ℝ)(g:GroupIndex):
    ∀I,MeasurableSet {z|I∈T.survivingGroup (θ:=θ) (η:=η) hK (D z) (fun I=>A I z) q g}:=by
  let G:=fun z=>actualFrequencyGroup (D z) (fun I=>A I z) q g
  have hG:∀z,G z⊆T.nodes:=fun z=>(Finset.filter_subset _ _).trans (hD z)
  have hGM:∀I∈T.nodes,MeasurableSet {z|I∈G z}:=by
    intro I hI
    by_cases H:I.1=g.1∧I.2%25=g.2.2
    · have he:{z|I∈G z}={z|I∈D z}∩{z|q*2^g.2.1≤A I z}∩{z|A I z<q*2^(g.2.1+1)}:=by
        ext z
        simp [G,actualFrequencyGroup,H.1,H.2,and_assoc]
      rw [he]
      exact ((hDM I hI).inter (measurableSet_le measurable_const (hAM I))).inter (measurableSet_lt (hAM I) measurable_const)
    · have he:{z|I∈G z}=∅:=by ext z;simp [G,actualFrequencyGroup,show ¬(I.1=g.1∧I.2%25=g.2.2) from H,←and_assoc]
      rw [he];exact MeasurableSet.empty
  exact (deleteGroup_measurable T hK G hG hGM).1

end R532.CFJLZSelection
