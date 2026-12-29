module
public import R532.ActualCFJLZTreeDeletion

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal

/-- Every fiber of an actual finite point-dependent subset is Borel. -/
theorem finiteChoice_fiber_measurable {ι X:Type*}[MeasurableSpace X]
    (U:Finset ι)(G:X → Finset ι)(hU:∀z,G z⊆U)
    (hM:∀i∈U,MeasurableSet {z|i∈G z})(F:Finset ι):
    MeasurableSet {z|G z=F} :=by
  classical
  by_cases hFU:F⊆U
  · have hEq:{z|G z=F}=⋂i∈U,if i∈F then {z|i∈G z} else {z|i∉G z}:=by
      ext z
      simp only [Set.mem_ofPred_eq,Set.mem_iInter]
      constructor
      · intro h i hi
        by_cases hh:i∈F <;> simp [hh,h]
      · intro h
        ext i
        by_cases hi:i∈U
        · specialize h i hi
          by_cases hh:i∈F <;> simp [hh] at h ⊢ <;> assumption
        · have h1:i∉G z:=fun hh=>hi (hU z hh)
          have h2:i∉F:=fun hh=>hi (hFU hh)
          simp [h1,h2]
    rw [hEq]
    exact U.finite_toSet.measurableSet_biInter (fun i hi=>by
      by_cases h:i∈F
      · simpa only [if_pos h] using hM i hi
      · rw [if_neg h]
        exact (hM i hi).compl)
  · have hEq:{z|G z=F}=(∅:Set X):=by
      ext z
      simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
      intro h
      exact hFU (h ▸ hU z)
    rw [hEq]
    exact MeasurableSet.empty

theorem finiteChoice_property_measurable {ι X:Type*}[MeasurableSpace X]
    (U:Finset ι)(G:X → Finset ι)(hU:∀z,G z⊆U)
    (hM:∀i∈U,MeasurableSet {z|i∈G z})(P:Finset ι → Prop):
    MeasurableSet {z|P (G z)} :=by
  classical
  let F:=U.powerset.filter P
  have he:{z|P (G z)}=⋃A∈F,{z|G z=A}:=by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨G z,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hU z),h⟩,rfl⟩
    · rintro ⟨A,hA,h⟩
      rw [h]
      exact (Finset.mem_filter.mp hA).2
  rw [he]
  exact F.finite_toSet.measurableSet_biUnion (fun A hA=>finiteChoice_fiber_measurable U G hU hM A)

/-- The literal lex-first deletion algorithm is measurable as a
function of the given finite measurable initial frequency group.
Both membership in survivors and presence/count of a record are
Borel properties; this needs no measurable choice axiom beyond the
finite enumeration. -/
theorem deleteGroup_measurable (T:BetaFrequencyTree){K θ η:ℝ}(hK:0<K)
    (G:Plane → Finset FrequencyNode)(hG:∀z,G z⊆T.nodes)
    (hM:∀I∈T.nodes,MeasurableSet {z|I∈G z}):
    (∀I:FrequencyNode,MeasurableSet {z|I∈(T.deleteGroup (θ:=θ) (η:=η) hK (G z)).2}) ∧
    (∀j:ℕ,MeasurableSet {z|j∈(T.deleteGroup (θ:=θ) (η:=η) hK (G z)).1}) ∧
    ∀(P:ℕ → Prop)(n:ℕ),
      MeasurableSet {z|heavyCount P (T.deleteGroup (θ:=θ) (η:=η) hK (G z)).1=n} :=by
  exact ⟨fun I=>finiteChoice_property_measurable T.nodes G hG hM
      (fun F=>I∈(T.deleteGroup (θ:=θ) (η:=η) hK F).2),
    fun j=>finiteChoice_property_measurable T.nodes G hG hM
      (fun F=>j∈(T.deleteGroup (θ:=θ) (η:=η) hK F).1),
    fun P n=>finiteChoice_property_measurable T.nodes G hG hM
      (fun F=>heavyCount P (T.deleteGroup (θ:=θ) (η:=η) hK F).1=n)⟩

end R532.CFJLZSelection
