module
public import R604.PublicPaperVocabulary
public import R604.ActualConflictSecondPower

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section

-- Source declaration relocated unchanged to PublicPaperVocabulary: ConflictPriorityKey

instance conflictPriorityKey_measurableSpace:MeasurableSpace ConflictPriorityKey:=
  inferInstanceAs (MeasurableSpace (ℝ×ℝ))

theorem conflictPriorityKey_lt_measurable:MeasurableSet {p:ConflictPriorityKey×ConflictPriorityKey|p.1<p.2}:=by
  have H:{p:ConflictPriorityKey×ConflictPriorityKey|p.1<p.2}=
    {p| (ofLex p.1).1<(ofLex p.2).1}∪
      ({p|(ofLex p.1).1=(ofLex p.2).1}∩{p|(ofLex p.1).2<(ofLex p.2).2}):=by
    ext p
    change toLex (ofLex p.1)<toLex (ofLex p.2)↔_
    rw [Prod.Lex.toLex_lt_toLex]
    rfl
  rw [H]
  have h1:Measurable (fun p:ConflictPriorityKey×ConflictPriorityKey=>(ofLex p.1).1):=measurable_fst.comp measurable_fst
  have h2:Measurable (fun p:ConflictPriorityKey×ConflictPriorityKey=>(ofLex p.2).1):=measurable_fst.comp measurable_snd
  have h3:Measurable (fun p:ConflictPriorityKey×ConflictPriorityKey=>(ofLex p.1).2):=measurable_snd.comp measurable_fst
  have h4:Measurable (fun p:ConflictPriorityKey×ConflictPriorityKey=>(ofLex p.2).2):=measurable_snd.comp measurable_snd
  exact (measurableSet_lt h1 h2).union ((measurableSet_eq_fun h1 h2).inter (measurableSet_lt h3 h4))

theorem conflictPriorityKey_eq_measurable:MeasurableSet {p:ConflictPriorityKey×ConflictPriorityKey|p.1=p.2}:=by
  have H:{p:ConflictPriorityKey×ConflictPriorityKey|p.1=p.2}=
    {p|(ofLex p.1).1=(ofLex p.2).1}∩{p|(ofLex p.1).2=(ofLex p.2).2}:=by
    ext p
    change p.1=p.2↔(ofLex p.1).1=(ofLex p.2).1∧(ofLex p.1).2=(ofLex p.2).2
    rw [←ofLex.injective.eq_iff,Prod.ext_iff]
  rw [H]
  exact (measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)).inter
    (measurableSet_eq_fun (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd))

-- Source declaration relocated unchanged to PublicPaperVocabulary: conflictUniformPriority

instance conflictUniformPriority_probability:IsProbabilityMeasure conflictUniformPriority:=by
  constructor
  rw [conflictUniformPriority,Measure.restrict_apply_univ,Real.volume_Icc]
  norm_num

theorem conflictUniformPriority_atomless (x:ℝ):conflictUniformPriority {x}=0:=by
  rw [conflictUniformPriority,Measure.restrict_apply (measurableSet_singleton _)]
  exact measure_mono_null (inter_subset_left) (measure_singleton _)

-- Source declaration relocated unchanged to PublicPaperVocabulary: BorelHeightMarkFamily

-- Source declaration relocated unchanged to PublicPaperVocabulary: BorelHeightMarkFamily.priorityFamily

theorem BorelHeightMarkFamily.priorityFamily_exists {Ω:Type*}[MeasurableSpace Ω]{B:ℕ}
    (D:BorelHeightMarkFamily Ω B)(j:ℕ)(m:Fin B):
    Measurable (fun z=>D.priorityFamily.existsAt z j m):=
  (D.exists_measurable j m).comp measurable_fst

theorem BorelHeightMarkFamily.priorityFamily_key {Ω:Type*}[MeasurableSpace Ω]{B:ℕ}
    (D:BorelHeightMarkFamily Ω B)(j:ℕ)(m:Fin B):
    Measurable (fun z=>D.priorityFamily.key z j m):=
  (D.height_measurable j m |>.comp measurable_fst).prodMk measurable_snd

theorem BorelHeightMarkFamily.priorityFamily_atomless {Ω:Type*}[MeasurableSpace Ω]{B:ℕ}
    (D:BorelHeightMarkFamily Ω B)(μ:Measure Ω)[IsProbabilityMeasure μ](j:ℕ)(m:Fin B)(k:ConflictPriorityKey):
    (μ.prod conflictUniformPriority) {z|D.priorityFamily.key z j m=k}=0:=by
  have hSub:{z|D.priorityFamily.key z j m=k}⊆(Set.univ:Set Ω)×ˢ{(ofLex k).2}:=by
    intro z hz
    refine ⟨Set.mem_univ _,?_⟩
    exact congrArg (fun k:ConflictPriorityKey=>(ofLex k).2) hz
  apply measure_mono_null hSub
  rw [Measure.prod_prod,measure_univ,conflictUniformPriority_atomless,mul_zero]

end
end R604
