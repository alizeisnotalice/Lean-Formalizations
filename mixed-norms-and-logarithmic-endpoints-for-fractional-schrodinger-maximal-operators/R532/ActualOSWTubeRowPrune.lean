module
public import R532.ActualOSWHeavyScale

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Measured finite pruning, on arbitrary actual Borel sets. Retain
every family member whose section mass exceeds the threshold. The
union loses at most the original cardinal times this threshold,
and retained sets' original mass is unchanged after restricting
to the new union. -/
theorem oswMeasured_prune {X ι:Type*}[MeasurableSpace X]
    (ν:Measure X)[IsProbabilityMeasure ν](I:Finset ι)(S:ι → Set X)
    (H:Set X)(hH:MeasurableSet H)(hS:∀i∈I,MeasurableSet (S i))
    (hCover:H  ⊆  ⋃i∈I,S i)(a:ℝ)(ha:0  ≤  a):
    ∃J:Finset ι,∃Y:Set X, J ⊆ I ∧ MeasurableSet Y ∧ Y ⊆ H ∧
      Y ⊆ (⋃ i∈J,S i) ∧
      ν.real H-(I.card:ℝ)*a  ≤  ν.real Y ∧
      ∀i∈J,a ≤ ν.real (S i∩Y) ∧ S i∩Y=S i∩H:=by
  classical
  let J:= I.filter (fun i=>a  ≤  ν.real (S i∩H))
  let B:= I.filter (fun i=> ¬a  ≤  ν.real (S i∩H))
  let Y:=H∩(⋃i∈J,S i)
  have hJ:J ⊆ I:=Finset.filter_subset _ _
  have hB:B ⊆ I:=Finset.filter_subset _ _
  have hYm:MeasurableSet Y:=hH.inter (Finset.measurableSet_biUnion J (fun i hi=> hS i (hJ hi)))
  have hSub:H ⊆ Y∪(⋃i∈B,S i∩H):=by
    intro x hx
    obtain ⟨i,hi⟩:=Set.mem_iUnion.mp (hCover hx)
    obtain ⟨hiI,hsi⟩:=Set.mem_iUnion.mp hi
    by_cases hh:a  ≤  ν.real (S i∩H)
    · exact Or.inl ⟨hx,Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hiI,hh⟩,hsi⟩⟩⟩
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hiI,hh⟩,hsi,hx⟩⟩)
  have hLoss:ν.real (⋃ i∈B,S i∩H) ≤ (I.card:ℝ)*a:=by
    calc
      _  ≤  ∑ i ∈ B, ν.real (S i∩H):=measureReal_biUnion_finset_le _ _
      _  ≤  ∑ _i ∈ B,a:=Finset.sum_le_sum (fun i hi=>(lt_of_not_ge (Finset.mem_filter.mp hi).2).le)
      _ = (B.card:ℝ)*a:=by simp [nsmul_eq_mul]
      _  ≤  _:=mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hB) ha
  have hTotal:ν.real H ≤ ν.real Y + (I.card:ℝ)*a:=
    (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl hLoss))
  refine ⟨J,Y,hJ,hYm,Set.inter_subset_left,Set.inter_subset_right,by linarith,?_⟩
  intro i hi
  have he:S i∩Y=S i∩H:=by
    apply Set.Subset.antisymm
    · exact Set.inter_subset_inter_right _ Set.inter_subset_left
    · intro x hx
      exact ⟨hx.1,hx.2,Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hx.1⟩⟩⟩
  exact ⟨by rw [he];exact (Finset.mem_filter.mp hi).2,he⟩

/-- Full two-direction strip family at x (not an abstract label family):
its union is exactly the section of the genuine heavy event. -/
def oswAllHeavyLabels (ν:Measure ℂ)(G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(x:ℂ):Finset (Bool × (ℤ × ℤ)):=
  (Finset.univ : Finset Bool).biUnion (fun v => (oswHeavyLabels ν G K s n v x).image (Prod.mk v))

theorem oswAllHeavyLabels_mem (ν:Measure ℂ)(G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(x:ℂ)(q:Bool × (ℤ × ℤ)):
    q∈oswAllHeavyLabels ν G K s n x ↔ q.2∈oswHeavyLabels ν G K s n q.1 x:=by
  constructor
  · intro h
    obtain ⟨v,hv,hq⟩:=Finset.mem_biUnion.mp h
    obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hq
    rw [←he]
    exact hp
  · intro h
    exact Finset.mem_biUnion.mpr ⟨q.1,Finset.mem_univ _,Finset.mem_image.mpr ⟨q.2,h,rfl⟩⟩

theorem oswAllHeavyLabels_rowCover (ν:Measure ℂ)(G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(x:ℂ):
    {y|(x,y)∈G∩oswHeavyAt ν G K s n} =
    ⋃q∈oswAllHeavyLabels ν G K s n x,oswSection G (oswGridStrip n q.1 q.2) x:=by
  ext y
  constructor
  · rintro ⟨hG,hH⟩
    obtain ⟨v,hv⟩:=Set.mem_iUnion.mp hH
    obtain ⟨q,hq⟩:=Set.mem_iUnion.mp hv
    obtain ⟨hLabel,hh⟩:=Set.mem_iUnion.mp hq
    refine Set.mem_iUnion.mpr ⟨(v,q),Set.mem_iUnion.mpr ⟨?_,hG,hh.2.1⟩⟩
    exact (oswAllHeavyLabels_mem ν G K s n x (v,q)).2 (Finset.mem_filter.mpr ⟨hLabel,hh.1,hh.2.2⟩)
  · intro hy
    obtain ⟨q,hq⟩:=Set.mem_iUnion.mp hy
    obtain ⟨hLabel,hh⟩:=Set.mem_iUnion.mp hq
    have h:=Finset.mem_filter.mp ((oswAllHeavyLabels_mem ν G K s n x q).1 hLabel)
    exact ⟨hh.1,Set.mem_iUnion.mpr ⟨q.1,Set.mem_iUnion.mpr ⟨q.2,Set.mem_iUnion.mpr ⟨h.1,h.2.1,hh.2,h.2.2⟩⟩⟩⟩

theorem oswAllHeavyLabels_card (ν:Measure ℂ)[IsProbabilityMeasure ν]
    {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)(x:ℂ)
    {κ:ℝ}(hκ:0<κ)(hSep:∀y,(x,y)∈G  →  κ ≤  max |y.re-x.re| |y.im-x.im|)
    (K s:ℝ)(hK:0<K)(n:ℕ):
    ((oswAllHeavyLabels ν G K s n x).card:ℝ)*(K*(rwScale 2 n)^s) ≤ 14*(24/κ+1):=by
  let U:=oswAllHeavyLabels ν G K s n x
  let τ:= K*(rwScale 2 n)^s
  have hτ:0 ≤ τ:=mul_nonneg hK.le (Real.rpow_nonneg (rwScale_pos (by norm_num) n).le _)
  have hc:U.card  ≤  ∑ v:Bool,(oswHeavyLabels ν G K s n v x).card:=by
    unfold U oswAllHeavyLabels
    exact (Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun v _=>Finset.card_image_le))
  calc
    _  ≤  (∑ v:Bool,((oswHeavyLabels ν G K s n v x).card:ℝ))*τ:=mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hτ
    _ = ∑ v:Bool,((oswHeavyLabels ν G K s n v x).card:ℝ)*τ:=Finset.sum_mul _ _ _
    _  ≤  ∑ _v:Bool,7*(24/κ+1):=Finset.sum_le_sum (fun v _=>oswHeavyLabels_card ν hG x hκ hSep K s hK n v)
    _ = _:=by simp [nsmul_eq_mul];ring

end
end R532
