module
public import R587.ActualCornerDegreeConcentration
public import R587.ActualCodingMixture
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
open Classical
variable {n k:ℕ}

instance paperSignListMeasurable (n:ℕ):MeasurableSpace (List (Fin n×Bool)):=⊤
instance paperSignListMeasurableSingleton (n:ℕ):MeasurableSingletonClass (List (Fin n×Bool)):=⟨fun _=>trivial⟩

theorem paperBlockFilter_sum_length (w:List (Fin n×Bool)):
    ∑i:Fin n,(paperBlockFilter i w).length=w.length:=by
  induction w with
  | nil=>simp [paperBlockFilter]
  | cons a w ih=>
    have he:∀i:Fin n,(paperBlockFilter i (a::w)).length=(paperBlockFilter i w).length+(if i=a.1 then 1 else 0):=by
      intro i
      unfold paperBlockFilter
      by_cases h:i=a.1
      · subst i;simp
      · simp [h,Ne.symm h]
    simp_rw [he]
    rw [Finset.sum_add_distrib,ih]
    simp

theorem paperPrefixBlocks_length (m:Fin n→ℕ){w:List (Fin n×Bool)}(hw:w∈paperPrefixBlocks m n):
    w.length=paperDegreeTotal m:=by
  unfold paperDegreeTotal
  rw [←paperBlockFilter_sum_length w]
  apply Finset.sum_congr rfl
  intro i hi
  rw [paperPrefixBlocks_count m hw i,if_pos i.isLt]

def paperSkeletonOfList (w:List (Fin n×Bool)):CodingSkeleton n:=⟨w.length,w.get⟩

theorem paperSkeletonOfList_injective:Function.Injective (paperSkeletonOfList (n:=n)):=by
  intro u v huv
  have H:=congrArg (fun s:CodingSkeleton n=>List.ofFn s.letters) huv
  simpa [paperSkeletonOfList,List.ofFn_get] using H

def paperSignPMF (D:SmallRadialProjection k)(m:Fin n→ℕ):PMF (List (Fin n×Bool)):=
  ⟨fun w=>if w∈paperPrefixBlocks m n then ENNReal.ofReal (paperDegreeSignMass k m w) else 0,by
    apply (CompleteLattice.summable : Summable (fun w:List (Fin n×Bool)=>if w∈paperPrefixBlocks m n then ENNReal.ofReal (paperDegreeSignMass k m w) else 0)).hasSum_iff.mpr
    rw [tsum_eq_sum (s:=paperPrefixBlocks m n) (fun w hw=>if_neg hw)]
    simp only [Finset.sum_ite_mem,Finset.inter_self]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun w _=>paperDegreeSignMass_nonneg D m w),paperDegreeSignMass_sum D m]
    simp⟩

theorem paperSignPMF_apply (D:SmallRadialProjection k)(m:Fin n→ℕ)(w:List (Fin n×Bool)):
    paperSignPMF D m w=if w∈paperPrefixBlocks m n then ENNReal.ofReal (paperDegreeSignMass k m w) else 0:=rfl

def paperSkeletonLaw (D:SmallRadialProjection k){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)(α β:ℕ→ℝ):PMF (CodingSkeleton n):=
  ((paperDegreePMF n hδ hδ1 α β).bind (paperSignPMF D)).map paperSkeletonOfList

theorem paperSkeletonLaw_point (D:SmallRadialProjection k){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)(α β:ℕ→ℝ)
    (m:Fin n→ℕ){w:List (Fin n×Bool)}(hw:w∈paperPrefixBlocks m n):
    paperSkeletonLaw D hδ hδ1 α β (paperSkeletonOfList w)=
      ENNReal.ofReal (‖paperDegreeScalar δ α β m‖^2*paperDegreeSignMass k m w):=by
  unfold paperSkeletonLaw
  rw [PMF.map_apply,tsum_eq_single w]
  · rw [if_pos rfl,PMF.bind_apply,tsum_eq_single m]
    · rw [paperDegreePMF_apply,paperSignPMF_apply,if_pos hw,ENNReal.ofReal_mul (sq_nonneg _)]
    · intro d hd
      rw [paperSignPMF_apply,if_neg (fun hD=>hd (paperPrefixBlocks_degree_injective hD hw)),mul_zero]
  · intro v hv
    rw [if_neg (fun h=>hv (paperSkeletonOfList_injective h.symm))]

theorem paperSignPMF_degree (D:SmallRadialProjection k)(m:Fin n→ℕ)(B:Set ℕ):
    (paperSignPMF D m).toMeasure {w|w.length∈B}=if paperDegreeTotal m∈B then 1 else 0:=by
  classical
  rw [PMF.toMeasure_apply _ (Set.to_countable _).measurableSet]
  -- The same finite conditional PMF vanishes outside its exact sign list support.
  have hEq:∀w:List (Fin n×Bool),({w|w.length∈B}:Set (List (Fin n×Bool))).indicator (paperSignPMF D m) w =
      if paperDegreeTotal m∈B then paperSignPMF D m w else 0:=by
    intro w
    by_cases hw:w∈paperPrefixBlocks m n
    · rw [Set.indicator_apply]
      change (if w.length∈B then _ else 0)=_
      rw [paperPrefixBlocks_length m hw]
    · rw [paperSignPMF_apply,if_neg hw]
      rw [Set.indicator_apply]
      split_ifs <;> simp only [paperSignPMF_apply,if_neg hw]
  simp_rw [hEq]
  split_ifs
  · exact (paperSignPMF D m).tsum_coe
  · simp

theorem paperSkeletonLaw_degree (D:SmallRadialProjection k){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)(α β:ℕ→ℝ)
    (B:Set ℕ):
    (paperSkeletonLaw (n:=n) D hδ hδ1 α β).toMeasure {s|s.d∈B}=
      paperDegreeMeasure n hδ hδ1 α β {m|paperDegreeTotal m∈B}:=by
  classical
  unfold paperSkeletonLaw
  rw [PMF.toMeasure_map_apply _ _ _ (show Measurable (paperSkeletonOfList (n:=n)) from measurable_of_countable _) (show MeasurableSet {s:CodingSkeleton n|s.d∈B} by trivial)]
  rw [PMF.toMeasure_bind_apply _ _ _ (show MeasurableSet (paperSkeletonOfList ⁻¹' {s:CodingSkeleton n|s.d∈B}) from (Set.to_countable _).measurableSet)]
  change (∑'m, paperDegreePMF n hδ hδ1 α β m*(paperSignPMF D m).toMeasure {w|w.length∈B})=_
  simp_rw [paperSignPMF_degree D _ B]
  rw [←Measure.toPMF_toMeasure (paperDegreeMeasure n hδ hδ1 α β),←paperDegreePMF,PMF.toMeasure_apply _ (Set.to_countable _).measurableSet]
  congr 1
  funext m
  by_cases h:paperDegreeTotal m∈B <;> simp [h]

end PaperGenerator
end R587
