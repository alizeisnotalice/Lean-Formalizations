module
public import R532.ActualBSGGoodSubsets

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

variable {α β:Type*}

def bsgGoodIntermediate (U:Finset α)(B:Finset β)(E:α → β → Prop)(τ:ℝ)(a:α)(b:β):Finset α:=
  (bsgNbrA U E b).filter (fun z=>τ*(B.card:ℝ) ≤ ((bsgCommonB B E a z).card:ℝ))

def bsgPaths (U:Finset α)(B:Finset β)(E:α → β → Prop)(τ:ℝ)(a:α)(b:β):Finset (α × β):=
  (bsgGoodIntermediate U B E τ a b).biUnion (fun z=>(bsgCommonB B E a z).image (Prod.mk z))

theorem bsgPath_membership (U:Finset α)(B:Finset β)(E:α → β → Prop)(τ:ℝ)(a:α)(b:β)(p:α × β)
    (hp:p∈bsgPaths U B E τ a b):
    p.1∈U∧p.2∈B∧E a p.2∧E p.1 p.2∧E p.1 b:=by
  obtain ⟨z,hz,hp⟩:=Finset.mem_biUnion.mp hp
  obtain ⟨w,hw,he⟩:=Finset.mem_image.mp hp
  rw [←he]
  have hU:=Finset.mem_filter.mp (Finset.mem_filter.mp hz).1
  have hB:=Finset.mem_filter.mp hw
  exact ⟨hU.1,hB.1,hB.2.1,hB.2.2,hU.2⟩

theorem bsgPaths_card_sum (U:Finset α)(B:Finset β)(E:α → β → Prop)(τ:ℝ)(a:α)(b:β):
    (bsgPaths U B E τ a b).card=
      ∑ z ∈ bsgGoodIntermediate U B E τ a b,(bsgCommonB B E a z).card:=by
  unfold bsgPaths
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro z hz
    exact Finset.card_image_of_injective _ (fun w w' h=>congrArg Prod.snd h)
  · intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨x,hx,he⟩:=Finset.mem_image.mp hp
    obtain ⟨y,hy,hf⟩:=Finset.mem_image.mp hq
    exact hij (congrArg Prod.fst (he.trans hf.symm))

/-- Every pair from the good left/right sets has genuinely many
length-three paths in the original restricted graph. This is
the path-count core of asymmetric Balog–Szemerédi–Gowers. -/
theorem bsgLengthThree_count (U:Finset α)(B:Finset β)(E:α → β → Prop){τ:ℝ}(hτ:0 ≤ τ)
    (a:α)(b:β)
    (hA:((bsgBadDegree U B E τ a).card:ℝ) ≤ τ*(U.card:ℝ)/8)
    (hB:τ*(U.card:ℝ)/4 ≤ ((bsgNbrA U E b).card:ℝ)):
    τ^2*(U.card:ℝ)*(B.card:ℝ)/8 ≤ ((bsgPaths U B E τ a b).card:ℝ):=by
  let W:=bsgNbrA U E b
  let I:=bsgGoodIntermediate U B E τ a b
  let J:=W.filter (fun z=>¬τ*(B.card:ℝ) ≤ ((bsgCommonB B E a z).card:ℝ))
  have hCard:(I.card:ℝ)+(J.card:ℝ)=W.card:=
    bsgReal_trim_complement W _
  have hJ:J ⊆ bsgBadDegree U B E τ a:=by
    intro z hz
    have H:=Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp H.1).1,lt_of_not_ge H.2⟩
  have hJc:(J.card:ℝ) ≤ ((bsgBadDegree U B E τ a).card:ℝ):=by exact_mod_cast Finset.card_le_card hJ
  have hIc:τ*(U.card:ℝ)/8 ≤ (I.card:ℝ):=by linarith only [hA,hB,hCard,hJc]
  have hM:∀z∈I,τ*(B.card:ℝ) ≤ ((bsgCommonB B E a z).card:ℝ):=fun z hz=>(Finset.mem_filter.mp hz).2
  rw [bsgPaths_card_sum,Nat.cast_sum]
  calc
    _  ≤  (I.card:ℝ)*(τ*(B.card:ℝ)):=by
      have H:=mul_le_mul_of_nonneg_right hIc (by positivity : 0 ≤ τ*(B.card:ℝ))
      convert H using 1 <;> ring
    _ = ∑_z∈I,τ*(B.card:ℝ):=by simp [nsmul_eq_mul]
    _  ≤  _:=Finset.sum_le_sum hM

end
end R532
