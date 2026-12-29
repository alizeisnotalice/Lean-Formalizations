module
public import R532.ActualOS23AncestorStep
public import R532.OS23.RegularLocal

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open R532.OS23
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem os23_delta_rwScale (n:ℕ):delta n=rwScale 2 n:=by
  unfold delta rwScale
  simp

theorem os23_parent_rwParent (n:ℕ)(p:GridPoint):coarseLabel n p=rwParent (2^n) p:=by
  unfold coarseLabel rwParent gridBase
  push_cast; rfl

theorem os23_regular_rwAD {P:Finset GridPoint}{n:ℕ}{t K:ℝ}:
    regularCover n t K P ↔ rwADRegularParent P n t K:=by
  have he:∀j k:ℕ,j ≤ k → rwScale 2 j/rwScale 2 k=(delta (k-j))⁻¹:=by
    intro j k hj
    rw [←os23_delta_rwScale,←os23_delta_rwScale,show k=j+(k-j) by omega,delta_add]
    field_simp [(delta_pos j).ne',(delta_pos (k-j)).ne']
    rw [show j+(k-j)-j=k-j by omega]
  have hf:∀n:ℕ,coarseLabel n=rwParent (2^n):=fun n=>funext (os23_parent_rwParent n)
  constructor <;> intro h j hj k hk hjk q <;> 
    simpa only [regularCover,rwADRegularParent,pointFiber,hf,he j k hjk,
      Real.inv_rpow (delta_pos _).le,Real.rpow_neg (delta_pos _).le] using h j hj k hk hjk q

def os23RichPoints (m:ℕ)(P:Finset GridPoint)(b:ℝ):Finset GridPoint:=
    P.filter fun p=>b≤((pointFiber m P (coarseLabel m p)).card:ℝ)

theorem os23_rich_fibre (m:ℕ)(P:Finset GridPoint)(b:ℝ)(q:GridPoint)
    (hq:q∈(os23RichPoints m P b).image (coarseLabel m)):
    pointFiber m (os23RichPoints m P b) q=pointFiber m P q ∧
      b≤((pointFiber m P q).card:ℝ):=by
  obtain ⟨p,hp,hpq⟩:=Finset.mem_image.mp hq
  have hH: b≤((pointFiber m P q).card:ℝ):=by
    have hh: b≤((pointFiber m P (coarseLabel m p)).card:ℝ):=(Finset.mem_filter.mp hp).2
    rwa [hpq] at hh
  refine ⟨?_,hH⟩
  ext x
  unfold pointFiber os23RichPoints
  simp only [Finset.mem_filter]
  constructor
  · exact fun h=>⟨h.1.1,h.2⟩
  · intro h
    refine ⟨⟨h.1,?_⟩,h.2⟩
    rw [h.2]
    exact hH

/-- Discarding all small fine fibres costs at most half the actual points. -/
theorem os23_rich_points_mass (m:ℕ)(P:Finset GridPoint)(hP:P.Nonempty):
    let b:ℝ:=(P.card:ℝ)/(2*((P.image (coarseLabel m)).card:ℝ))
    (P.card:ℝ)≤2*((os23RichPoints m P b).card:ℝ):=by
  intro b
  let Q:=P.image (coarseLabel m)
  let S:=os23RichPoints m P b
  have hQ:0<(Q.card:ℝ):=by exact_mod_cast (hP.image _).card_pos
  have hMap:∀p∈P\S,coarseLabel m p∈Q:=fun p hp=>Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp hp).1
  have hLoss:((P\S).card:ℝ)≤Q.card*b:=by
    rw [Finset.card_eq_sum_card_fiberwise hMap,Nat.cast_sum]
    calc
      _ ≤ ∑_q∈Q,b:=by
        apply Finset.sum_le_sum
        intro q hq
        by_cases he:((P\S).filter fun p=>coarseLabel m p=q).Nonempty
        · obtain ⟨p,hp⟩:=he
          have hpS:¬p∈S:=(Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2
          have hpP:p∈P:=(Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
          have hpq:coarseLabel m p=q:=(Finset.mem_filter.mp hp).2
          have hlt:((pointFiber m P q).card:ℝ)<b:=by
            by_contra h
            apply hpS
            exact Finset.mem_filter.mpr ⟨hpP,by rw [hpq]; exact le_of_not_gt h⟩
          exact (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.sdiff_subset)) : (_:ℝ)≤(pointFiber m P q).card).trans hlt.le
        · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty,Nat.cast_zero]
          dsimp [b];positivity
      _ = _:=by simp
  have hEq:(Q.card:ℝ)*b=P.card/2:=by dsimp [b,Q];field_simp
  rw [hEq] at hLoss
  have hd: (P\S).card=P.card-S.card:=Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  have hSS:S⊆P:=Finset.filter_subset _ _
  rw [hd,Nat.cast_sub (Finset.card_le_card hSS)] at hLoss
  change (P.card:ℝ)≤2*(S.card:ℝ)
  linarith

end
end R532.OS29
