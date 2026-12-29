module
public import R532.ActualRWTubeletFineCount

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem rwParentMass_nonnegative (P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(hv:∀p∈P,0≤v p)(W:ℕ)(q:ℤ×ℤ):
    0≤rwWeightedParentMass P v W q:=
  Finset.sum_nonneg (fun p hp=>hv p (Finset.mem_filter.mp hp).1)

theorem rwParentMass_compose {S V:ℕ}(hS:0<S)(hV:0<V)(P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(q:ℤ×ℤ):
    rwWeightedParentMass (P.image (rwParent S)) (rwWeightedParentMass P v S) V q=
      rwWeightedParentMass P v (S*V) q:=by
  let F:=P.filter (fun p=>rwParent (S*V) p=q)
  let A:=(P.image (rwParent S)).filter (fun p=>rwParent V p=q)
  have hMap:∀p∈F,rwParent S p∈A:=by
    intro p hp
    obtain ⟨hpP,hpq⟩:=Finset.mem_filter.mp hp
    rw [←rwParent_compose hS hV] at hpq
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpP,hpq⟩
  change (∑a∈A,rwWeightedParentMass P v S a)=∑p∈F,v p
  rw [←Finset.sum_fiberwise_of_maps_to hMap]
  apply Finset.sum_congr rfl
  intro a ha
  have he:F.filter (fun p=>rwParent S p=a)=P.filter (fun p=>rwParent S p=a):=by
    ext p
    simp only [F,Finset.mem_filter]
    constructor
    · intro h;exact ⟨h.1.1,h.2⟩
    · intro h
      exact ⟨⟨h.1,by rw [←rwParent_compose hS hV,h.2];exact (Finset.mem_filter.mp ha).2⟩,h.2⟩
  rw [he]
  rfl

theorem rwFourCoarseMass_pushforward {δ:ℝ}{S V:ℕ}(hS:0<S)(hV:0<V)
    (P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(t q:ℤ×ℤ):
    rwFourCoarseMass (P.image (rwParent S)) (rwWeightedParentMass P v S) ((S:ℝ)*δ) V (rwParent S t) q=
      ∑p∈P.filter (fun p=>rwParent (S*V) p=q∧
        rwFourIncidence ((S:ℝ)*δ) (rwParent S p) (rwParent S t)),v p:=by
  let A:=(P.image (rwParent S)).filter (fun p=>rwParent V p=q∧rwFourIncidence ((S:ℝ)*δ) p (rwParent S t))
  let F:=P.filter (fun p=>rwParent (S*V) p=q∧rwFourIncidence ((S:ℝ)*δ) (rwParent S p) (rwParent S t))
  have hMap:∀p∈F,rwParent S p∈A:=by
    intro p hp
    obtain ⟨hpP,hpq,hpt⟩:=Finset.mem_filter.mp hp
    rw [←rwParent_compose hS hV] at hpq
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpP,hpq,hpt⟩
  change (∑a∈A,rwWeightedParentMass P v S a)=∑p∈F,v p
  rw [←Finset.sum_fiberwise_of_maps_to hMap]
  apply Finset.sum_congr rfl
  intro a ha
  have he:F.filter (fun p=>rwParent S p=a)=P.filter (fun p=>rwParent S p=a):=by
    ext p
    simp only [F,Finset.mem_filter]
    constructor
    · intro h;exact ⟨h.1.1,h.2⟩
    · intro h
      obtain ⟨haP,haQ,haT⟩:=Finset.mem_filter.mp ha
      exact ⟨⟨h.1,by rw [←rwParent_compose hS hV,h.2];exact haQ,
        by rw [h.2];exact haT⟩,h.2⟩
  rw [he]
  rfl

theorem rwCoarsened_spaced {δ Δ:ℝ}{S V:ℕ}(hS:0<S)(hV:0<V)
    (P:Finset (ℤ×ℤ))(hSep:rwCoarseSeparated P Δ (S*V)):
    rwCoarseSeparated (P.image (rwParent S)) Δ V:=by
  have he: (P.image (rwParent S)).image (rwParent V)=P.image (rwParent (S*V)):=by
    rw [Finset.image_image]
    exact Finset.image_congr (fun _ _=>rwParent_compose hS hV _)
  unfold rwCoarseSeparated at *
  rw [he]
  exact hSep

end
end R532
