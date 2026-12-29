module
public import R532.ActualCFJLZProjectionRadius

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def projectionBadBank {α:Type*}(F:Finset α)(μ:Measure Plane)(E:α → Set Plane)
    (v:α → ℝ){S r B R:ℝ}(hS:0<S)(hr:0<r)(hR:0 ≤ R)
    (hBound:∀i,∀z∈E i,|z.1| ≤ R∧|z.2| ≤ R):Finset (α×ProjectionLabel):=
  F.biUnion (fun i=> (projectionBadLabels (μ.restrict (E i)) (v i) (B:=B) hS hr hR (E i) (hBound i)).image
    (fun l=>(i,l)))

theorem projectionBadBank_mem {α:Type*}(F:Finset α)(μ:Measure Plane)(E:α → Set Plane)
    (v:α → ℝ){S r B R:ℝ}(hS:0<S)(hr:0<r)(hR:0 ≤ R)
    (hBound:∀i,∀z∈E i,|z.1| ≤ R∧|z.2| ≤ R)(i:α)(l:ProjectionLabel):
    (i,l)∈projectionBadBank F μ E v (B:=B) hS hr hR hBound ↔
      i∈F ∧ ∃z∈E i,B<(μ.restrict (E i)).real (projectionBox (v i) S r z) ∧ projectionLabel (v i) S r z=l :=by
  unfold projectionBadBank
  constructor
  · intro h
    obtain ⟨j,hj,H⟩:=Finset.mem_biUnion.mp h
    obtain ⟨l',hl',he⟩:=Finset.mem_image.mp H
    have hji:j=i:=congrArg Prod.fst he
    have hll:l'=l:=congrArg Prod.snd he
    subst j l'
    exact ⟨hj,(projectionBadLabels_mem _ _ _ _ _ _ _ _).mp hl'⟩
  · rintro ⟨hi,z,hz,hBad,hl⟩
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr
      ⟨l,(projectionBadLabels_mem _ _ _ _ _ _ _ _).mpr ⟨z,hz,hBad,hl⟩,rfl⟩⟩

theorem projectionBadBank_card {α:Type*}(F:Finset α)(μ:Measure Plane)(E:α → Set Plane)
    (v:α → ℝ){S r B R:ℝ}(hS:0<S)(hr:0<r)(hR:0 ≤ R)
    (hBound:∀i,∀z∈E i,|z.1| ≤ R∧|z.2| ≤ R):
    (projectionBadBank F μ E v (B:=B) hS hr hR hBound).card=
      ∑i∈F,(projectionBadLabels (μ.restrict (E i)) (v i) (B:=B) hS hr hR (E i) (hBound i)).card :=by
  unfold projectionBadBank
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro i hi
    exact Finset.card_image_of_injective _ (fun a b h=>congrArg Prod.snd h)
  · intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨b,hb,he⟩:=Finset.mem_image.mp hq
    exact hij (congrArg Prod.fst he).symm

theorem projectionBadBank_mass_budget {α:Type*}(F:Finset α)(μ:Measure Plane)[IsFiniteMeasure μ]
    (E:α → Set Plane)(v:α → ℝ){S r B R V:ℝ}(hS:1 ≤ S)(hr:0<r)(hR:0 ≤ R)(hB:0 ≤ B)
    (hV:∀i∈F,|v i| ≤ V)(m:ℕ)(hm:1+V ≤ m)
    (hBound:∀i,∀z∈E i,|z.1| ≤ R∧|z.2| ≤ R):
    B*((projectionBadBank F μ E v (B:=B) (by linarith:0<S) hr hR hBound).card:ℝ) ≤ 
      ((2*(m:ℝ)+1)^2*5)*(∑i∈F,μ.real (E i)) :=by
  rw [projectionBadBank_card,Nat.cast_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have H:=projectionBadLabels_mass_budget (μ.restrict (E i)) (v i) hS hr hB (hV i hi) hR (E i) (hBound i) m hm
  simpa [Measure.real,Measure.restrict_apply_univ] using H

def projectionPointLabels {α:Type*}(F:Finset α)(μ:Measure Plane)(E:α → Set Plane)
    (v:α → ℝ)(S r B:ℝ)(z:Plane):Finset (α×ProjectionLabel):=
  (projectionBadPairs F μ E v S r B z).image (fun i=>(i,projectionLabel (v i) S r z))

theorem projectionPointLabels_card {α:Type*}(F:Finset α)(μ:Measure Plane)(E:α → Set Plane)
    (v:α → ℝ)(S r B:ℝ)(z:Plane):
    (projectionPointLabels F μ E v S r B z).card=(projectionBadPairs F μ E v S r B z).card:=
  Finset.card_image_of_injective _ (fun i j H=>congrArg Prod.fst H)

theorem projectionPointLabels_subset {α:Type*}(F:Finset α)(μ:Measure Plane)(E:α → Set Plane)
    (v:α → ℝ){S r B R:ℝ}(hS:0<S)(hr:0<r)(hR:0 ≤ R)
    (hBound:∀i,∀z∈E i,|z.1| ≤ R∧|z.2| ≤ R)(z:Plane):
    projectionPointLabels F μ E v S r B z⊆projectionBadBank F μ E v (B:=B) hS hr hR hBound :=by
  intro l hl
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hl
  have HH:=Finset.mem_filter.mp hi
  exact (projectionBadBank_mem F μ E v hS hr hR hBound i _).mpr ⟨HH.1,z,HH.2.1,HH.2.2,rfl⟩

theorem projectionPointLabels_properties {α:Type*}(F:Finset α)(μ:Measure Plane)(E:α → Set Plane)
    (v:α → ℝ)(S r B:ℝ)(z:Plane):
    Set.InjOn Prod.fst (↑(projectionPointLabels F μ E v S r B z):Set (α×ProjectionLabel)) ∧
      ∀l∈projectionPointLabels F μ E v S r B z,
        l.1∈projectionBadPairs F μ E v S r B z ∧ l.2=projectionLabel (v l.1) S r z :=by
  have H:∀l∈projectionPointLabels F μ E v S r B z,
    l.1∈projectionBadPairs F μ E v S r B z ∧ l.2=projectionLabel (v l.1) S r z :=by
    intro l hl
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hl
    exact ⟨hi,rfl⟩
  refine ⟨?_,H⟩
  intro a ha b hb he
  apply Prod.ext he
  rw [(H a ha).2,(H b hb).2,he]

end R532.CFJLZSelection
