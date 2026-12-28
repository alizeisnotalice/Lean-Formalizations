module
public import DensityHalesJewett.Final
public import DensityHalesJewett.Extremal
public import DensityHalesJewett.PartitionConstruction

@[expose] public section
namespace DensityHalesJewett
open Combinatorics
open scoped BigOperators
noncomputable local instance completionDecEq {X : Type*} : DecidableEq X := Classical.decEq X
set_option maxHeartbeats 600000

/-- Reindex both the variable positions and the coordinates of a subspace. -/
def reindexSpace (e : I ≃ J) (f : η ≃ ζ) (W : Subspace η α I) : Subspace ζ α J where
  idxFun j := (W.idxFun (e.symm j)).map id f
  proper z := by
    obtain ⟨i,hi⟩ := W.proper (f.symm z)
    exact ⟨e i, by simp [hi]⟩

@[simp] theorem reindexSpace_apply (e : I ≃ J) (f : η ≃ ζ) (W : Subspace η α I)
    (u : Word α ζ) (i : I) :
    reindexSpace e f W u (e i) = W (fun v => u (f v)) i := by
  simp only [Subspace.coe_apply, reindexSpace, Equiv.symm_apply_apply]
  cases W.idxFun i <;> rfl

def reindexLine (e : I ≃ J) (L : Line α I) : Line α J where
  idxFun j := L.idxFun (e.symm j)
  proper := by
    obtain ⟨i,hi⟩ := L.proper
    exact ⟨e i, by simpa using hi⟩

@[simp] theorem reindexLine_apply (e : I ≃ J) (L : Line α I) (a : α) (j : J) :
    reindexLine e L a j = L a (e.symm j) := rfl

theorem subspaceFree_reindex (e : I ≃ J) (f : η ≃ ζ) {A : Set (Word α J)}
    (hA : SubspaceFree ζ A) : SubspaceFree η {w : Word α I | (e.arrowCongr (Equiv.refl α)) w ∈ A} := by
  intro W hW
  apply hA (reindexSpace e f W)
  intro u
  have hh := hW (fun v => u (f v))
  change (e.arrowCongr (Equiv.refl α)) (W (fun v => u (f v))) ∈ A at hh
  convert hh using 1
  funext j
  have h := reindexSpace_apply e f W u (e.symm j)
  simpa using h

/-- Transport a uniform density bound to equivalent coordinate/direction types. -/
theorem subspace_bound_reindex {α I J η ζ : Type*} [Fintype α] [Fintype I] [Fintype J]
    (e : I ≃ J) (f : η ≃ ζ) {ε : ℝ}
    (h : ∀ A : Set (Word α I), SubspaceFree η A → density A ≤ ε)
    (B : Set (Word α J)) (hB : SubspaceFree ζ B) : density B ≤ ε := by
  let g := e.arrowCongr (Equiv.refl α)
  let A : Set (Word α I) := {w | g w ∈ B}
  have hh := h A (subspaceFree_reindex e f hB)
  have he : density A = density B := mean_equiv g (fun w => indicator (w ∈ B))
  rwa [he] at hh

end DensityHalesJewett
