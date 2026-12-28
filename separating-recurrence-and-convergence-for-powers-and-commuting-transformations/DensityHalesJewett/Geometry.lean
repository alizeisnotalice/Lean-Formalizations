module
public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Data.Set.Function

@[expose] public section
/-! Geometry of the short density Hales–Jewett proof. We use mathlib's
`Combinatorics.Line` and `Combinatorics.Subspace`, not its Ramsey results.
The added letter is `none : Option α`. Coordinate types may be arbitrary. -/

namespace DensityHalesJewett
open Combinatorics

abbrev Word (α ι : Type*) := ι → α

def LineFree (A : Set (Word α ι)) : Prop :=
  ∀ L : Line α ι, ¬ ∀ a, L a ∈ A

/-- The letter identification fixing the old alphabet (the manuscript map φₐ on letters). -/
def collapse (a : Option α) (x : Option α) : Option α := x.or a

def collapseWord (a : Option α) (x : Word (Option α) ι) : Word (Option α) ι :=
  fun i => collapse a (x i)

@[simp] theorem collapse_none (x : Option α) : collapse none x = x := by
  cases x <;> rfl

@[simp] theorem collapse_some (a : Option α) (x : α) : collapse a (some x) = some x := rfl

@[simp] theorem collapse_at_none (a : Option α) : collapse a none = a := rfl

@[simp] theorem collapse_id (a : Option α) (x : Option α) :
    collapse a (collapse a x) = collapse a x := by
  cases x <;> cases a <;> rfl

@[simp] theorem collapseWord_none (x : Word (Option α) ι) : collapseWord none x = x := by
  funext i; exact collapse_none (x i)

/-- Definition 3.1: (α, β)-insensitive sets, abbreviated β-insensitive. -/
def Insensitive (β : α) (D : Set (Word (Option α) ι)) : Prop :=
  ∀ x y, collapseWord (some β) x = collapseWord (some β) y → (x ∈ D ↔ y ∈ D)

theorem insensitive_preimage (β : α) (f : Word (Option α) ι → γ) (B : Set γ) :
    Insensitive β {x | f (collapseWord (some β) x) ∈ B} := by
  intro x y h
  change f (collapseWord (some β) x) ∈ B ↔ f (collapseWord (some β) y) ∈ B
  rw [h]

theorem insensitive_compl {β : α} {D : Set (Word (Option α) ι)} (h : Insensitive β D) :
    Insensitive β Dᶜ := by
  intro x y he
  exact not_congr (h x y he)

/-- Substitution into a variable word preserves line geometry. -/
def composeLine (W : Subspace η α ι) (L : Line α η) : Line α ι where
  idxFun i := (W.idxFun i).elim some L.idxFun
  proper := by
    obtain ⟨e, he⟩ := L.proper
    obtain ⟨i, hi⟩ := W.proper e
    exact ⟨i, by simp [hi, he]⟩

@[simp] theorem composeLine_apply (W : Subspace η α ι) (L : Line α η) (a : α) :
    composeLine W L a = W (L a) := by
  funext i
  cases h : W.idxFun i <;> simp [composeLine, h, Subspace.coe_apply]

/-- Composition of variable words. -/
def composeSpace (V : Subspace η α ι) (W : Subspace ζ α η) : Subspace ζ α ι where
  idxFun i := (V.idxFun i).elim Sum.inl W.idxFun
  proper e := by
    obtain ⟨j, hj⟩ := W.proper e
    obtain ⟨i, hi⟩ := V.proper j
    exact ⟨i, by simp [hi, hj]⟩

@[simp] theorem composeSpace_apply (V : Subspace η α ι) (W : Subspace ζ α η) (x : Word α ζ) :
    composeSpace V W x = V (W x) := by
  funext i
  cases h : V.idxFun i <;> simp [composeSpace, h, Subspace.coe_apply]

theorem subspace_injective (W : Subspace η α ι) : Function.Injective W := by
  intro u v h
  funext e
  obtain ⟨i, hi⟩ := W.proper e
  have hh := congrFun h i
  simpa [Subspace.coe_apply, hi] using hh

theorem lineFree_pullback (W : Subspace η α ι) {B : Set (Word α ι)} (h : LineFree B) :
    LineFree {x | W x ∈ B} := by
  intro L hl
  apply h (composeLine W L)
  intro a
  simpa using hl a

/-- Restricting an insensitive set to a subspace preserves insensitivity. -/
theorem insensitive_pullback (W : Subspace η (Option α) ι) {β : α}
    {D : Set (Word (Option α) ι)} (h : Insensitive β D) :
    Insensitive β {x | W x ∈ D} := by
  intro x y hxy
  apply h (W x) (W y)
  funext i
  cases hi : W.idxFun i with
  | inl a => simp [collapseWord, Subspace.coe_apply, hi]
  | inr e => simpa [collapseWord, Subspace.coe_apply, hi] using congrFun hxy e

/-- Extend an old-alphabet subspace to the enlarged alphabet. -/
def liftSpace (W : Subspace η α ι) : Subspace η (Option α) ι where
  idxFun i := (W.idxFun i).map some id
  proper e := by
    obtain ⟨i, hi⟩ := W.proper e
    exact ⟨i, by simp [hi]⟩

/-- The quotient of a lifted tile is the original tile. -/
theorem collapse_liftSpace (β : α) (W : Subspace η α ι) (u : Word (Option α) η) :
    collapseWord (some β) (liftSpace W u) = fun i => some (W (fun e => (u e).getD β) i) := by
  funext i
  cases h : W.idxFun i <;>
    simp [collapseWord, liftSpace, Subspace.coe_apply, h, collapse]

/-- A line's old letters form the expected embedded points after extension. -/
@[simp] theorem liftLine_apply (L : Line α ι) (a : α) :
    L.map some (some a) = fun i => some (L a i) := by
  exact L.map_apply some a

/-- A fixed word concatenated to a subspace is a subspace. -/
def fixLeft (v : Word α ι) (W : Subspace η α κ) : Subspace η α (ι ⊕ κ) where
  idxFun := Sum.elim (fun i => Sum.inl (v i)) W.idxFun
  proper e := by
    obtain ⟨i, hi⟩ := W.proper e
    exact ⟨Sum.inr i, hi⟩

@[simp] theorem fixLeft_apply (v : Word α ι) (W : Subspace η α κ) (u : Word α η) :
    fixLeft v W u = Sum.elim v (W u) := by
  funext i
  cases i <;> rfl

/-- The block substitution from Section 4, with a retained coordinate for
 each input letter. -/
def expand (X : ι → Word (Option α) κ) (u : Word (Option α) ι) :
    Word (Option α) (ι ⊕ (ι × κ)) :=
  Sum.elim u (fun ij => collapse (u ij.1) (X ij.1 ij.2))

/-- The extension of a lifted tile lies in an insensitive set if the original
 old-alphabet tile does. -/
theorem liftSpace_subset {β : α} {D : Set (Word (Option α) ι)} (hD : Insensitive β D)
    (W : Subspace η α ι) (hW : ∀ u, (fun i => some (W u i)) ∈ D)
    (u : Word (Option α) η) : liftSpace W u ∈ D := by
  let v : Word α η := fun e => (u e).getD β
  have h : collapseWord (some β) (liftSpace W u) = fun i => some (W v i) :=
    collapse_liftSpace β W u
  have hh : collapseWord (some β) (fun i => some (W v i)) = fun i => some (W v i) := rfl
  exact (hD _ _ (h.trans hh.symm)).2 (hW v)

/-- Disjoint old-alphabet tiles lift to disjoint large-alphabet tiles. -/
theorem liftSpace_disjoint (β : α) (W V : Subspace η α ι)
    (h : ∀ u v, W u ≠ V v) (u v : Word (Option α) η) :
    liftSpace W u ≠ liftSpace V v := by
  intro he
  have hc := congrArg (collapseWord (some β)) he
  rw [collapse_liftSpace, collapse_liftSpace] at hc
  apply h (fun e => (u e).getD β) (fun e => (v e).getD β)
  funext i
  exact Option.some.inj (congrFun hc i)

/-- Concatenation of a line and a subspace, with disjoint variable sets. -/
def productLineSpace (L : Line α ι) (W : Subspace η α κ) : Subspace (Unit ⊕ η) α (ι ⊕ κ) where
  idxFun := Sum.elim (fun i => (L.idxFun i).elim (Sum.inr (Sum.inl ())) Sum.inl)
    (fun j => (W.idxFun j).map id Sum.inr)
  proper e := by
    cases e with
    | inl a =>
      obtain ⟨i, hi⟩ := L.proper
      cases a
      exact ⟨Sum.inl i, by simp [hi]⟩
    | inr e =>
      obtain ⟨j, hj⟩ := W.proper e
      exact ⟨Sum.inr j, by simp [hj]⟩

@[simp] theorem productLineSpace_apply (L : Line α ι) (W : Subspace η α κ)
    (u : Unit ⊕ η → α) : productLineSpace L W u =
      Sum.elim (L (u (Sum.inl ()))) (W (fun e => u (Sum.inr e))) := by
  funext c
  cases c with
  | inl i => cases h : L.idxFun i <;> simp [productLineSpace, Subspace.coe_apply, h]
  | inr j => cases h : W.idxFun j <;> simp [productLineSpace, Subspace.coe_apply, h]

end DensityHalesJewett
