module
public import DensityHalesJewett.Tiling
public import Mathlib.Data.Fintype.Powerset

@[expose] public section
namespace DensityHalesJewett
open Combinatorics

/-- A packing of `D` by tiles satisfying a prescribed predicate. -/
def IsPacking {X : Type*} (Tile : Set X → Prop) (D : Set X) (F : Finset (Set X)) : Prop :=
  (∀ T ∈ F, Tile T ∧ T ⊆ D) ∧
  ∀ T ∈ F, ∀ U ∈ F, T ≠ U → Disjoint T U

def uncovered {X : Type*} (D : Set X) (F : Finset (Set X)) : Set X :=
  {x | x ∈ D ∧ ∀ T ∈ F, x ∉ T}

/-- Maximal packing exists and leaves no eligible nonempty tile in the residual.
This is the finite maximality argument used in Lemma 3.3. -/
theorem maximal_packing {X : Type*} [Fintype X] (Tile : Set X → Prop) (D : Set X) :
    ∃ F : Finset (Set X), IsPacking Tile D F ∧
      ∀ T, Tile T → T.Nonempty → ¬ T ⊆ uncovered D F := by
  classical
  let S := Finset.univ.filter (IsPacking Tile D)
  have he : (∅ : Finset (Set X)) ∈ S := by simp [S, IsPacking]
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image S Finset.card ⟨∅, he⟩
  have hgood : IsPacking Tile D F := (Finset.mem_filter.mp hF).2
  refine ⟨F, hgood, ?_⟩
  intro T hT hn hsub
  have hnot : T ∉ F := by
    intro hmem
    obtain ⟨x, hx⟩ := hn
    exact (hsub hx).2 T hmem hx
  have hdis (U : Set X) (hU : U ∈ F) : Disjoint T U := by
    rw [Set.disjoint_left]
    intro x hx
    exact (hsub hx).2 U hU
  have hnew : IsPacking Tile D (insert T F) := by
    constructor
    · intro U hU
      rcases Finset.mem_insert.mp hU with rfl | hU
      · exact ⟨hT, fun x hx => (hsub hx).1⟩
      · exact hgood.1 U hU
    · intro U hU V hV hne
      by_cases hUT : U = T
      · subst U
        have hv : V ∈ F := (Finset.mem_insert.mp hV).resolve_left (Ne.symm hne)
        exact hdis V hv
      · have hu : U ∈ F := (Finset.mem_insert.mp hU).resolve_left hUT
        by_cases hVT : V = T
        · subst V
          exact (hdis U hu).symm
        · have hv : V ∈ F := (Finset.mem_insert.mp hV).resolve_left hVT
          exact hgood.2 U hu V hv hne
  have hmem : insert T F ∈ S := by simp [S, hnew]
  have hh := hmax _ hmem
  rw [Finset.card_insert_of_notMem hnot] at hh
  omega

/-- The maximal residual contains no combinatorial subspace, even for the
one-letter alphabet. The tiles are their actual sets of evaluations. -/
theorem maximal_subspace_packing {α ι η : Type*} [Fintype α] [Nonempty α]
    [Fintype ι] [DecidableEq ι] (D : Set (Word α ι)) :
    ∃ F : Finset (Set (Word α ι)),
      IsPacking (fun T => ∃ W : Subspace η α ι, T = Set.range W) D F ∧
      SubspaceFree η (uncovered D F) := by
  classical
  obtain ⟨F, hF, hmax⟩ := maximal_packing (fun T => ∃ W : Subspace η α ι, T = Set.range W) D
  refine ⟨F, hF, ?_⟩
  intro W hW
  apply hmax (Set.range W) ⟨W, rfl⟩ (Set.range_nonempty W)
  rintro x ⟨u, rfl⟩
  exact hW u

/-- The selected tiles in a section depend only on that section. Removing them
preserves insensitivity in the coordinates outside the processed block. -/
theorem residual_tail_insensitive {α ι κ : Type*} (β : α)
    (D : Set (Word (Option α) (ι ⊕ κ))) (hD : Insensitive β D)
    (chooseTiles : Set (Word (Option α) ι) → Set (Word (Option α) ι))
    (x : Word (Option α) ι) :
    Insensitive β {y : Word (Option α) κ | Sum.elim x y ∈ D ∧
      x ∉ chooseTiles {v | Sum.elim v y ∈ D}} := by
  intro y y' hy
  have hsection : {v : Word (Option α) ι | Sum.elim v y ∈ D} =
      {v : Word (Option α) ι | Sum.elim v y' ∈ D} := by
    ext v
    apply hD
    funext c
    cases c with
    | inl i => rfl
    | inr j => exact congrFun hy j
  change (Sum.elim x y ∈ D ∧ x ∉ chooseTiles {v | Sum.elim v y ∈ D}) ↔
    (Sum.elim x y' ∈ D ∧ x ∉ chooseTiles {v | Sum.elim v y' ∈ D})
  rw [hsection]
  exact and_congr (Set.ext_iff.mp hsection x) Iff.rfl

/-- The two contributions in the recursive block estimate. A pure first
block contributes at most `δ * p`; on all other first blocks the recursive
tail error is at most `e`. -/
theorem block_error_from_sections {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (Pure : X → Prop) (E : X → Y → Prop)
    {δ e : ℝ} (_he : 0 ≤ e)
    (hpure : ∀ y, prob (fun x => E x y ∧ Pure x) ≤ δ * prob Pure)
    (hrest : ∀ x, ¬ Pure x → prob (E x) ≤ e) :
    prob (fun xy : X × Y => E xy.1 xy.2) ≤ prob Pure * δ + (1 - prob Pure) * e := by
  classical
  have hsplit (xy : X × Y) : indicator (E xy.1 xy.2) =
      indicator (E xy.1 xy.2 ∧ Pure xy.1) + indicator (E xy.1 xy.2 ∧ ¬ Pure xy.1) := by
    by_cases h : E xy.1 xy.2 <;> by_cases hp : Pure xy.1 <;> simp [indicator, h, hp]
  have h1 : prob (fun xy : X × Y => E xy.1 xy.2 ∧ Pure xy.1) ≤ δ * prob Pure := by
    have h := mean_mono hpure
    rw [mean_const] at h
    unfold prob at h ⊢
    rw [mean_prod (fun x y => indicator (E x y ∧ Pure x)), mean_comm]
    exact h
  have h2 : prob (fun xy : X × Y => E xy.1 xy.2 ∧ ¬ Pure xy.1) ≤ e * (1 - prob Pure) := by
    have hx (x : X) : prob (fun y => E x y ∧ ¬ Pure x) ≤ e * indicator (¬ Pure x) := by
      by_cases hp : Pure x
      · simp [prob, indicator, hp]
      · simpa [indicator, hp] using hrest x hp
    have h := mean_mono hx
    rw [mean_mul] at h
    have hc : prob (fun x => ¬ Pure x) = 1 - prob Pure := by
      unfold prob
      rw [← mean_const (ι := X) 1, ← mean_sub]
      congr 1
      funext x
      by_cases hh : Pure x <;> simp [indicator, hh]
    change mean (fun x => prob (fun y => E x y ∧ ¬ Pure x)) ≤ e * prob (fun x => ¬ Pure x) at h
    rw [hc] at h
    unfold prob
    rw [mean_prod (fun x y => indicator (E x y ∧ ¬ Pure x))]
    exact h
  have hh : prob (fun xy : X × Y => E xy.1 xy.2) =
      prob (fun xy : X × Y => E xy.1 xy.2 ∧ Pure xy.1) +
      prob (fun xy : X × Y => E xy.1 xy.2 ∧ ¬ Pure xy.1) := by
    unfold prob
    rw [← mean_add]
    congr 1
    funext xy
    exact hsplit xy
  rw [hh]
  nlinarith

end DensityHalesJewett
