module
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import DensityHalesJewett.Packing
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
set_option maxHeartbeats 1000000
namespace DensityHalesJewett
open Combinatorics
noncomputable local instance extremalDecEq {X : Type*} : DecidableEq X := Classical.decEq X

/-- A maximum exists in the finite family of line-free sets. -/
theorem exists_extremal (α ι : Type*) [Fintype α] [Nonempty α] [Fintype ι] :
    ∃ A : Set (Word α ι), LineFree A ∧ ∀ B : Set (Word α ι), LineFree B → density B ≤ density A := by
  classical
  let S := Finset.univ.filter (fun A : Set (Word α ι) => LineFree A)
  have he : (∅ : Set (Word α ι)) ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro L hL
    exact hL (Classical.arbitrary α)
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image S density ⟨∅, he⟩
  exact ⟨A, (Finset.mem_filter.mp hA).2, fun B hB => hmax B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)⟩

noncomputable def extremalSet (α ι : Type*) [Fintype α] [Nonempty α] [Fintype ι] : Set (Word α ι) :=
  Classical.choose (exists_extremal α ι)

noncomputable def extremal (α ι : Type*) [Fintype α] [Nonempty α] [Fintype ι] : ℝ :=
  density (extremalSet α ι)

theorem extremalSet_free (α ι : Type*) [Fintype α] [Nonempty α] [Fintype ι] :
    LineFree (extremalSet α ι) := (Classical.choose_spec (exists_extremal α ι)).1

theorem density_le_extremal {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    {B : Set (Word α ι)} (hB : LineFree B) : density B ≤ extremal α ι :=
  (Classical.choose_spec (exists_extremal α ι)).2 B hB

theorem extremal_nonneg (α ι : Type*) [Fintype α] [Nonempty α] [Fintype ι] :
    0 ≤ extremal α ι := prob_nonneg _

theorem extremal_le_one (α ι : Type*) [Fintype α] [Nonempty α] [Fintype ι] :
    extremal α ι ≤ 1 := prob_le_one _

/-- Reindexing coordinates transports a line-free set. -/
theorem extremal_equiv_le {α I J : Type*} [Fintype α] [Nonempty α] [Fintype I] [Fintype J]
    (e : I ≃ J) : extremal α I ≤ extremal α J := by
  let A := extremalSet α I
  let f : Word α J ≃ Word α I := e.arrowCongr (Equiv.refl α) |>.symm
  let B : Set (Word α J) := {w | f w ∈ A}
  have hb : LineFree B := by
    intro L hL
    let V : Line α I := {
      idxFun := fun i => L.idxFun (e i)
      proper := by
        obtain ⟨j, hj⟩ := L.proper
        exact ⟨e.symm j, by simpa using hj⟩ }
    apply extremalSet_free α I V
    intro a
    exact hL a
  have he : density B = density A := by
    unfold density prob
    exact mean_equiv f (fun w => indicator (w ∈ A))
  change density A ≤ extremal α J
  rw [← he]
  exact density_le_extremal hb

/-- Reindexing the coordinates does not change the extremal density. -/
theorem extremal_equiv {α ι κ : Type*} [Fintype α] [Nonempty α] [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) : extremal α ι = extremal α κ :=
  le_antisymm (extremal_equiv_le e) (extremal_equiv_le e.symm)

/-- Adding coordinates cannot increase the maximum line-free density. -/
theorem extremal_sum_le (α ι κ : Type*) [Fintype α] [Nonempty α] [Fintype ι] [Fintype κ] :
    extremal α (ι ⊕ κ) ≤ extremal α ι := by
  unfold extremal
  let A := extremalSet α (ι ⊕ κ)
  calc
    _ = mean (fun y : Word α κ => density {x : Word α ι | Sum.elim x y ∈ A}) := by
      convert density_sections A using 1
      congr 1
      try apply Subsingleton.elim
    _ ≤ mean (fun _ : Word α κ => density (extremalSet α ι)) :=
      mean_mono fun y => density_le_extremal (left_section_lineFree (extremalSet_free α _) y)
    _ = _ := mean_const _

/-- The limiting extremal density is the infimum of all positive dimensions.
The proof only needs this infimum, not a limit theorem. -/
noncomputable def extremalInf (α : Type*) [Fintype α] [Nonempty α] : ℝ :=
  ⨅ n : ℕ, extremal α (Fin (n+1))

theorem extremalInf_bdd (α : Type*) [Fintype α] [Nonempty α] :
    BddBelow (Set.range fun n : ℕ => extremal α (Fin (n+1))) :=
  ⟨0, by rintro x ⟨n, rfl⟩; exact extremal_nonneg _ _⟩

theorem inf_le_extremal (α : Type*) [Fintype α] [Nonempty α] (n : ℕ) :
    extremalInf α ≤ extremal α (Fin (n+1)) := ciInf_le (extremalInf_bdd α) n

theorem exists_near_inf (α : Type*) [Fintype α] [Nonempty α] {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, extremal α (Fin (n+1)) < extremalInf α + ε := by
  by_contra! h
  have he : extremalInf α + ε ≤ extremalInf α := le_ciInf h
  linarith

/-- The infimum bounds every nonempty finite coordinate type. -/
theorem inf_le_extremal_type (α ι : Type*) [Fintype α] [Nonempty α]
    [Fintype ι] [Nonempty ι] : extremalInf α ≤ extremal α ι := by
  have hn : 0 < Fintype.card ι := Fintype.card_pos
  obtain ⟨n, hn'⟩ : ∃ n : ℕ, Fintype.card ι = n+1 := ⟨Fintype.card ι - 1, by omega⟩
  calc
    extremalInf α ≤ extremal α (Fin (n+1)) := inf_le_extremal α n
    _ = extremal α (Fin (Fintype.card ι)) := by rw [hn']
    _ = extremal α ι := (extremal_equiv (Fintype.equivFin ι)).symm


/-- Observation 2.2, at a fixed sufficiently near-extremal dimension. -/
theorem uniform_sections_at {α I J : Type*} [Fintype α] [Nonempty α]
    [Fintype I] [Fintype J] [Nonempty J] {ε : ℝ}
    (hc : extremal α J ≤ extremalInf α + ε / Fintype.card (Word α I)) :
    ∃ B : Word α J → Set (Word α I), (∀ y, LineFree (B y)) ∧
      ∀ x, extremalInf α - ε ≤ prob (fun y => x ∈ B y) := by
  let A := extremalSet α (I ⊕ J)
  have hfree : LineFree A := extremalSet_free α _
  have hInf : extremalInf α ≤ density A := by
    have hh := inf_le_extremal_type α (I ⊕ J)
    unfold extremal at hh
    convert hh using 1
    congr 1
    apply Subsingleton.elim
  have hcap (B : Set (Word α J)) (hB : LineFree B) : density B ≤ extremal α J :=
    density_le_extremal hB
  apply nearly_uniform_sections hfree hInf hcap
  exact hc

/-- Observation 2.2: an actual finite uniform random line-free set whose
one-word probabilities are at least the extremal infimum minus epsilon. -/
theorem uniform_sections_exists (α I : Type*) [Fintype α] [Nonempty α]
    [Fintype I] {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ B : Word α (Fin (n+1)) → Set (Word α I),
      (∀ y, LineFree (B y)) ∧ ∀ x, extremalInf α - ε ≤ prob (fun y => x ∈ B y) := by
  have hn : 0 < (Fintype.card (Word α I) : ℝ) := by positivity
  obtain ⟨n,hclose⟩ := exists_near_inf α (div_pos hε hn)
  refine ⟨n, ?_⟩
  have h := uniform_sections_at (α := α) (I := I) (J := Fin (n+1)) hclose.le
  obtain ⟨B,hB,hp⟩ := h
  refine ⟨B,hB,?_⟩
  intro x
  convert hp x using 1
  congr 1
  apply Subsingleton.elim

end DensityHalesJewett
