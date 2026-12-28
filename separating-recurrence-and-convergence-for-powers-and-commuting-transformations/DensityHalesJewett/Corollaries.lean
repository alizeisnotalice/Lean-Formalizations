module
public import DensityHalesJewett.Main

@[expose] public section
namespace DensityHalesJewett
open Combinatorics
noncomputable local instance corollaryDecEq {X : Type*} : DecidableEq X := Classical.decEq X
set_option maxHeartbeats 600000

/-- Adding unused coordinates preserves every upper bound for
subspace-free sets, by averaging fixed-tail sections. -/
theorem subspace_bound_sum {α I J η : Type} [Fintype α] [Nonempty α]
    [Fintype I] [Fintype J] {ε : ℝ}
    (hsmall : ∀ S : Set (Word α I), SubspaceFree η S → density S ≤ ε)
    (B : Set (Word α (I ⊕ J))) (hB : SubspaceFree η B) : density B ≤ ε := by
  have hsection (y : Word α J) : SubspaceFree η {x : Word α I | Sum.elim x y ∈ B} := by
    intro W hW
    apply hB (fixRight W y)
    intro u
    rw [fixRight_apply]
    exact hW u
  have hm := mean_mono (fun y : Word α J => hsmall _ (hsection y))
  rw [mean_const] at hm
  have he := density_sections B
  refine le_trans ?_ (he.le.trans hm)
  exact (density_fintype_irrel _ _ B).le

/-- The uniform 'all sufficiently large dimensions' version of Observation 2.1. -/
theorem subspace_bound_eventual {α : Type} [Fintype α] [Nonempty α]
    (hs : SmallSubspaces α) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, ∀ (J : Type) [Fintype J], t ≤ Fintype.card J →
      ∀ B : Set (Word α J), SubspaceFree (Fin d) B → density B ≤ ε := by
  obtain ⟨t,ht⟩ := hs d ε hε
  refine ⟨t,?_⟩
  intro J inst hJ B hB
  let I := Fin t
  let K := Fin (Fintype.card J - t)
  let e : I ⊕ K ≃ J := Fintype.equivOfCardEq (by simp [I,K]; omega)
  apply subspace_bound_reindex e (Equiv.refl (Fin d)) _ B hB
  intro S hS
  have hh := subspace_bound_sum (I := I) (J := K) (η := Fin d) (ε := ε)
    (by intro A hA; refine le_trans ?_ (ht A hA); exact (density_fintype_irrel _ _ A).le) S hS
  refine le_trans ?_ hh
  exact (density_fintype_irrel _ _ S).le

theorem multidimensional_densityHalesJewett {α : Type} [Fintype α] [Nonempty α]
    (d : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Set (Word α (Fin n)),
      δ ≤ density A → ∃ W : Subspace (Fin d) α (Fin n), ∀ u, W u ∈ A := by
  obtain ⟨N,hN⟩ := subspace_bound_eventual (smallSubspaces_of_inf_zero α (extremalInf_zero α))
    d (show 0 < δ/2 by linarith)
  refine ⟨N,?_⟩
  intro n hn A hA
  by_contra! h
  have hfree : SubspaceFree (Fin d) A := by
    intro W hW
    obtain ⟨u,hu⟩ := h W
    exact hu (hW u)
  have hh := hN (Fin n) (by simpa using hn) A hfree
  have hd : density A ≤ δ/2 := by
    refine le_trans ?_ hh
    exact (density_fintype_irrel _ _ A).le
  linarith

/-- Cardinality-density form of the main result, for an actual finite set
of words. This is equivalent to the uniform probability formulation. -/
theorem densityHalesJewett_finset (α : Type*) [Fintype α] [Nonempty α]
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset (Word α (Fin n)),
      δ ≤ (A.card : ℝ) / Fintype.card (Word α (Fin n)) →
      ∃ L : Line α (Fin n), ∀ a, L a ∈ A := by
  obtain ⟨N,hN⟩ := densityHalesJewett α δ hδ
  refine ⟨N,?_⟩
  intro n hn A hA
  have h : δ ≤ density (↑A : Set (Word α (Fin n))) := by
    change δ ≤ prob (fun w : Word α (Fin n) => w ∈ A)
    rw [prob_eq_card]
    simpa using hA
  apply hN n hn (↑A : Set (Word α (Fin n)))
  refine h.trans ?_
  exact (density_fintype_irrel _ _ _).le

end DensityHalesJewett
