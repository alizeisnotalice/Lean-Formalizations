module
public import DensityHalesJewett.Reindex

@[expose] public section
namespace DensityHalesJewett
open Combinatorics
open scoped BigOperators
noncomputable local instance completion2DecEq {X : Type*} : DecidableEq X := Classical.decEq X
set_option maxHeartbeats 600000

theorem density_fintype_irrel {X : Type*} (i j : Fintype X) (A : Set X) :
    @density X i A = @density X j A := by
  have h : i = j := Subsingleton.elim _ _
  subst j
  rfl

/-- A zero-dimensional subspace consists of an arbitrary single point. -/
theorem subspaceFree_zero_empty {α I : Type*} (A : Set (Word α I))
    (hA : SubspaceFree (Fin 0) A) : A = ∅ := by
  ext w
  constructor
  · intro hw
    let W : Subspace (Fin 0) α I := ⟨fun i => Sum.inl (w i), fun e => Fin.elim0 e⟩
    exact (hA W (fun u => by
      have hh : W u = w := by funext i; rfl
      rwa [hh])).elim
  · simp

/-- The recurrence after coordinate and direction reindexing. -/
theorem multidim_reindexed {α I J K η ζ : Type} [Fintype α] [Nonempty α]
    [Fintype I] [Fintype J] [Fintype K] (e : I ⊕ J ≃ K) (f : Unit ⊕ η ≃ ζ)
    {a b : ℝ} (ha : 0 ≤ a)
    (hline : ∀ B : Set (Word α I), LineFree B → density B ≤ a)
    (hspace : ∀ B : Set (Word α J), SubspaceFree η B → density B ≤ b) :
    ∀ B : Set (Word α K), SubspaceFree ζ B →
      density B ≤ a + (Fintype.card (Line α I) : ℝ) / Fintype.card (Word α I) * b := by
  apply subspace_bound_reindex e f
  intro B hB
  have hh := multidimensional_step (η := η) (a := a) (b := b) hB ha hline hspace
  refine le_trans ?_ hh
  exact (density_fintype_irrel _ _ B).le

/-- Observation 2.1: discharge the smaller-alphabet multidimensional
density hypothesis from the vanishing one-dimensional extremal infimum. -/
theorem smallSubspaces_of_inf_zero (α : Type) [Fintype α] [Nonempty α]
    (hzero : extremalInf α = 0) : SmallSubspaces α := by
  classical
  intro d
  induction d with
  | zero =>
    intro ε hε
    refine ⟨0, ?_⟩
    intro S hS
    rw [subspaceFree_zero_empty S hS]
    simp [density,prob,indicator]
    exact hε.le
  | succ d ih =>
    intro ε hε
    obtain ⟨s,hs⟩ := exists_near_inf α (show 0 < ε/2 by linarith)
    rw [hzero,zero_add] at hs
    let I := Fin (s+1)
    let l : ℝ := (Fintype.card (Line α I) : ℝ) / Fintype.card (Word α I)
    have hl : 0 ≤ l := by dsimp [l]; positivity
    have hδ : 0 < ε / (2*(l+1)) := by positivity
    obtain ⟨t,ht⟩ := ih (ε / (2*(l+1))) hδ
    let J := Fin t
    have hline (B : Set (Word α I)) (hB : LineFree B) : density B ≤ ε/2 :=
      by
        have hh := (density_le_extremal (α := α) (ι := I) hB).trans hs.le
        convert hh using 1
        congr 1
        apply Subsingleton.elim
    have hspace (B : Set (Word α J)) (hB : SubspaceFree (Fin d) B) :
        density B ≤ ε / (2*(l+1)) := ht B hB
    let K := Fin (Fintype.card I + Fintype.card J)
    let e : I ⊕ J ≃ K := Fintype.equivOfCardEq (by simp [K])
    let f : Unit ⊕ Fin d ≃ Fin (d+1) := Fintype.equivOfCardEq (by simp [Nat.add_comm])
    have h₀ := multidim_reindexed (α := α) e f (a := ε/2) (b := ε/(2*(l+1)))
      (show 0 ≤ ε/2 by linarith)
    have h := h₀ (by intro S hS; convert hline S hS using 1; congr 1; apply Subsingleton.elim)
      (by intro S hS; convert hspace S hS using 1; congr 1; apply Subsingleton.elim)
    refine ⟨Fintype.card I + Fintype.card J, ?_⟩
    intro B hB
    have hh := h B hB
    have hbound : ε/2 + l * (ε/(2*(l+1))) ≤ ε := by
      have hd : 0 < 2*(l+1) := by positivity
      have h' : l * (ε/(2*(l+1))) ≤ ε/2 := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hd).mpr
        nlinarith
      linarith
    have hh' := hh.trans (by
      convert hbound using 4; congr 2; apply Subsingleton.elim)
    refine le_trans ?_ hh'
    exact (density_fintype_irrel _ _ B).le

end DensityHalesJewett
