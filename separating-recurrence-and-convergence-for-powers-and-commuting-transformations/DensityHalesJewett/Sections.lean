module
public import DensityHalesJewett.Geometry
public import DensityHalesJewett.Averaging
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Prod

@[expose] public section
namespace DensityHalesJewett
open Combinatorics
open scoped BigOperators
noncomputable local instance {X : Type*} : DecidableEq X := Classical.decEq X

noncomputable instance lineFintype {α ι : Type*} [Fintype α] [Fintype ι] : Fintype (Line α ι) :=
  Fintype.ofInjective Line.idxFun (by intro a b h; exact Line.ext h)

noncomputable def density {X : Type*} [Fintype X] (A : Set X) : ℝ := prob (· ∈ A)

def SubspaceFree (η : Type*) (A : Set (Word α ι)) : Prop :=
  ∀ W : Subspace η α ι, ¬ ∀ u, W u ∈ A

variable {α ι κ : Type*} [Fintype α] [Nonempty α] [Fintype ι] [Fintype κ]

omit [Nonempty α] in
/-- The density of a set equals the mean density of its coordinate sections. -/
theorem density_sections (A : Set (Word α (ι ⊕ κ))) :
    density A = mean (fun y : Word α κ => density {x : Word α ι | Sum.elim x y ∈ A}) := by
  classical
  unfold density prob
  let e := (Equiv.sumArrowEquivProdArrow ι κ α).symm
  rw [← mean_equiv e (fun w => indicator (w ∈ A))]
  change mean (fun xy : Word α ι × Word α κ => indicator (Sum.elim xy.1 xy.2 ∈ A)) = _
  calc
    _ = mean (fun x : Word α ι => mean (fun y : Word α κ => indicator (Sum.elim x y ∈ A))) :=
      mean_prod (fun x y => indicator (Sum.elim x y ∈ A))
    _ = _ := mean_comm (fun (x : Word α ι) (y : Word α κ) => indicator (Sum.elim x y ∈ A))

omit [Fintype α] [Nonempty α] [Fintype ι] [Fintype κ] in
/-- A fixed-tail section of a line-free set is line-free. -/
theorem left_section_lineFree {A : Set (Word α (ι ⊕ κ))} (hA : LineFree A) (y : Word α κ) :
    LineFree {x : Word α ι | Sum.elim x y ∈ A} := by
  intro L hL
  exact hA (L.horizontal y) (fun a => by simpa using hL a)

omit [Fintype α] [Nonempty α] [Fintype ι] [Fintype κ] in
/-- A fixed-prefix section of a line-free set is line-free. -/
theorem right_section_lineFree {A : Set (Word α (ι ⊕ κ))} (hA : LineFree A) (x : Word α ι) :
    LineFree {y : Word α κ | Sum.elim x y ∈ A} := by
  intro L hL
  exact hA (L.vertical x) (fun a => by simpa using hL a)

/-- Observation 2.2: an almost-extremal set has random coordinate sections
with nearly uniform one-point probabilities. The density cap and proximity
assumptions are supplied by the extremal sequence in the paper. -/
theorem nearly_uniform_sections {A : Set (Word α (ι ⊕ κ))} (hA : LineFree A)
    {ρ ε a : ℝ} (havg : ρ ≤ density A)
    (hcap : ∀ B : Set (Word α κ), LineFree B → density B ≤ a)
    (hclose : a ≤ ρ + ε / Fintype.card (Word α ι)) :
    ∃ B : Word α κ → Set (Word α ι), (∀ y, LineFree (B y)) ∧
      ∀ x, ρ - ε ≤ prob (fun y => x ∈ B y) := by
  classical
  let B : Word α κ → Set (Word α ι) := fun y => {x | Sum.elim x y ∈ A}
  refine ⟨B, fun y => left_section_lineFree hA y, ?_⟩
  let p : Word α ι → ℝ := fun x => prob (fun y => x ∈ B y)
  have hp : ∀ x, p x ≤ a := fun x => hcap _ (right_section_lineFree hA x)
  have hm : ρ ≤ mean p := by
    change ρ ≤ mean (fun x : Word α ι => mean (fun y : Word α κ => indicator (Sum.elim x y ∈ A)))
    rw [mean_comm]
    exact (density_sections A) ▸ havg
  exact nearly_uniform hp hm hclose

omit [Fintype α] [Nonempty α] [Fintype ι] [Fintype κ] in
/-- The common section of a line is free of `η`-subspaces if the whole set
is free of `(Unit ⊕ η)`-subspaces. -/
theorem common_section_free {η : Type*} {A : Set (Word α (ι ⊕ κ))}
    (hA : SubspaceFree (Unit ⊕ η) A) (L : Line α ι) :
    SubspaceFree η {y : Word α κ | ∀ a, Sum.elim (L a) y ∈ A} := by
  intro W hW
  apply hA (productLineSpace L W)
  intro u
  rw [productLineSpace_apply]
  exact hW (fun e => u (Sum.inr e)) (u (Sum.inl ()))

/-- Delete the point at one fixed letter from each contained line. -/
theorem density_le_delete (P : Set (Word α ι)) {a : ℝ}
    (hsmall : ∀ S : Set (Word α ι), LineFree S → density S ≤ a) :
    density P ≤ a + (∑ L : Line α ι, indicator (∀ x, L x ∈ P)) /
      Fintype.card (Word α ι) := by
  classical
  let c : α := Classical.arbitrary α
  let F : Finset (Line α ι) := Finset.univ.filter (fun L => ∀ x, L x ∈ P)
  let D := F.image (fun L => L c)
  let B : Set (Word α ι) := {w | w ∈ P ∧ w ∉ D}
  have hfree : LineFree B := by
    intro L hL
    have hF : L ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => (hL x).1⟩
    exact (hL c).2 (Finset.mem_image.mpr ⟨L,hF,rfl⟩)
  have hc : (Finset.univ.filter (fun w => w ∈ P)).card ≤
      (Finset.univ.filter (fun w => w ∈ B)).card + F.card := by
    calc
      _ ≤ ((Finset.univ.filter (fun w => w ∈ B)) ∪ D).card := by
        apply Finset.card_le_card
        intro w hw
        have hP := (Finset.mem_filter.mp hw).2
        by_cases hD : w ∈ D
        · exact Finset.mem_union.mpr (Or.inr hD)
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP, hD⟩))
      _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have hn : 0 < (Fintype.card (Word α ι) : ℝ) := by positivity
  have hc' : (↑(Finset.univ.filter (fun w => w ∈ P)).card : ℝ) ≤
      ↑(Finset.univ.filter (fun w => w ∈ B)).card + ↑F.card := by exact_mod_cast hc
  have hcount : (∑ L : Line α ι, indicator (∀ x, L x ∈ P)) = (F.card : ℝ) := by
    unfold F
    rw [← Finset.sum_boole (R := ℝ) (fun L : Line α ι => ∀ x, L x ∈ P) Finset.univ]
    apply Finset.sum_congr rfl
    intro L _
    simp [indicator]
  have hB := hsmall B hfree
  unfold density at hB ⊢
  rw [prob_eq_card] at hB ⊢
  rw [hcount]
  calc
    _ ≤ ((↑(Finset.univ.filter (fun w => w ∈ B)).card : ℝ) + ↑F.card) /
        Fintype.card (Word α ι) := div_le_div_of_nonneg_right hc' hn.le
    _ = _ + _ := add_div _ _ _
    _ ≤ _ := by linarith

/-- Average the deletion bound over a family. -/
theorem mean_density_le_sum_sharp {R : Type*} [Fintype R] [Nonempty R]
    (P : R → Set (Word α ι)) {a : ℝ}
    (hsmall : ∀ S : Set (Word α ι), LineFree S → density S ≤ a) :
    mean (fun r => density (P r)) ≤ a +
      (∑ L : Line α ι, prob (fun r => ∀ x, L x ∈ P r)) /
      Fintype.card (Word α ι) := by
  calc
    _ ≤ mean (fun r => a + (∑ L : Line α ι, indicator (∀ x, L x ∈ P r)) /
      Fintype.card (Word α ι)) := mean_mono fun r => density_le_delete (P r) hsmall
    _ = _ := by
      rw [mean_add, mean_const]
      simp only [div_eq_mul_inv, mul_comm _ ((Fintype.card (Word α ι) : ℝ)⁻¹)]
      rw [mean_mul, mean_sum]
      rfl

theorem mean_density_le_sharp {R : Type*} [Fintype R] [Nonempty R]
    (P : R → Set (Word α ι)) {a b : ℝ}
    (hsmall : ∀ S : Set (Word α ι), LineFree S → density S ≤ a)
    (hline : ∀ L : Line α ι, prob (fun r => ∀ x, L x ∈ P r) ≤ b) :
    mean (fun r => density (P r)) ≤ a + (Fintype.card (Line α ι) : ℝ) /
      Fintype.card (Word α ι) * b := by
  rw [div_mul_eq_mul_div]
  refine (mean_density_le_sum_sharp P hsmall).trans (add_le_add_right ?_ a)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (Finset.sum_le_sum (s := Finset.univ) (fun L _ => hline L)).trans
    (by simp [nsmul_eq_mul])

/-- The weaker bound, for compatibility with the earlier proof. -/
theorem mean_density_le_sum {R : Type*} [Fintype R] [Nonempty R]
    (P : R → Set (Word α ι)) {a : ℝ} (_ha : 0 ≤ a)
    (hsmall : ∀ S : Set (Word α ι), LineFree S → density S ≤ a) :
    mean (fun r => density (P r)) ≤ a + ∑ L : Line α ι, prob (fun r => ∀ x, L x ∈ P r) := by
  refine (mean_density_le_sum_sharp P hsmall).trans (add_le_add_right ?_ a)
  exact div_le_self (Finset.sum_nonneg fun L _ => prob_nonneg _) (by exact_mod_cast Fintype.card_pos (α := Word α ι))

/-- Use a common bound for the probability of each line. -/
theorem mean_density_le {R : Type*} [Fintype R] [Nonempty R]
    (P : R → Set (Word α ι)) {a b : ℝ} (ha : 0 ≤ a)
    (hsmall : ∀ S : Set (Word α ι), LineFree S → density S ≤ a)
    (hline : ∀ L : Line α ι, prob (fun r => ∀ x, L x ∈ P r) ≤ b) :
    mean (fun r => density (P r)) ≤ a + (Fintype.card (Line α ι) : ℝ) * b := by
  refine (mean_density_le_sum P ha hsmall).trans (add_le_add_right ?_ a)
  exact (Finset.sum_le_sum (s := Finset.univ) (fun L _ => hline L)).trans
    (by simp [nsmul_eq_mul])

/-- Observation 2.1: exact finite recurrence, given upper bounds for the
extremal densities in the smaller cubes. -/
theorem multidimensional_step {η : Type*} {A : Set (Word α (ι ⊕ κ))}
    (hA : SubspaceFree (Unit ⊕ η) A) {a b : ℝ} (_ha : 0 ≤ a)
    (hline : ∀ B : Set (Word α ι), LineFree B → density B ≤ a)
    (hspace : ∀ B : Set (Word α κ), SubspaceFree η B → density B ≤ b) :
    density A ≤ a + (Fintype.card (Line α ι) : ℝ) / Fintype.card (Word α ι) * b := by
  classical
  rw [density_sections]
  exact mean_density_le_sharp _ hline (fun L => hspace _ (common_section_free hA L))

end DensityHalesJewett
