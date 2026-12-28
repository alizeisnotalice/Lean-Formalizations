module
public import DensityHalesJewett.Completion
public import DensityHalesJewett.RandomBlocks

@[expose] public section
namespace DensityHalesJewett
open Combinatorics
noncomputable local instance mainDecEq {X : Type*} : DecidableEq X := Classical.decEq X
set_option maxHeartbeats 1000000

theorem prob_fintype_irrel {X : Type*} (i j : Fintype X) (P : X → Prop) :
    @prob X i P = @prob X j P := by
  have h : i = j := Subsingleton.elim _ _
  subst j
  rfl

/-- All extremal infima are nonnegative. -/
theorem extremalInf_nonneg (α : Type*) [Fintype α] [Nonempty α] :
    0 ≤ extremalInf α := le_ciInf (fun _ => extremal_nonneg α _)

/-- The density of the inverse image of a line-free set under any variable
word is bounded by the extremal density of its parameter cube. -/
theorem subspace_local_extremal {α I η : Type*} [Fintype α] [Nonempty α]
    [Fintype η] (B : Set (Word α I)) (hB : LineFree B) (W : Subspace η α I) :
    density {u | W u ∈ B} ≤ extremal α η :=
  density_le_extremal (lineFree_pullback W hB)

/-- The family construction at fixed block and tile dimensions. -/
theorem substitution_family_at {α I J η : Type} [Fintype α] [Nonempty α]
    [Fintype I] [Fintype J] [Fintype η]
    {δ : ℝ} (hρ : 0 < extremalInf (Option α)) (hδ : 0 < δ)
    (hcap : extremal (Option α) η ≤ extremalInf (Option α) + δ)
    (hpart : ∀ D : α → Set (Word (Option α) J),
      (∀ β, Insensitive β (D β)) →
      ∃ n : ℕ, ∃ T : Fin n → Subspace η (Option α) J,
        Partition T δ ∧ ∀ t β, (∀ u, T t u ∈ D β) ∨ (∀ u, T t u ∉ D β)) :
    ∃ (R : Type) (inst : Fintype R) (_ : Nonempty R),
      ∃ P : R → Set (Word α I),
        (∀ w, extremalInf (Option α) - δ ≤ @prob R inst (fun r => w ∈ P r)) ∧
        (∀ L : Line α I, @prob R inst (fun r => ∀ x, L x ∈ P r) ≤
          3 * δ / extremalInf (Option α)) := by
  classical
  obtain ⟨n,B,hB,hpoint⟩ := uniform_sections_exists (Option α) (I ⊕ (I × J)) hδ
  let R := Word (Option α) (Fin (n+1))
  have hden (r : R) (W : Subspace η (Option α) (I ⊕ (I × J))) :
      density {u | W u ∈ B r} ≤ extremalInf (Option α) + δ :=
    (subspace_local_extremal (B r) (hB r) W).trans hcap
  have hfamily : ∃ P : R × (I → Word (Option α) J) → Set (Word α I),
      (∀ w, extremalInf (Option α) - δ ≤ prob (fun rx => w ∈ P rx)) ∧
      (∀ L : Line α I, prob (fun rx => ∀ x, L x ∈ P rx) ≤
        3 * δ / extremalInf (Option α)) := by
    apply random_substitution (R := R) (η := η) hρ hδ hpart B hB
    · intro w
      refine (hpoint w).trans ?_
      exact (prob_fintype_irrel _ _ _).le
    · intro r W
      refine le_trans ?_ (hden r W)
      exact (density_fintype_irrel _ _ _).le
  obtain ⟨P,hP,hL⟩ := hfamily
  exact ⟨_,inferInstance,inferInstance,P,hP,hL⟩

/-- Lemma 4.3, with both errors at most ε. The inner estimate uses
δ = ρε/3; its numerical constants do not appear in the statement. -/
theorem substitution_family_exists {α I : Type} [Fintype α] [Nonempty α]
    [Fintype I] (hs : extremalInf α = 0) {ε : ℝ} (hε : 0 < ε)
    (hρ : 0 < extremalInf (Option α)) :
    ∃ (R : Type) (inst : Fintype R) (_ : Nonempty R),
      ∃ P : R → Set (Word α I),
        (∀ w, extremalInf (Option α) - ε ≤ @prob R inst (fun r => w ∈ P r)) ∧
        (∀ L : Line α I, @prob R inst (fun r => ∀ x, L x ∈ P r) ≤ ε) := by
  classical
  let ρ := extremalInf (Option α)
  let δ := ρ * ε / 3
  have hδ : 0 < δ := by dsimp [δ, ρ]; positivity
  have hρ1 : ρ ≤ 1 := (inf_le_extremal (Option α) 0).trans (extremal_le_one _ _)
  have hδle : δ ≤ ε := by
    dsimp [δ]
    linarith [mul_le_mul_of_nonneg_right hρ1 hε.le]
  have hδratio : 3 * δ / ρ = ε := by
    dsimp [δ]
    have hne : ρ ≠ 0 := ne_of_gt hρ
    field_simp [hne]
  obtain ⟨d,hd⟩ := exists_near_inf (Option α) hδ
  obtain ⟨b,hb⟩ := partition_all (smallSubspaces_of_inf_zero α hs) (d+1) hδ
  let J := Fin b
  have h := substitution_family_at (I := I) (J := J) (η := Fin (d+1)) hρ hδ
    hd.le (hb J (by simp [J]))
  obtain ⟨R,inst,hR,P,hP,hL⟩ := h
  refine ⟨R,inst,hR,P,?_,?_⟩
  · intro w
    exact (sub_le_sub_left hδle ρ).trans (hP w)
  · intro L
    exact (hL L).trans hδratio.le

/-- The direct extremal comparison: the larger-alphabet limiting density
is no greater than the smaller-alphabet extremal density in any dimension. -/
theorem extremalInf_option_le {α I : Type} [Fintype α] [Nonempty α]
    [Fintype I] (hs : extremalInf α = 0) :
    extremalInf (Option α) ≤ extremal α I := by
  classical
  by_cases hρ : 0 < extremalInf (Option α)
  · apply le_of_forall_pos_le_add
    intro ε hε
    let l : ℝ := (Fintype.card (Line α I) : ℝ) / Fintype.card (Word α I)
    have hl : 0 ≤ l := by dsimp [l]; positivity
    let δ := ε / (l + 1)
    have hδ : 0 < δ := div_pos hε (by linarith)
    obtain ⟨R,inst,hR,P,hP,hL⟩ := substitution_family_exists (I := I) hs hδ hρ
    let _ := inst
    let _ := hR
    have hlow : extremalInf (Option α) - δ ≤ mean (fun r => density (P r)) := by
      unfold density prob
      rw [mean_comm]
      simpa only [mean_const, prob] using mean_mono (fun w : Word α I => hP w)
    have hup := mean_density_le_sharp P
      (fun S hS => density_le_extremal hS) hL
    have hmul : δ * (l + 1) = ε := div_mul_cancel₀ _ (by linarith)
    change mean (fun r => density (P r)) ≤ extremal α I + l * δ at hup
    linarith
  · exact (le_of_not_gt hρ).trans (extremal_nonneg α I)

/-- Alphabet induction, taking the infimum of the direct comparison. -/
theorem extremalInf_option_zero {α : Type} [Fintype α] [Nonempty α]
    (hs : extremalInf α = 0) : extremalInf (Option α) = 0 := by
  apply le_antisymm _ (extremalInf_nonneg _)
  rw [← hs]
  exact le_ciInf (fun n => extremalInf_option_le (I := Fin (n+1)) hs)

/-- Alphabet permutations preserve the one-dimensional extremal density. -/
theorem extremal_alphabet_le {α β I : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] [Fintype I] (e : α ≃ β) :
    extremal α I ≤ extremal β I := by
  let A := extremalSet α I
  let f : Word β I ≃ Word α I := (Equiv.refl I).arrowCongr e.symm
  let B : Set (Word β I) := {w | f w ∈ A}
  have hB : LineFree B := by
    intro L hL
    apply extremalSet_free α I (L.map e.symm)
    intro a
    have hh := hL (e a)
    change f (L (e a)) ∈ A at hh
    have hmap : L.map e.symm a = f (L (e a)) := by
      change L.map e.symm a = fun j => e.symm (L (e a) j)
      have h := L.map_apply e.symm (e a)
      simpa [Function.comp_def] using h
    rwa [hmap]
  have he : density B = density A :=
    mean_equiv f (fun w => indicator (w ∈ A))
  change density A ≤ extremal β I
  rw [← he]
  exact density_le_extremal hB

theorem extremal_alphabet_equiv {α β I : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] [Fintype I] (e : α ≃ β) :
    extremal α I = extremal β I :=
  le_antisymm (extremal_alphabet_le e) (extremal_alphabet_le e.symm)

theorem extremalInf_alphabet_equiv {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    extremalInf α = extremalInf β := by
  unfold extremalInf
  congr 1
  funext n
  exact extremal_alphabet_equiv e

/-- A one-letter alphabet is the trivial base case. -/
theorem extremal_subsingleton_zero (α I : Type*) [Fintype α] [Nonempty α]
    [Subsingleton α] [Fintype I] [Nonempty I] : extremal α I = 0 := by
  let A := extremalSet α I
  have hA : A = ∅ := by
    ext w
    constructor
    · intro hw
      let L : Line α I := ⟨fun _ => none, ⟨Classical.arbitrary I,rfl⟩⟩
      exact (extremalSet_free α I L (fun a => by
        have h : L a = w := Subsingleton.elim _ _
        rwa [h])).elim
    · simp
  change density A = 0
  rw [hA]
  simp [density,prob,indicator]

theorem extremalInf_subsingleton_zero (α : Type*) [Fintype α] [Nonempty α]
    [Subsingleton α] : extremalInf α = 0 := by
  apply le_antisymm _ (extremalInf_nonneg α)
  have h := inf_le_extremal α 0
  rw [extremal_subsingleton_zero α (Fin (0+1))] at h
  exact h

/-- The inductive proof for finite nonempty alphabets, not mathlib's HJ. -/
theorem extremalInf_fin_zero (n : ℕ) : extremalInf (Fin (n+1)) = 0 := by
  induction n with
  | zero => exact extremalInf_subsingleton_zero (Fin 1)
  | succ n ih =>
    let e : Option (Fin (n+1)) ≃ Fin (n+1+1) := Fintype.equivOfCardEq (by simp)
    rw [← extremalInf_alphabet_equiv e]
    exact extremalInf_option_zero ih

theorem extremalInf_zero (α : Type*) [Fintype α] [Nonempty α] : extremalInf α = 0 := by
  have hn : 0 < Fintype.card α := Fintype.card_pos
  obtain ⟨n,hn'⟩ : ∃ n : ℕ, Fintype.card α = n+1 := ⟨Fintype.card α - 1, by omega⟩
  let e : α ≃ Fin (n+1) := Fintype.equivOfCardEq (by simpa using hn')
  rw [extremalInf_alphabet_equiv e]
  exact extremalInf_fin_zero n


/-- Extremal density is monotone under increasing the coordinate cardinality. -/
theorem extremal_card_mono {α I J : Type*} [Fintype α] [Nonempty α]
    [Fintype I] [Fintype J] (h : Fintype.card I ≤ Fintype.card J) :
    extremal α J ≤ extremal α I := by
  let K := Fin (Fintype.card J - Fintype.card I)
  let e : I ⊕ K ≃ J := Fintype.equivOfCardEq (by simp [K]; omega)
  rw [← extremal_equiv (α := α) e]
  exact extremal_sum_le α I K

/-- The main theorem, with the word density expressed as a uniform probability.
The proof is the manuscript's self-contained alphabet induction. -/
theorem densityHalesJewett_of_fintype (α : Type*) [Fintype α] [Nonempty α]
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ {ι : Type*} [Fintype ι], N ≤ Fintype.card ι →
      ∀ A : Set (Word α ι), δ ≤ density A → ∃ L : Line α ι, ∀ a, L a ∈ A := by
  have hz := extremalInf_zero α
  obtain ⟨N,hN⟩ := exists_near_inf α hδ
  rw [hz,zero_add] at hN
  refine ⟨N+1,?_⟩
  intro ι _ hι A hA
  by_contra! h
  have hfree : LineFree A := by
    intro L hL
    obtain ⟨a,ha⟩ := h L
    exact ha (hL a)
  have he := extremal_card_mono (α := α) (I := Fin (N+1)) (J := ι) (by simpa using hι)
  have hh := density_le_extremal hfree
  have hden : density A ≤ extremal α ι := by
    refine le_trans ?_ hh
    exact (density_fintype_irrel _ _ A).le
  exact (not_lt_of_ge (hA.trans (hden.trans he))) hN

/-- The density Hales–Jewett theorem for words of length `n`. -/
theorem densityHalesJewett (α : Type*) [Fintype α] [Nonempty α]
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Set (Word α (Fin n)),
      δ ≤ density A → ∃ L : Line α (Fin n), ∀ a, L a ∈ A := by
  obtain ⟨N, hN⟩ := densityHalesJewett_of_fintype α δ hδ
  refine ⟨N, ?_⟩
  intro n hn A hA
  apply hN (ι := Fin n) (by simpa using hn) A
  exact hA.trans (density_fintype_irrel _ _ _).le

end DensityHalesJewett
