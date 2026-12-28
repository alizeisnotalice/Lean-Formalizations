module
public import DensityHalesJewett.Reindex

@[expose] public section
namespace DensityHalesJewett
open Combinatorics
noncomputable local instance randomDecEq {X : Type*} : DecidableEq X := Classical.decEq X
set_option maxHeartbeats 600000

/-- Splitting off one coordinate of an independently sampled tuple. -/
noncomputable def splitBlocks {I : Type*} (i : I) (U : Type*) :
    (I → U) ≃ (({j : I // j ≠ i} → U) × U) where
  toFun X := (fun j => X j, X i)
  invFun p j := if h : j = i then p.2 else p.1 ⟨j,h⟩
  left_inv := by
    intro X
    funext j
    by_cases h : j = i <;> simp [h]
  right_inv := by
    intro p
    apply Prod.ext
    · funext j; simp [j.2]
    · simp

@[simp] theorem splitBlocks_join_at {I U : Type*} (i : I) (Y : {j : I // j ≠ i} → U) (x : U) :
    (splitBlocks i U).symm (Y,x) i = x := by simp [splitBlocks]

@[simp] theorem splitBlocks_join_other {I U : Type*} (i : I) (Y : {j : I // j ≠ i} → U) (x : U)
    (j : {j : I // j ≠ i}) : (splitBlocks i U).symm (Y,x) j = Y j := by
  simp [splitBlocks,j.2]

/-- Averaging over the selected block and the remaining blocks is exactly
the uniform average over the full tuple. -/
theorem prob_split_blocks {I U R : Type*} [Fintype I] [Fintype U] [Fintype R]
    (i : I) (P : R → (I → U) → Prop) :
    prob (fun rx : R × (I → U) => P rx.1 rx.2) =
      mean (fun Y : {j : I // j ≠ i} → U =>
        prob (fun rx : R × U => P rx.1 ((splitBlocks i U).symm (Y,rx.2)))) := by
  classical
  unfold prob
  let e := (Equiv.refl R).prodCongr (splitBlocks i U).symm
  rw [← mean_equiv e]
  change mean (fun p : R × (({j : I // j ≠ i} → U) × U) =>
    indicator (P p.1 ((splitBlocks i U).symm p.2))) = _
  calc
    _ = mean (fun r : R => mean (fun Y : {j : I // j ≠ i} → U =>
          mean (fun x : U => indicator (P r ((splitBlocks i U).symm (Y,x)))))) := by
      rw [mean_prod (fun (r : R) p => indicator (P r ((splitBlocks i U).symm p)))]
      congr 1
      funext r
      exact mean_prod (fun Y x => indicator (P r ((splitBlocks i U).symm (Y,x))))
    _ = mean (fun Y : {j : I // j ≠ i} → U => mean (fun r : R =>
          mean (fun x : U => indicator (P r ((splitBlocks i U).symm (Y,x)))))) :=
      mean_comm _
    _ = _ := by
      congr 1
      funext Y
      exact (mean_prod (fun (r : R) (x : U) => indicator (P r ((splitBlocks i U).symm (Y,x))))).symm

/-- For fixed blocks, expansion is a variable word. Its initial coordinates
witness properness even when a block contains no copies of the new letter. -/
def expandSpace {α I J : Type*} (X : I → Word (Option α) J) :
    Subspace I (Option α) (I ⊕ I × J) where
  idxFun := Sum.elim Sum.inr fun jk =>
    match X jk.1 jk.2 with
    | none => Sum.inr jk.1
    | some a => Sum.inl (some a)
  proper i := ⟨Sum.inl i, rfl⟩

@[simp] theorem expandSpace_apply {α I J : Type*} (X : I → Word (Option α) J)
    (u : Word (Option α) I) : expandSpace X u = expand X u := by
  funext c
  rcases c with j | ⟨j,k⟩
  · rfl
  · cases h : X j k <;> simp [expandSpace, expand, Subspace.coe_apply, h]

/-- With the input and all other blocks fixed, leave exactly block i free. -/
noncomputable def varyBlock {α I J : Type*} (i : I)
    (Y : {j : I // j ≠ i} → Word (Option α) J) (u : Word (Option α) I) :
    Subspace J (Option α) (I ⊕ I × J) where
  idxFun := Sum.elim (fun j => Sum.inl (u j)) fun jk =>
    if h : jk.1 = i then Sum.inr jk.2
    else Sum.inl (collapse (u jk.1) (Y ⟨jk.1,h⟩ jk.2))
  proper k := ⟨Sum.inr (i,k), by simp⟩

/-- On the selected block the only dependence on x is through the substitution
at the input letter. At the new letter this substitution is the identity. -/
theorem expand_vary {α I J : Type*} (i : I) (Y : {j : I // j ≠ i} → Word (Option α) J)
    (u : Word (Option α) I) (x : Word (Option α) J) :
    expand ((splitBlocks i _).symm (Y,x)) u = varyBlock i Y u (collapseWord (u i) x) := by
  funext c
  rcases c with j | ⟨j,k⟩
  · rfl
  · by_cases h : j = i
    · subst j
      simp [expand, varyBlock, Subspace.coe_apply, collapseWord]
    · have he := splitBlocks_join_other i Y x ⟨j,h⟩
      change (splitBlocks i _).symm (Y,x) j = Y ⟨j,h⟩ at he
      simp [expand, varyBlock, Subspace.coe_apply, h, he]

/-- Missing-point obstruction: a set disjoint from the intersection of
insensitive sets loses density in proportion to the size of that intersection,
provided its density on each tile is bounded. -/
theorem missing_line_estimate {α J η : Type} [Fintype α] [Nonempty α]
    [Fintype J] [Fintype η] {ρ ε : ℝ} (hcap : 0 ≤ ρ + ε)
    (hpart : ∀ D : α → Set (Word (Option α) J),
      (∀ β, Insensitive β (D β)) →
      ∃ n : ℕ, ∃ T : Fin n → Subspace η (Option α) J,
        Partition T ε ∧ ∀ t β, (∀ u, T t u ∈ D β) ∨ (∀ u, T t u ∉ D β))
    (C : Word (Option α) J → Prop) (D : α → Set (Word (Option α) J))
    (hD : ∀ β, Insensitive β (D β))
    (hdisj : ∀ x, C x → ¬ (∀ β, x ∈ D β))
    (hden : ∀ W : Subspace η (Option α) J, density {u | C (W u)} ≤ ρ + ε) :
    prob C ≤ (ρ+ε) * (1 - prob (fun x => ∀ β, x ∈ D β)) + ε := by
  classical
  obtain ⟨n,T,hT,hconst⟩ := hpart D hD
  apply tiling_bound (fun z : Fin n × Word (Option α) η => T z.1 z.2)
    hT.injective _ _ hcap hdisj _ _ hT.error
  · intro t
    by_cases h : ∀ β, ∀ u, T t u ∈ D β
    · exact Or.inl fun u β => h β u
    · push Not at h
      obtain ⟨β,u,hu⟩ := h
      exact Or.inr fun v hv => hu ((hconst t β).resolve_right (fun hn => hn v (hv β)) u)
  · intro t
    simpa only [density, prob, Set.mem_ofPred_eq] using hden (T t)

/-- Fix a variable position of the line and all other blocks. Partition the
selected block by the old endpoint events. The new endpoint is a section
of the line-free set and cannot meet their intersection. -/
theorem conditional_line_bound {α I J R η : Type} [Fintype α] [Nonempty α]
    [Fintype I] [Fintype J] [Fintype R] [Nonempty R] [Fintype η]
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (hpart : ∀ D : α → Set (Word (Option α) J),
      (∀ β, Insensitive β (D β)) →
      ∃ n : ℕ, ∃ T : Fin n → Subspace η (Option α) J,
        Partition T ε ∧ ∀ t β, (∀ u, T t u ∈ D β) ∨ (∀ u, T t u ∉ D β))
    (B : R → Set (Word (Option α) (I ⊕ (I × J))))
    (hB : ∀ r, LineFree (B r))
    (hpoint : ∀ w, ρ - ε ≤ prob (fun r => w ∈ B r))
    (hden : ∀ r (W : Subspace η (Option α) (I ⊕ (I × J))),
      density {u | W u ∈ B r} ≤ ρ + ε)
    (L : Line α I) (i : I) (hi : L.idxFun i = none)
    (Y : {j : I // j ≠ i} → Word (Option α) J) :
    prob (fun rx : R × Word (Option α) J =>
      ∀ a : α, expand ((splitBlocks i (Word (Option α) J)).symm (Y,rx.2))
        (fun k => some (L a k)) ∈ B rx.1) ≤ 3 * ε / ρ := by
  classical
  let X (x : Word (Option α) J) := (splitBlocks i _).symm (Y,x)
  let V (a : Option α) := varyBlock i Y (L.map some a)
  have hev (x : Word (Option α) J) (a : Option α) :
      expand (X x) (L.map some a) = V a (collapseWord a x) := by
    have ha : L.map some a i = a := by simp [Line.map, hi]
    rw [show X x = (splitBlocks i _).symm (Y,x) from rfl, expand_vary, ha]
  let C (r : R) (x : Word (Option α) J) := V none x ∈ B r
  let D (r : R) (β : α) : Set (Word (Option α) J) :=
    {x | V (some β) (collapseWord (some β) x) ∈ B r}
  let M (r : R) (x : Word (Option α) J) := ∀ β, x ∈ D r β
  have hdisj (r : R) (x : Word (Option α) J) (hc : C r x) (hm : M r x) : False := by
    apply lineFree_pullback (expandSpace (X x)) (hB r) (L.map some)
    intro a
    change expandSpace (X x) (L.map some a) ∈ B r
    rw [expandSpace_apply, hev]
    cases a with
    | none => rw [collapseWord_none]; exact hc
    | some β => exact hm β
  have hfix (r : R) : prob (C r) ≤ (ρ+ε) * (1 - prob (M r)) + ε := by
    apply missing_line_estimate (by linarith : 0 ≤ ρ + ε) hpart (C r) (D r)
      (fun β => insensitive_preimage β (V (some β)) (B r)) (hdisj r)
    intro W
    simpa only [C, composeSpace_apply, density, prob, Set.mem_ofPred_eq] using
      hden r (composeSpace (V none) W)
  have hl : ρ - ε ≤ mean (fun r => prob (C r)) := by
    unfold prob
    rw [mean_comm, ← mean_const (ι := Word (Option α) J) (ρ-ε)]
    exact mean_mono fun x => hpoint (V none x)
  have hu := average_missing hfix
  have hm : prob (fun rx : R × Word (Option α) J => M rx.1 rx.2) =
      mean (fun r => prob (M r)) := mean_prod (fun r x => indicator (M r x))
  rw [← hm] at hu
  have hh := line_probability_bound hρ hε.le (prob_nonneg _) hl hu
  suffices (fun rx : R × Word (Option α) J => M rx.1 rx.2) =
      (fun rx : R × Word (Option α) J =>
        ∀ a : α, expand (X rx.2) (fun k => some (L a k)) ∈ B rx.1) by rwa [this] at hh
  funext rx
  apply propext
  apply forall_congr'
  intro β
  change V (some β) (collapseWord (some β) rx.2) ∈ B rx.1 ↔ _
  rw [← hev, liftLine_apply]

/-- Average the conditional inequality; no correlation assertion is needed. -/
theorem random_line_bound {α I J R η : Type} [Fintype α] [Nonempty α]
    [Fintype I] [Fintype J] [Fintype R] [Nonempty R] [Fintype η]
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (hpart : ∀ D : α → Set (Word (Option α) J),
      (∀ β, Insensitive β (D β)) →
      ∃ n : ℕ, ∃ T : Fin n → Subspace η (Option α) J,
        Partition T ε ∧ ∀ t β, (∀ u, T t u ∈ D β) ∨ (∀ u, T t u ∉ D β))
    (B : R → Set (Word (Option α) (I ⊕ (I × J))))
    (hB : ∀ r, LineFree (B r))
    (hpoint : ∀ w, ρ - ε ≤ prob (fun r => w ∈ B r))
    (hden : ∀ r (W : Subspace η (Option α) (I ⊕ (I × J))),
      density {u | W u ∈ B r} ≤ ρ + ε)
    (L : Line α I) :
    prob (fun rx : R × (I → Word (Option α) J) =>
      ∀ a : α, expand rx.2 (fun k => some (L a k)) ∈ B rx.1) ≤ 3 * ε / ρ := by
  classical
  obtain ⟨i,hi⟩ := L.proper
  rw [prob_split_blocks i (fun r X => ∀ a : α, expand X (fun k => some (L a k)) ∈ B r)]
  rw [← mean_const (ι := {j : I // j ≠ i} → Word (Option α) J) (3*ε/ρ)]
  apply mean_mono
  intro Y
  exact conditional_line_bound hρ hε hpart B hB hpoint hden L i hi Y

/-- Random substitution: construct a random subset of the smaller alphabet
with nearly uniform marginals and a small probability for each line. -/
theorem random_substitution {α I J R η : Type} [Fintype α] [Nonempty α]
    [Fintype I] [Fintype J] [Fintype R] [Nonempty R] [Fintype η]
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (hpart : ∀ D : α → Set (Word (Option α) J),
      (∀ β, Insensitive β (D β)) →
      ∃ n : ℕ, ∃ T : Fin n → Subspace η (Option α) J,
        Partition T ε ∧ ∀ t β, (∀ u, T t u ∈ D β) ∨ (∀ u, T t u ∉ D β))
    (B : R → Set (Word (Option α) (I ⊕ (I × J))))
    (hB : ∀ r, LineFree (B r))
    (hpoint : ∀ w, ρ - ε ≤ prob (fun r => w ∈ B r))
    (hden : ∀ r (W : Subspace η (Option α) (I ⊕ (I × J))),
      density {u | W u ∈ B r} ≤ ρ + ε) :
    ∃ P : R × (I → Word (Option α) J) → Set (Word α I),
      (∀ w, ρ - ε ≤ prob (fun rx => w ∈ P rx)) ∧
      (∀ L : Line α I, prob (fun rx => ∀ x, L x ∈ P rx) ≤ 3 * ε / ρ) := by
  classical
  let P (rx : R × (I → Word (Option α) J)) : Set (Word α I) :=
    {w | expand rx.2 (fun k => some (w k)) ∈ B rx.1}
  refine ⟨P, ?_, ?_⟩
  · intro w
    unfold prob
    change ρ - ε ≤ mean (fun rx : R × (I → Word (Option α) J) =>
      indicator (expand rx.2 (fun k => some (w k)) ∈ B rx.1))
    rw [mean_prod (fun r X => indicator (expand X (fun k => some (w k)) ∈ B r)),mean_comm,
      ← mean_const (ι := I → Word (Option α) J) (ρ-ε)]
    apply mean_mono
    intro X
    exact hpoint (expand X (fun k => some (w k)))
  · intro L
    exact random_line_bound hρ hε hpart B hB hpoint hden L

/-- The probabilistic argument of Sections 4 and 5, with the three supplied
bounds (smaller alphabet, nearly uniform sections, and local density). -/
theorem random_block_contradiction {α I J R η : Type} [Fintype α] [Nonempty α]
    [Fintype I] [Fintype J] [Fintype R] [Nonempty R] [Fintype η]
    {ρ ε a : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (ha : 0 ≤ a)
    (hchoice : a + ε * (1 + 3 * Fintype.card (Line α I) / ρ) < ρ)
    (hsmall : ∀ S : Set (Word α I), LineFree S → density S ≤ a)
    (hpart : ∀ D : α → Set (Word (Option α) J),
      (∀ β, Insensitive β (D β)) →
      ∃ n : ℕ, ∃ T : Fin n → Subspace η (Option α) J,
        Partition T ε ∧ ∀ t β, (∀ u, T t u ∈ D β) ∨ (∀ u, T t u ∉ D β))
    (B : R → Set (Word (Option α) (I ⊕ (I × J))))
    (hB : ∀ r, LineFree (B r))
    (hpoint : ∀ w, ρ - ε ≤ prob (fun r => w ∈ B r))
    (hden : ∀ r (W : Subspace η (Option α) (I ⊕ (I × J))),
      density {u | W u ∈ B r} ≤ ρ + ε) : False := by
  classical
  obtain ⟨P, hP, hL⟩ := random_substitution hρ hε hpart B hB hpoint hden
  exact final_step P hρ hε.le ha hchoice hsmall hP hL

end DensityHalesJewett
