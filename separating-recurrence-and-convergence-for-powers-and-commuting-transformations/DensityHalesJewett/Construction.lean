module
public import DensityHalesJewett.Packing
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
namespace DensityHalesJewett
open Combinatorics
open scoped BigOperators

noncomputable local instance constructionDecEq {X : Type*} : DecidableEq X := Classical.decEq X

/-- A family of actual sets of evaluations (not variable-word representatives). -/
def IsTile (η : Type*) (T : Set (Word A I)) : Prop :=
  ∃ W : Subspace η A I, T = Set.range W

def Covered {X : Type*} (F : Set (Set X)) (x : X) : Prop :=
  ∃ T ∈ F, x ∈ T

def Residual {X : Type*} (D : Set X) (F : Set (Set X)) : Set X :=
  {x | x ∈ D ∧ ¬ Covered F x}

structure PackingFamily (η : Type*) (D : Set (Word A I))
    (F : Set (Set (Word A I))) : Prop where
  tile : ∀ T ∈ F, IsTile η T
  inside : ∀ T ∈ F, T ⊆ D
  disjoint : ∀ T ∈ F, ∀ U ∈ F, T ≠ U → Disjoint T U

theorem packing_empty (η : Type*) (D : Set (Word A I)) :
    PackingFamily η D ∅ := by constructor <;> simp

theorem packing_union {η A I : Type*} {D : Set (Word A I)}
    {F G : Set (Set (Word A I))} (hF : PackingFamily η D F)
    (hG : PackingFamily η (Residual D F) G) : PackingFamily η D (F ∪ G) := by
  constructor
  · intro T hT
    exact hT.elim (hF.tile T) (hG.tile T)
  · intro T hT x hx
    rcases hT with h | h
    · exact hF.inside T h hx
    · exact (hG.inside T h hx).1
  · intro T hT U hU hne
    have cross {T U : Set (Word A I)} (hT : T ∈ F) (hU : U ∈ G) : Disjoint T U := by
      rw [Set.disjoint_left]
      intro x hx hu
      exact (hG.inside U hU hu).2 ⟨T, hT, hx⟩
    rcases hT with ht | ht <;> rcases hU with hu | hu
    · exact hF.disjoint T ht U hu hne
    · exact cross ht hu
    · exact (cross hu ht).symm
    · exact hG.disjoint T ht U hu hne

theorem residual_union {X : Type*} (D : Set X) (F G : Set (Set X)) :
    Residual D (F ∪ G) = Residual (Residual D F) G := by
  ext x
  simp only [Residual, Set.mem_ofPred_eq, Covered, Set.mem_union]
  constructor
  · rintro ⟨hD, h⟩
    exact ⟨⟨hD, fun ⟨T, ht, hx⟩ => h ⟨T, Or.inl ht, hx⟩⟩,
      fun ⟨T, ht, hx⟩ => h ⟨T, Or.inr ht, hx⟩⟩
  · rintro ⟨⟨hD, hf⟩, hg⟩
    exact ⟨hD, fun ⟨T, ht, hx⟩ => ht.elim (fun h => hf ⟨T,h,hx⟩) (fun h => hg ⟨T,h,hx⟩)⟩

def embedOld (u : Word α I) : Word (Option α) I := fun i => some (u i)

theorem embedOld_injective : Function.Injective (@embedOld α I) := by
  intro u v h
  funext i
  exact Option.some.inj (congrFun h i)

@[simp] theorem liftSpace_old (W : Subspace η α I) (u : Word α η) :
    liftSpace W (embedOld u) = embedOld (W u) := by
  funext i
  cases h : W.idxFun i <;> simp [liftSpace, embedOld, Subspace.coe_apply, h]

/-- The packing step on a single block, lifted from the smaller alphabet. -/
theorem one_block_packing {η α I : Type*} [Fintype α] [Nonempty α] [Fintype I]
    (β : α) (D : Set (Word (Option α) I)) (hD : Insensitive β D)
    {δ : ℝ} (hsmall : ∀ S : Set (Word α I), SubspaceFree η S → density S ≤ δ) :
    ∃ F : Set (Set (Word (Option α) I)), PackingFamily η D F ∧
      prob (fun u : Word α I => embedOld u ∈ Residual D F) ≤ δ := by
  classical
  let D₀ : Set (Word α I) := {u | embedOld u ∈ D}
  obtain ⟨G, hG, hfree⟩ := maximal_subspace_packing (η := η) D₀
  let W (t : {T // T ∈ G}) : Subspace η α I :=
    Classical.choose ((hG.1 t.1 t.2).1)
  have hw (t : {T // T ∈ G}) : t.1 = Set.range (W t) :=
    Classical.choose_spec ((hG.1 t.1 t.2).1)
  let F : Set (Set (Word (Option α) I)) :=
    Set.range (fun t : {T // T ∈ G} => Set.range (liftSpace (W t)))
  refine ⟨F, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro T ⟨t, rfl⟩
    exact ⟨liftSpace (W t), rfl⟩
  · rintro T ⟨t, rfl⟩ x ⟨v, rfl⟩
    apply liftSpace_subset hD
    intro u
    apply (hG.1 t.1 t.2).2
    rw [hw t]
    exact ⟨u, rfl⟩
  · rintro T ⟨t, rfl⟩ U ⟨s, rfl⟩ hne
    have hts : t.1 ≠ s.1 := by
      intro h
      exact hne (congrArg (fun t => Set.range (liftSpace (W t))) (Subtype.ext h))
    have hj := hG.2 t.1 t.2 s.1 s.2 hts
    rw [Set.disjoint_left]
    rintro x ⟨u, rfl⟩ ⟨v, hv⟩
    apply liftSpace_disjoint β (W s) (W t) _ v u hv
    intro w z he
    exact (Set.disjoint_left.mp hj) (by rw [hw t]; exact ⟨z, rfl⟩)
      (by rw [hw s, ← he]; exact ⟨w, rfl⟩)
  · apply le_trans _ (hsmall (uncovered D₀ G) hfree)
    apply mean_mono
    intro u
    by_cases h : embedOld u ∈ Residual D F
    · have hnot : u ∈ uncovered D₀ G := by
        refine ⟨h.1, ?_⟩
        intro T hT hu
        let t : {T // T ∈ G} := ⟨T, hT⟩
        have hmem : u ∈ Set.range (W t) := (hw t) ▸ hu
        obtain ⟨v, hv⟩ := hmem
        apply h.2
        refine ⟨Set.range (liftSpace (W t)), ⟨t, rfl⟩, embedOld v, ?_⟩
        rw [liftSpace_old, hv]
      simp [indicator, h, hnot]
    · simp only [indicator, ite_eq_right h]; exact indicator_nonneg _

/-- Conditioning a uniform point on the range of an injection yields the
uniform distribution on its domain. -/
theorem prob_on_range {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (f : Y → X) (hf : Function.Injective f) (P : X → Prop) :
    prob (fun x => P x ∧ x ∈ Set.range f) =
      prob (fun x => x ∈ Set.range f) * prob (fun y => P (f y)) := by
  classical
  have hn : (Fintype.card Y : ℝ) ≠ 0 := by positivity
  have he : (∑ x, indicator (x ∈ Set.range f)) = (Fintype.card Y : ℝ) := by
    have h := sum_range_indicator f hf (fun _ => True)
    simpa [Set.mem_range, indicator, nsmul_eq_mul] using h
  unfold prob mean
  rw [he]
  change ((∑ x, indicator (P x ∧ ∃ y, f y = x)) / _) = _
  rw [sum_range_indicator f hf]
  field_simp


/-- A fixed right word concatenated to a subspace. -/
def fixRight (W : Subspace η A I) (y : Word A J) : Subspace η A (I ⊕ J) where
  idxFun := Sum.elim W.idxFun (fun j => Sum.inl (y j))
  proper e := by
    obtain ⟨i, hi⟩ := W.proper e
    exact ⟨Sum.inl i, hi⟩

@[simp] theorem fixRight_apply (W : Subspace η A I) (y : Word A J) (u : Word A η) :
    fixRight W y u = Sum.elim (W u) y := by
  funext i
  cases i <;> rfl

def leftCylinder (y : Word A J) (T : Set (Word A I)) : Set (Word A (I ⊕ J)) :=
  {w | (fun i => w (Sum.inl i)) ∈ T ∧ (fun j => w (Sum.inr j)) = y}

def rightCylinder (x : Word A I) (T : Set (Word A J)) : Set (Word A (I ⊕ J)) :=
  {w | (fun i => w (Sum.inl i)) = x ∧ (fun j => w (Sum.inr j)) ∈ T}

def pasteLeft (F : Word A J → Set (Set (Word A I))) : Set (Set (Word A (I ⊕ J))) :=
  {U | ∃ y T, T ∈ F y ∧ U = leftCylinder y T}

def pasteRight (F : Word A I → Set (Set (Word A J))) : Set (Set (Word A (I ⊕ J))) :=
  {U | ∃ x T, T ∈ F x ∧ U = rightCylinder x T}

@[simp] theorem covered_pasteLeft (F : Word A J → Set (Set (Word A I)))
    (x : Word A I) (y : Word A J) :
    Covered (pasteLeft F) (Sum.elim x y) ↔ Covered (F y) x := by
  constructor
  · rintro ⟨U, ⟨v,T,hT,rfl⟩, h⟩
    change x ∈ T ∧ y = v at h
    exact ⟨T, h.2 ▸ hT, h.1⟩
  · rintro ⟨T,hT,hx⟩
    exact ⟨leftCylinder y T, ⟨y,T,hT,rfl⟩, hx, rfl⟩

@[simp] theorem covered_pasteRight (F : Word A I → Set (Set (Word A J)))
    (x : Word A I) (y : Word A J) :
    Covered (pasteRight F) (Sum.elim x y) ↔ Covered (F x) y := by
  constructor
  · rintro ⟨U, ⟨v,T,hT,rfl⟩, h⟩
    change x = v ∧ y ∈ T at h
    exact ⟨T, h.1 ▸ hT, h.2⟩
  · rintro ⟨T,hT,hy⟩
    exact ⟨rightCylinder x T, ⟨x,T,hT,rfl⟩, rfl, hy⟩

theorem packing_pasteLeft {D : Set (Word A (I ⊕ J))}
    {F : Word A J → Set (Set (Word A I))}
    (hF : ∀ y, PackingFamily η {x | Sum.elim x y ∈ D} (F y)) :
    PackingFamily η D (pasteLeft F) := by
  constructor
  · rintro U ⟨y,T,hT,rfl⟩
    obtain ⟨W,rfl⟩ := (hF y).tile T hT
    refine ⟨fixRight W y, ?_⟩
    ext w
    constructor
    · rintro ⟨⟨u,hu⟩,hy⟩
      refine ⟨u, ?_⟩
      rw [fixRight_apply]
      funext i
      cases i with
      | inl i => exact congrFun hu i
      | inr j => exact (congrFun hy j).symm
    · rintro ⟨u,rfl⟩
      simp only [fixRight_apply, leftCylinder, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
      exact ⟨⟨u,rfl⟩, trivial⟩
  · rintro U ⟨y,T,hT,rfl⟩ w ⟨hw, hy⟩
    have h := (hF y).inside T hT hw
    change Sum.elim (fun i => w (Sum.inl i)) y ∈ D at h
    convert h using 1
    funext i
    cases i with
    | inl i => rfl
    | inr j => exact congrFun hy j
  · rintro U ⟨y,T,hT,rfl⟩ V ⟨z,S,hS,rfl⟩ hne
    rw [Set.disjoint_left]
    rintro w ⟨ht,hy⟩ ⟨hs,hz⟩
    have h : y = z := hy.symm.trans hz
    rw [← h] at hS hne
    exact (Set.disjoint_left.mp ((hF y).disjoint T hT S hS
      (fun he => hne (congrArg (leftCylinder y) he)))) ht hs

theorem packing_pasteRight {D : Set (Word A (I ⊕ J))}
    {F : Word A I → Set (Set (Word A J))}
    (hF : ∀ x, PackingFamily η {y | Sum.elim x y ∈ D} (F x)) :
    PackingFamily η D (pasteRight F) := by
  constructor
  · rintro U ⟨x,T,hT,rfl⟩
    obtain ⟨W,rfl⟩ := (hF x).tile T hT
    refine ⟨fixLeft x W, ?_⟩
    ext w
    constructor
    · rintro ⟨hx,⟨u,hu⟩⟩
      refine ⟨u, ?_⟩
      rw [fixLeft_apply]
      funext i
      cases i with
      | inl i => exact (congrFun hx i).symm
      | inr j => exact congrFun hu j
    · rintro ⟨u,rfl⟩
      simp only [fixLeft_apply, rightCylinder, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
      exact ⟨trivial,⟨u,rfl⟩⟩
  · rintro U ⟨x,T,hT,rfl⟩ w ⟨hx, hw⟩
    have h := (hF x).inside T hT hw
    change Sum.elim x (fun j => w (Sum.inr j)) ∈ D at h
    convert h using 1
    funext i
    cases i with
    | inl i => exact congrFun hx i
    | inr j => rfl
  · rintro U ⟨x,T,hT,rfl⟩ V ⟨z,S,hS,rfl⟩ hne
    rw [Set.disjoint_left]
    rintro w ⟨hx,ht⟩ ⟨hz,hs⟩
    have h : x = z := hx.symm.trans hz
    rw [← h] at hS hne
    exact (Set.disjoint_left.mp ((hF x).disjoint T hT S hS
      (fun he => hne (congrArg (rightCylinder x) he)))) ht hs


/-- One step of the first-pure-block algorithm. The packing is chosen as a
function of the section itself, so identical sections get identical tiles. -/
theorem packing_step {η α I J : Type*} [Fintype α] [Nonempty α]
    [Fintype I] [Fintype J] (β : α) {δ e : ℝ} (he : 0 ≤ e)
    (hsmall : ∀ S : Set (Word α I), SubspaceFree η S → density S ≤ δ)
    (htail : ∀ R : Set (Word (Option α) J), Insensitive β R →
      ∃ G, PackingFamily η R G ∧ density (Residual R G) ≤ e)
    (D : Set (Word (Option α) (I ⊕ J))) (hD : Insensitive β D) :
    ∃ F, PackingFamily η D F ∧ density (Residual D F) ≤
      prob (fun x : Word (Option α) I => x ∈ Set.range (embedOld : Word α I → _)) * δ +
      (1 - prob (fun x : Word (Option α) I => x ∈ Set.range (embedOld : Word α I → _))) * e := by
  classical
  let Pure (x : Word (Option α) I) := x ∈ Set.range (embedOld : Word α I → _)
  let sectionL (y : Word (Option α) J) : Set (Word (Option α) I) :=
    {x | Sum.elim x y ∈ D}
  have hex (R : Set (Word (Option α) I)) :
      ∃ F, Insensitive β R → PackingFamily η R F ∧
        prob (fun u : Word α I => embedOld u ∈ Residual R F) ≤ δ := by
    by_cases h : Insensitive β R
    · obtain ⟨F,hF⟩ := one_block_packing β R h hsmall
      exact ⟨F, fun _ => hF⟩
    · exact ⟨∅, fun hh => (h hh).elim⟩
  choose select hs using hex
  have hins (y : Word (Option α) J) : Insensitive β (sectionL y) := by
    intro x x' h
    apply hD
    funext c
    cases c with
    | inl i => exact congrFun h i
    | inr j => rfl
  let F₁ := pasteLeft (fun y => select (sectionL y))
  have hF₁ : PackingFamily η D F₁ :=
    packing_pasteLeft (fun y => (hs _ (hins y)).1)
  let D₁ := Residual D F₁
  let sectionR (x : Word (Option α) I) : Set (Word (Option α) J) :=
    {y | Sum.elim x y ∈ D₁}
  have hinsR (x : Word (Option α) I) : Insensitive β (sectionR x) := by
    have hh := residual_tail_insensitive β D hD
      (fun R => {v | Covered (select R) v}) x
    convert hh using 1
    ext y
    simp [sectionR, D₁, Residual, F₁, sectionL]
  choose selectR hsR using htail
  let G (x : Word (Option α) I) := if Pure x then ∅ else selectR (sectionR x) (hinsR x)
  have hG (x : Word (Option α) I) : PackingFamily η (sectionR x) (G x) := by
    by_cases hp : Pure x
    · simpa [G,hp] using packing_empty η (sectionR x)
    · simpa [G,hp] using (hsR (sectionR x) (hinsR x)).1
  let F₂ := pasteRight G
  let E := Residual D₁ F₂
  refine ⟨F₁ ∪ F₂, packing_union hF₁ (packing_pasteRight hG), ?_⟩
  rw [residual_union]
  have hleft (y : Word (Option α) J) :
      prob (fun x => Sum.elim x y ∈ E ∧ Pure x) ≤ δ * prob Pure := by
    rw [prob_on_range embedOld embedOld_injective (fun x => Sum.elim x y ∈ E), mul_comm δ]
    apply mul_le_mul_of_nonneg_left _ (prob_nonneg Pure)
    apply le_trans _ (hs _ (hins y)).2
    apply mean_mono
    intro u
    by_cases h : Sum.elim (embedOld u) y ∈ E
    · have hmem : embedOld u ∈ Residual (sectionL y) (select (sectionL y)) := by
        have h₁ : Sum.elim (embedOld u) y ∈ D₁ := h.1
        exact ⟨h₁.1, fun hc => h₁.2 ((covered_pasteLeft _ _ _).mpr hc)⟩
      simp [indicator,h,hmem]
    · rw [show indicator (Sum.elim (embedOld u) y ∈ E) = 0 by simp [indicator,h]]
      exact indicator_nonneg _
  have hright (x : Word (Option α) I) (hp : ¬ Pure x) :
      prob (fun y => Sum.elim x y ∈ E) ≤ e := by
    have hh := (hsR (sectionR x) (hinsR x)).2
    convert hh using 1
    unfold density prob
    congr 1
    funext y
    congr 1
    apply propext
    simp [E, Residual, F₂, sectionR, G, hp]
  have h := block_error_from_sections Pure (fun x y => Sum.elim x y ∈ E) he hleft hright
  change density E ≤ _
  unfold density prob at h ⊢
  let equiv := (Equiv.sumArrowEquivProdArrow I J (Option α)).symm
  rw [← mean_equiv equiv (fun w => indicator (w ∈ E))]
  exact h


/-- Coordinate permutations preserve tiles, disjointness and error. -/
theorem packing_reindex {η A I J : Type*} [Fintype A] [Nonempty A] [Fintype I] [Fintype J]
    (e : I ≃ J) (D : Set (Word A J)) {F : Set (Set (Word A I))}
    (hF : PackingFamily η {w | (e.arrowCongr (Equiv.refl A)) w ∈ D} F) :
    ∃ G, PackingFamily η D G ∧
      density (Residual D G) =
        density (Residual {w | (e.arrowCongr (Equiv.refl A)) w ∈ D} F) := by
  classical
  let f := e.arrowCongr (Equiv.refl A)
  let G := {U : Set (Word A J) | ∃ T ∈ F, U = f.symm ⁻¹' T}
  have hcover (w : Word A J) : Covered G w ↔ Covered F (f.symm w) := by
    constructor
    · rintro ⟨U,⟨T,hT,rfl⟩,hw⟩
      exact ⟨T,hT,hw⟩
    · rintro ⟨T,hT,hw⟩
      exact ⟨f.symm ⁻¹' T,⟨T,hT,rfl⟩,hw⟩
  refine ⟨G, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro U ⟨T,hT,rfl⟩
    obtain ⟨W,rfl⟩ := hF.tile T hT
    let V : Subspace η A J := {
      idxFun j := W.idxFun (e.symm j)
      proper t := by obtain ⟨i,hi⟩ := W.proper t; exact ⟨e i, by simpa using hi⟩ }
    have hv (u : Word A η) : V u = f (W u) := by
      funext j
      rfl
    refine ⟨V, ?_⟩
    ext w
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨u, by rw [hv,hu,Equiv.apply_symm_apply]⟩
    · rintro ⟨u,rfl⟩
      exact ⟨u, by rw [hv, Equiv.symm_apply_apply]⟩
  · rintro U ⟨T,hT,rfl⟩ w hw
    have hh := hF.inside T hT hw
    change f (f.symm w) ∈ D at hh
    rwa [f.apply_symm_apply] at hh
  · rintro U ⟨T,hT,rfl⟩ V ⟨S,hS,rfl⟩ hne
    rw [Set.disjoint_left]
    intro w hw hv
    exact (Set.disjoint_left.mp (hF.disjoint T hT S hS
      (fun he => hne (congrArg (fun T => f.symm ⁻¹' T) he)))) hw hv
  · unfold density prob
    rw [← mean_equiv f]
    congr 1
    funext w
    congr 1
    apply propext
    change (f w ∈ D ∧ ¬ Covered G (f w)) ↔ (f w ∈ D ∧ ¬ Covered F w)
    rw [hcover, f.symm_apply_apply]

theorem insensitive_reindex {α I J : Type*} (e : I ≃ J) (β : α)
    {D : Set (Word (Option α) J)} (hD : Insensitive β D) :
    Insensitive β {w | (e.arrowCongr (Equiv.refl (Option α))) w ∈ D} := by
  intro x y h
  apply hD
  funext j
  exact congrFun h (e.symm j)

noncomputable def pureProbability (α I : Type*) [Fintype α] [Fintype I] : ℝ :=
  prob (fun x : Word (Option α) I => x ∈ Set.range (embedOld : Word α I → _))

theorem pureProbability_pos (α I : Type*) [Fintype α] [Nonempty α] [Fintype I] :
    0 < pureProbability α I := by
  classical
  unfold pureProbability
  rw [prob_eq_card]
  apply div_pos _ (by positivity)
  have h : (Finset.univ.filter (fun x : Word (Option α) I =>
      x ∈ Set.range (embedOld : Word α I → _))).Nonempty :=
    ⟨embedOld (fun _ => Classical.arbitrary α), by simp⟩
  exact_mod_cast h.card_pos

/-- Prepending one block changes a uniform tail error e to pδ + (1-p)e.
Reindexing once here lets us use this both qualitatively and quantitatively. -/
theorem packing_extend {η α I : Type} [Fintype α] [Nonempty α] [Fintype I]
    (β : α) {δ e : ℝ} (he : 0 ≤ e)
    (hsmall : ∀ S : Set (Word α I), SubspaceFree η S → density S ≤ δ)
    {N : ℕ} (htail : ∀ (R : Type) [Fintype R], N ≤ Fintype.card R →
      ∀ S : Set (Word (Option α) R), Insensitive β S →
      ∃ G, PackingFamily η S G ∧ density (Residual S G) ≤ e)
    (J : Type) [Fintype J] (hj : N + Fintype.card I ≤ Fintype.card J)
    (D : Set (Word (Option α) J)) (hD : Insensitive β D) :
    ∃ F, PackingFamily η D F ∧ density (Residual D F) ≤
      pureProbability α I * δ + (1 - pureProbability α I) * e := by
  classical
  let R := Fin (Fintype.card J - Fintype.card I)
  have hr : N ≤ Fintype.card R := by simp only [R,Fintype.card_fin]; omega
  have hcard : Fintype.card (I ⊕ R) = Fintype.card J := by
    simp only [Fintype.card_sum, Fintype.card_fin, R]
    omega
  let eqv := Fintype.equivOfCardEq hcard
  obtain ⟨F,hF,herr⟩ := packing_step β he hsmall (htail R hr) _ (insensitive_reindex eqv β hD)
  obtain ⟨G,hG,hGerr⟩ := packing_reindex eqv D hF
  refine ⟨G,hG, ?_⟩
  rw [hGerr]
  convert herr using 1
  · congr 1
    apply Subsingleton.elim
  · rfl

/-- Errors that work in all sufficiently large cubes, uniformly in the
identified letter and the insensitive set. -/
def admissibleErrors (α η : Type) [Fintype α] : Set ℝ :=
  {e | 0 ≤ e ∧ ∃ N : ℕ, ∀ (J : Type) [Fintype J], N ≤ Fintype.card J →
    ∀ (β : α) (D : Set (Word (Option α) J)), Insensitive β D →
    ∃ F, PackingFamily η D F ∧ density (Residual D F) ≤ e}

theorem improve_error {η α I : Type} [Fintype α] [Nonempty α] [Fintype I]
    {δ e : ℝ} (hδ : 0 ≤ δ)
    (hsmall : ∀ S : Set (Word α I), SubspaceFree η S → density S ≤ δ)
    (he : e ∈ admissibleErrors α η) :
    pureProbability α I * δ + (1 - pureProbability α I) * e ∈ admissibleErrors α η := by
  obtain ⟨he,N,htail⟩ := he
  have hp : pureProbability α I ≤ 1 := prob_le_one _
  refine ⟨add_nonneg (mul_nonneg (pureProbability_pos α I).le hδ)
    (mul_nonneg (sub_nonneg.mpr hp) he), N + Fintype.card I, ?_⟩
  intro J inst hj β
  exact packing_extend β he hsmall (fun R _ hr => htail R hr β) J hj

/-- An infimum argument avoids any iteration or choice of a number of blocks. -/
theorem inf_error_le {E : Set ℝ} (hE : E.Nonempty) (hb : BddBelow E)
    {p δ : ℝ} (hp : 0 < p) (hstep : ∀ e ∈ E, p * δ + (1-p) * e ∈ E) :
    sInf E ≤ δ := by
  by_contra! h
  have hgap := mul_pos hp (sub_pos.mpr h)
  obtain ⟨e,he,hclose⟩ := exists_lt_of_csInf_lt hE (lt_add_of_pos_right (sInf E) hgap)
  have hnew := csInf_le hb (hstep e he)
  linarith [mul_le_mul_of_nonneg_left (csInf_le hb he) hp.le]

/-- Lemma 3.3 in full: a uniform threshold depending only on the fixed
smaller-alphabet density bound, tile dimension and error. -/
theorem insensitive_tiling {η α I : Type} [Fintype α] [Nonempty α] [Fintype I]
    {ε : ℝ} (hε : 0 < ε)
    (hsmall : ∀ S : Set (Word α I), SubspaceFree η S → density S ≤ ε/2) :
    ∃ N : ℕ, ∀ (J : Type) [Fintype J], N ≤ Fintype.card J →
      ∀ (β : α) (D : Set (Word (Option α) J)), Insensitive β D →
      ∃ F, PackingFamily η D F ∧ density (Residual D F) ≤ ε := by
  have hE : (admissibleErrors α η).Nonempty :=
    ⟨1, zero_le_one, 0, fun _ _ _ _ D _ => ⟨∅, packing_empty η D, prob_le_one _⟩⟩
  have hb : BddBelow (admissibleErrors α η) := ⟨0, fun _ he => he.1⟩
  have hu := inf_error_le hE hb (pureProbability_pos α I)
    (fun _ he => improve_error (half_pos hε).le hsmall he)
  obtain ⟨e,⟨_,N,hN⟩,hlt⟩ := exists_lt_of_csInf_lt hE (hu.trans_lt (half_lt_self hε))
  refine ⟨N, ?_⟩
  intro J inst hj β D hD
  obtain ⟨F,hF,herr⟩ := hN J hj β D hD
  exact ⟨F,hF,herr.trans hlt.le⟩

end DensityHalesJewett
