module
public import R564R566.FreeCentralDoubling
@[expose] public section
noncomputable section
open scoped commutatorElement
namespace PTZ.R564R566

def vanishing {I F : Type*} [Group F] {G : I → Type*} [∀ i,Group (G i)]
    (π : ∀ i,F→*G i) (J : Finset I) : Subgroup F where
  carrier := {w | ∀ j ∈ J,π j w=1}
  one_mem' := by simp
  mul_mem' := by intro x y hx hy j hj; rw [map_mul,hx j hj,hy j hj,mul_one]
  inv_mem' := by intro x hx j hj; rw [map_inv,hx j hj,inv_one]

theorem vanishing_mem {I F : Type*} [Group F] {G : I → Type*} [∀ i,Group (G i)]
    (π : ∀ i,F→*G i) (J : Finset I) (w : F) :
    w ∈ vanishing π J ↔ ∀ j∈J,π j w=1 := Iff.rfl

def vanishingLabeled {I F A : Type*} [Group F] [CommGroup A]
    {G : I → Type*} [∀ i,Group (G i)] (π : ∀ i,F→*G i) (lab : F→*A) (J : Finset I) :
    Subgroup F := (vanishing π J) ⊓ lab.ker

theorem vanishingLabeled_mem {I F A : Type*} [Group F] [CommGroup A]
    {G : I → Type*} [∀ i,Group (G i)] (π : ∀ i,F→*G i) (lab : F→*A) (J : Finset I) (w : F) :
    w ∈ vanishingLabeled π lab J ↔ (∀ j∈J,π j w=1) ∧ lab w=1 := Iff.rfl

theorem pair_lift_commutator {I F A : Type*} [Group F] [CommGroup A]
    {G : I → Type*} [∀ i,Group (G i)] [DecidableEq I]
    (π : ∀ i,F→*G i) (lab : F→*A) {i j : I} {J : Finset I}
    {H : Subgroup (G i)} {K : Subgroup F}
    (hK : K ≤ vanishing π J) (hH : H ≤ K.map (π i))
    (hPair : ∀ y : G i,∃ v : F, π i v=y ∧ π j v=1) :
    ⁅H, (⊤ : Subgroup (G i))⁆ ≤ (vanishingLabeled π lab (insert j J)).map (π i) := by
  apply Subgroup.commutator_le.mpr
  intro a ha b hb
  rcases hH ha with ⟨u,hu,rfl⟩
  obtain ⟨v,hvi,hvj⟩ := hPair b
  refine ⟨⁅u,v⁆,?_,by rw [map_commutatorElement,hvi]⟩
  apply (vanishingLabeled_mem π lab (insert j J) ⁅u,v⁆).mpr
  constructor
  · intro l hl
    rcases Finset.mem_insert.mp hl with rfl|hl
    · rw [map_commutatorElement,hvj]; simp
    · rw [map_commutatorElement,(vanishing_mem π J u).mp (hK hu) l hl]; simp
  · rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)

-- Each other column can be killed separately. A nested commutator then kills
-- all other columns simultaneously and has zero additive label.
theorem isolate_lcs {I F A : Type*} [Group F] [CommGroup A]
    {G : I → Type*} [∀ i,Group (G i)] [DecidableEq I]
    (π : ∀ i,F→*G i) (lab : F→*A) (i : I)
    (hPair : ∀ j≠i,∀ y : G i,∃ v : F, π i v=y ∧ π j v=1)
    (J : Finset I) (hi : i∉J) (hJ : 2≤J.card) :
    freeLC (G i) (J.card-1) ≤ (vanishingLabeled π lab J).map (π i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp at hJ
  | @insert j J hj ih =>
    have hji : j≠i := fun h => hi (Finset.mem_insert.mpr (Or.inl h.symm))
    have hi' : i∉J := fun h => hi (Finset.mem_insert_of_mem h)
    rw [Finset.card_insert_of_notMem hj] at hJ ⊢
    have hne : J.Nonempty := Finset.card_pos.mp (by omega)
    by_cases hOne : J.card=1
    · obtain ⟨l,hl⟩ := hne
      have hli : l≠i := fun h => hi' (h ▸ hl)
      have hJ' : J={l} := by
        obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hOne
        rw [ha] at hl ⊢
        rw [Finset.mem_singleton.mp hl]
      have hSurj : (⊤ : Subgroup (G i)) ≤ (vanishing π J).map (π i) := by
        intro y hy
        obtain ⟨v,hv,hlv⟩ := hPair l hli y
        refine ⟨v,?_,hv⟩
        apply (vanishing_mem π J v).mpr
        rw [hJ']
        intro q hq
        have hq' := Finset.mem_singleton.mp hq
        subst q; exact hlv
      rw [hOne]
      exact pair_lift_commutator π lab (K:=vanishing π J) le_rfl hSurj (hPair j hji)
    · have hLarge : 2≤J.card := by omega
      have hlcs := ih hi' hLarge
      have hsub : vanishingLabeled π lab J ≤ vanishing π J := inf_le_left
      have he := pair_lift_commutator π lab hsub hlcs (hPair j hji)
      have hIndex : J.card+1-1 = (J.card-1)+1 := by omega
      rw [hIndex]
      exact he

theorem isolate_column {I F A : Type*} [Group F] [CommGroup A]
    {G : I → Type*} [∀ i,Group (G i)] [DecidableEq I] [Fintype I]
    (π : ∀ i,F→*G i) (lab : F→*A) (i : I) (hI : 3≤Fintype.card I)
    (hPair : ∀ j≠i,∀ y : G i,∃ v : F, π i v=y ∧ π j v=1)
    {y : G i} (hy : y∈freeLC (G i) (Fintype.card I-2)) :
    ∃ v : F,π i v=y ∧ (∀ j≠i,π j v=1) ∧ lab v=1 := by
  classical
  let J : Finset I := Finset.univ.erase i
  have hJ : J.card=Fintype.card I-1 := by simp [J]
  have hle : 2≤J.card := by omega
  have hnot : i∉J := by simp [J]
  have h := isolate_lcs π lab i hPair J hnot hle
  have hidx : J.card-1=Fintype.card I-2 := by omega
  rw [hidx] at h
  rcases h hy with ⟨v,hv,he⟩
  have hv' := (vanishingLabeled_mem π lab J v).mp hv
  exact ⟨v,he,fun j hj=>hv'.1 j (by simp [J,hj]),hv'.2⟩

-- Correct the columns one by one. The label is unchanged by each correction.
theorem vanish_all_columns {I F A : Type*} [Group F] [CommGroup A]
    {G : I → Type*} [∀ i,Group (G i)] [DecidableEq I] [Fintype I]
    (π : ∀ i,F→*G i) (lab : F→*A) (hI : 3≤Fintype.card I)
    (hPair : ∀ i j : I,j≠i→∀ y : G i,∃ v : F,π i v=y ∧ π j v=1)
    (w : F) (hw : ∀ i,π i w∈freeLC (G i) (Fintype.card I-2)) :
    ∃ v : F,(∀ i,π i v=1) ∧ lab v=lab w := by
  classical
  obtain ⟨v,hv,hLab,hDeep⟩ : ∃ v : F,(∀ i∈Finset.univ,π i v=1) ∧ lab v=lab w ∧
      (∀ i,π i v∈freeLC (G i) (Fintype.card I-2)) := by
    have claim : ∀ J : Finset I,∃ v : F,(∀ i∈J,π i v=1) ∧ lab v=lab w ∧
        (∀ i,π i v∈freeLC (G i) (Fintype.card I-2)) := by
      intro J
      induction J using Finset.induction_on with
      | empty => exact ⟨w,by simp, rfl,hw⟩
      | @insert i J hi ih =>
        obtain ⟨v,hv,hLab,hDeep⟩ := ih
        obtain ⟨u,hu,hTr,hZero⟩ := isolate_column π lab i hI (hPair i)
          ((freeLC (G i) _).inv_mem (hDeep i))
        refine ⟨v*u,?_,by rw [map_mul,hLab,hZero,mul_one],?_⟩
        · intro j hj
          by_cases hji : j=i
          · subst j; rw [map_mul,hu,mul_inv_cancel]
          · rw [map_mul,hv j ((Finset.mem_insert.mp hj).resolve_left hji),hTr j hji,mul_one]
        · intro j
          by_cases hji : j=i
          · subst j; rw [map_mul,hu,mul_inv_cancel]; exact Subgroup.one_mem _
          · rw [map_mul,hTr j hji,mul_one]; exact hDeep j
    exact claim Finset.univ
  exact ⟨v,fun i=>hv i (Finset.mem_univ _),hLab⟩

end PTZ.R564R566
