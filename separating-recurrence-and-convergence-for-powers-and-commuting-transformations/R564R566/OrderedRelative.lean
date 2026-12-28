module
public import R564R566.OrderedIsolation
@[expose] public section
noncomputable section
open scoped commutatorElement
namespace PTZ.R564R566

theorem relative_pair_lift_commutator {I F A : Type*} [Group F] [CommGroup A]
    {G : I → Type*} [∀ i,Group (G i)] [DecidableEq I]
    (π : ∀ i,F→*G i) (lab : F→*A) {i j : I} {J : Finset I}
    {H H₂ : Subgroup (G i)} {K : Subgroup F}
    (hK : K ≤ vanishing π J) (hH : H ≤ K.map (π i))
    (hPair : ∀ y ∈ H₂,∃ v : F, π i v=y ∧ π j v=1) :
    ⁅H, H₂⁆ ≤ (vanishingLabeled π lab (insert j J)).map (π i) := by
  apply Subgroup.commutator_le.mpr
  intro a ha b hb
  rcases hH ha with ⟨u,hu,rfl⟩
  obtain ⟨v,hvi,hvj⟩ := hPair b hb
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
theorem relative_isolate_lcs {I F A : Type*} [Group F] [CommGroup A]
    {G : I → Type*} [∀ i,Group (G i)] [DecidableEq I]
    (π : ∀ i,F→*G i) (lab : F→*A) (K : ∀ i,Subgroup (G i)) (i : I)
    (hPair : ∀ j≠i,∀ y ∈ K i,∃ v : F, π i v=y ∧ π j v=1)
    (J : Finset I) (hi : i∉J) (hJ : 2≤J.card) :
    (K i).lowerCentralSeries (J.card-1) ≤ (vanishingLabeled π lab J).map (π i) := by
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
      have hSurj : K i ≤ (vanishing π J).map (π i) := by
        intro y hy
        obtain ⟨v,hv,hlv⟩ := hPair l hli y hy
        refine ⟨v,?_,hv⟩
        apply (vanishing_mem π J v).mpr
        rw [hJ']
        intro q hq
        have hq' := Finset.mem_singleton.mp hq
        subst q; exact hlv
      rw [hOne]
      exact relative_pair_lift_commutator π lab (K:=vanishing π J) le_rfl hSurj (hPair j hji)
    · have hLarge : 2≤J.card := by omega
      have hlcs := ih hi' hLarge
      have hsub : vanishingLabeled π lab J ≤ vanishing π J := inf_le_left
      have he := relative_pair_lift_commutator π lab hsub hlcs (hPair j hji)
      have hIndex : J.card+1-1 = (J.card-1)+1 := by omega
      rw [hIndex]
      exact he

theorem relative_isolate_column {I F A : Type*} [Group F] [CommGroup A]
    {G : I → Type*} [∀ i,Group (G i)] [DecidableEq I] [Fintype I]
    (π : ∀ i,F→*G i) (lab : F→*A) (K : ∀ i,Subgroup (G i)) (i : I) (hI : 3≤Fintype.card I)
    (hPair : ∀ j≠i,∀ y ∈ K i,∃ v : F, π i v=y ∧ π j v=1)
    {y : G i} (hy : y∈(K i).lowerCentralSeries (Fintype.card I-2)) :
    ∃ v : F,π i v=y ∧ (∀ j≠i,π j v=1) ∧ lab v=1 := by
  classical
  let J : Finset I := Finset.univ.erase i
  have hJ : J.card=Fintype.card I-1 := by simp [J]
  have hle : 2≤J.card := by omega
  have hnot : i∉J := by simp [J]
  have h := relative_isolate_lcs π lab K i hPair J hnot hle
  have hidx : J.card-1=Fintype.card I-2 := by omega
  rw [hidx] at h
  rcases h hy with ⟨v,hv,he⟩
  have hv' := (vanishingLabeled_mem π lab J v).mp hv
  exact ⟨v,he,fun j hj=>hv'.1 j (by simp [J,hj]),hv'.2⟩

-- Correct the columns one by one. The label is unchanged by each correction.
theorem relative_vanish_all_columns {I F A : Type*} [Group F] [CommGroup A]
    {G : I → Type*} [∀ i,Group (G i)] [DecidableEq I] [Fintype I]
    (π : ∀ i,F→*G i) (lab : F→*A) (K : ∀ i,Subgroup (G i)) (hI : 3≤Fintype.card I)
    (hPair : ∀ i j : I,j≠i→∀ y ∈ K i,∃ v : F,π i v=y ∧ π j v=1)
    (w : F) (hw : ∀ i,π i w∈(K i).lowerCentralSeries (Fintype.card I-2)) :
    ∃ v : F,(∀ i,π i v=1) ∧ lab v=lab w := by
  classical
  obtain ⟨v,hv,hLab,hDeep⟩ : ∃ v : F,(∀ i∈Finset.univ,π i v=1) ∧ lab v=lab w ∧
      (∀ i,π i v∈(K i).lowerCentralSeries (Fintype.card I-2)) := by
    have claim : ∀ J : Finset I,∃ v : F,(∀ i∈J,π i v=1) ∧ lab v=lab w ∧
        (∀ i,π i v∈(K i).lowerCentralSeries (Fintype.card I-2)) := by
      intro J
      induction J using Finset.induction_on with
      | empty => exact ⟨w,by simp, rfl,hw⟩
      | @insert i J hi ih =>
        obtain ⟨v,hv,hLab,hDeep⟩ := ih
        obtain ⟨u,hu,hTr,hZero⟩ := relative_isolate_column π lab K i hI (hPair i)
          (((K i).lowerCentralSeries _).inv_mem (hDeep i))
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
