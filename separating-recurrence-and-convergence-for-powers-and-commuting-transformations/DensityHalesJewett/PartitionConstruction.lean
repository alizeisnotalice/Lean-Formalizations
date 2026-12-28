module
public import DensityHalesJewett.BlockBounds
public import Mathlib.Data.Fintype.Sigma

@[expose] public section
namespace DensityHalesJewett
set_option maxHeartbeats 1500000
open Combinatorics
noncomputable local instance partitionDecEq {X : Type*} : DecidableEq X := Classical.decEq X

/-- Turn the packing of actual sets into an indexed family of variable words. -/
theorem packing_to_partition {η α J : Type} [Fintype η] [Fintype α] [Fintype J]
    {F : Set (Set (Word (Option α) J))}
    (hF : PackingFamily η Set.univ F) {ε : ℝ} (he : density (Residual Set.univ F) ≤ ε) :
    ∃ n : ℕ, ∃ T : Fin n → Subspace η (Option α) J,
      Partition T ε ∧ ∀ t, Set.range (T t) ∈ F := by
  classical
  let K := {S // S ∈ F}
  let : Fintype K := Fintype.ofFinite K
  let e := (Fintype.equivFin K).symm
  let W (s : K) : Subspace η (Option α) J := Classical.choose (hF.tile s.1 s.2)
  have hw (s : K) : s.1 = Set.range (W s) := Classical.choose_spec (hF.tile s.1 s.2)
  let T := fun t => W (e t)
  refine ⟨_, T, ⟨?_, ?_⟩, ?_⟩
  · intro ⟨t,u⟩ ⟨s,v⟩ h
    change T t u = T s v at h
    have hts : t = s := by
      by_contra ht
      have hh := hF.disjoint (e t).1 (e t).2 (e s).1 (e s).2
        (fun heq => ht (e.injective (Subtype.ext heq)))
      rw [hw,hw] at hh
      exact (Set.disjoint_left.mp hh) ⟨u,rfl⟩ ⟨v,h.symm⟩
    subst s
    exact Prod.ext rfl (subspace_injective (T t) h)
  · have eq : (fun x : Word (Option α) J => ¬ ∃ z : Fin (Fintype.card K) × Word (Option α) η,
        T z.1 z.2 = x) = (fun x => x ∈ Residual Set.univ F) := by
      funext x
      apply propext
      simp only [Residual, Set.mem_ofPred_eq, Set.mem_univ, true_and, Covered]
      apply not_congr
      constructor
      · rintro ⟨⟨t,u⟩,rfl⟩
        exact ⟨(e t).1,(e t).2,by rw [hw]; exact ⟨u,rfl⟩⟩
      · rintro ⟨S,hS,hx⟩
        let s : K := ⟨S,hS⟩
        have hx' : x ∈ Set.range (W s) := (hw s) ▸ hx
        obtain ⟨u,rfl⟩ := hx'
        exact ⟨(e.symm s,u), by simp [T]⟩
    rw [eq]
    exact he
  · intro t
    rw [show Set.range (T t) = (e t).1 from (hw (e t)).symm]
    exact (e t).2

/-- Tile both an insensitive set and its complement. -/
theorem partition_one {η α J : Type} [Fintype η] [Fintype α] [Fintype J]
    (D : Set (Word (Option α) J)) {ε : ℝ}
    (hpos : ∃ F, PackingFamily η D F ∧ density (Residual D F) ≤ ε)
    (hneg : ∃ G, PackingFamily η Dᶜ G ∧ density (Residual Dᶜ G) ≤ ε) :
    ∃ n : ℕ, ∃ T : Fin n → Subspace η (Option α) J, Partition T (ε+ε) ∧
      ∀ t, (∀ u, T t u ∈ D) ∨ (∀ u, T t u ∉ D) := by
  classical
  obtain ⟨F,hF,heF⟩ := hpos
  obtain ⟨G,hG,heG⟩ := hneg
  have hf : PackingFamily η (Set.univ : Set (Word (Option α) J)) F :=
    ⟨hF.tile, fun _ _ _ _ => Set.mem_univ _, hF.disjoint⟩
  have hg : PackingFamily η (Residual Set.univ F) G := by
    refine ⟨hG.tile, ?_, hG.disjoint⟩
    intro S hS x hx
    refine ⟨Set.mem_univ _, ?_⟩
    rintro ⟨U,hU,hu⟩
    exact hG.inside S hS hx (hF.inside U hU hu)
  have he : density (Residual Set.univ (F ∪ G)) ≤ ε+ε := by
    apply le_trans _ (add_le_add heF heG)
    unfold density prob
    rw [← mean_add]
    apply mean_mono
    intro x
    by_cases h : x ∈ Residual Set.univ (F ∪ G)
    · have hnotF : ¬ Covered F x := fun ⟨S,hS,hx⟩ => h.2 ⟨S,Or.inl hS,hx⟩
      have hnotG : ¬ Covered G x := fun ⟨S,hS,hx⟩ => h.2 ⟨S,Or.inr hS,hx⟩
      by_cases hd : x ∈ D
      · have hh : x ∈ Residual D F := ⟨hd,hnotF⟩
        by_cases h' : x ∈ Residual Dᶜ G <;> simp [indicator,h,hh,h']
      · have hh : x ∈ Residual Dᶜ G := ⟨hd,hnotG⟩
        by_cases h' : x ∈ Residual D F <;> simp [indicator,h,hh,h']
    · rw [show indicator (x ∈ Residual Set.univ (F ∪ G)) = 0 by simp [indicator,h]]
      exact add_nonneg (indicator_nonneg _) (indicator_nonneg _)
  obtain ⟨n,T,hT,hmem⟩ := packing_to_partition (packing_union hf hg) he
  refine ⟨n,T,hT,?_⟩
  intro t
  rcases hmem t with ht | ht
  · exact Or.inl (fun u => hF.inside _ ht ⟨u,rfl⟩)
  · exact Or.inr (fun u => hG.inside _ ht ⟨u,rfl⟩)


/-- Refine each tile independently, adding the two errors. The use of
equally-sized parameter cubes is built into the numerical tiling bound. -/
theorem partition_refine {η ζ α J : Type} [Fintype η] [Fintype ζ] [Fintype α] [Fintype J]
    {n : ℕ} (T : Fin n → Subspace η (Option α) J) {ε δ : ℝ} (hT : Partition T ε)
    (hδ : 0 ≤ δ) (m : Fin n → ℕ)
    (U : ∀ t, Fin (m t) → Subspace ζ (Option α) η)
    (hU : ∀ t, Partition (U t) δ) :
    ∃ k : ℕ, ∃ V : Fin k → Subspace ζ (Option α) J,
      Partition V (δ+ε) ∧ ∀ v, ∃ t i, V v = composeSpace (T t) (U t i) := by
  classical
  let K := Σ t : Fin n, Fin (m t)
  let e := (Fintype.equivFin K).symm
  let V := fun v => composeSpace (T (e v).1) (U (e v).1 (e v).2)
  have heval (v : Fin (Fintype.card K)) (u : Word (Option α) ζ) :
      V v u = T (e v).1 (U (e v).1 (e v).2 u) := composeSpace_apply _ _ _
  refine ⟨_, V, ⟨?_, ?_⟩, ?_⟩
  · intro ⟨v,u⟩ ⟨w,z⟩ h
    change V v u = V w z at h
    rw [heval,heval] at h
    have hh := hT.injective (a₁ := ((e v).1, U (e v).1 (e v).2 u))
      (a₂ := ((e w).1, U (e w).1 (e w).2 z)) h
    have ht : (e v).1 = (e w).1 := congrArg Prod.fst hh
    have htu : U (e v).1 (e v).2 u = U (e w).1 (e w).2 z := congrArg Prod.snd hh
    have haux (a b : K) (u z : Word (Option α) ζ) (ha : a.1 = b.1)
        (hb : U a.1 a.2 u = U b.1 b.2 z) : a = b ∧ u = z := by
      rcases a with ⟨a,i⟩
      rcases b with ⟨b,j⟩
      dsimp at ha hb
      subst b
      have hh := (hU a).injective (a₁ := (i,u)) (a₂ := (j,z)) hb
      exact ⟨congrArg (Sigma.mk a) (congrArg Prod.fst hh), congrArg Prod.snd hh⟩
    obtain ⟨hv,hu⟩ := haux _ _ _ _ ht htu
    exact Prod.ext (e.injective hv) hu
  · let C (x : Word (Option α) J) := ¬ ∃ z : Fin (Fintype.card K) × Word (Option α) ζ,
      V z.1 z.2 = x
    have hlocal (t : Fin n) : mean (fun u : Word (Option α) η => indicator (C (T t u))) ≤ δ := by
      apply le_trans _ (hU t).error
      apply mean_mono
      intro u
      by_cases h : C (T t u)
      · have hn : ¬ ∃ z : Fin (m t) × Word (Option α) ζ, U t z.1 z.2 = u := by
          rintro ⟨⟨i,z⟩,hz⟩
          apply h
          refine ⟨(e.symm ⟨t,i⟩,z),?_⟩
          rw [heval,e.apply_symm_apply,hz]
        simp [indicator,h,hn]
      · rw [show indicator (C (T t u)) = 0 by simp [indicator,h]]
        exact indicator_nonneg _
    have hb := tiling_bound (fun z : Fin n × Word (Option α) η => T z.1 z.2)
      hT.injective C (fun _ => False) hδ (fun _ _ h => h)
      (fun _ => Or.inr fun _ h => h) hlocal hT.error
    have hf : prob (fun _ : Word (Option α) J => False) = 0 := by
      simp [prob,indicator]
    rw [hf,sub_zero,mul_one] at hb
    exact hb
  · intro v
    exact ⟨(e v).1,(e v).2,rfl⟩


/-- The smaller-alphabet multidimensional density hypothesis, stated without
any reference to a theorem from mathlib. -/
def SmallSubspaces (α : Type) [Fintype α] : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ t : ℕ,
    ∀ S : Set (Word α (Fin t)), SubspaceFree (Fin d) S → density S ≤ ε

theorem partition_single_from_small {α η I : Type} [Fintype α] [Nonempty α]
    [Fintype η] [Fintype I] {ε : ℝ} (he : 0 < ε)
    (ht : ∀ S : Set (Word α I), SubspaceFree η S → density S ≤ ε/2/2) :
    ∃ N : ℕ, ∀ (J : Type) [Fintype J], N ≤ Fintype.card J →
      ∀ (β : α) (D : Set (Word (Option α) J)), Insensitive β D →
      ∃ n : ℕ, ∃ T : Fin n → Subspace η (Option α) J,
        Partition T ε ∧ ∀ t, (∀ u, T t u ∈ D) ∨ (∀ u, T t u ∉ D) := by
  obtain ⟨N,hN⟩ := insensitive_tiling_by_blocks (η := η) (α := α) (I := I)
    (show 0 < ε/2 by linarith) ht
  refine ⟨N,?_⟩
  intro J inst hJ β D hD
  obtain ⟨n,T,hT,hconst⟩ := partition_one (η := η) (α := α) (J := J) (ε := ε/2) D
    (hN J hJ β D hD) (hN J hJ β Dᶜ (insensitive_compl hD))
  rw [show ε/2+ε/2 = ε by ring] at hT
  exact ⟨n,T,hT,hconst⟩

theorem partition_single_available {α : Type} [Fintype α] [Nonempty α]
    (hs : SmallSubspaces α) (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ (J : Type) [Fintype J], N ≤ Fintype.card J →
      ∀ (β : α) (D : Set (Word (Option α) J)), Insensitive β D →
      ∃ n : ℕ, ∃ T : Fin n → Subspace (Fin d) (Option α) J,
        Partition T ε ∧ ∀ t, (∀ u, T t u ∈ D) ∨ (∀ u, T t u ∉ D) := by
  obtain ⟨t,ht⟩ := hs d (ε/2/2) (by linarith)
  apply partition_single_from_small (I := Fin t) he
  intro S hS
  convert ht S hS using 1
  congr 1
  apply Subsingleton.elim

/-- Lemma 3.4: simultaneous partitioning. Induct on the list of letters and
choose the intermediate tile dimension before the ambient dimension. -/
theorem partition_list {α : Type} [Fintype α] [Nonempty α]
    (hs : SmallSubspaces α) (bs : List α) (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ (J : Type) [Fintype J], N ≤ Fintype.card J →
      ∀ D : α → Set (Word (Option α) J), (∀ β ∈ bs, Insensitive β (D β)) →
      ∃ n : ℕ, ∃ T : Fin n → Subspace (Fin d) (Option α) J,
        Partition T ε ∧ ∀ t β, β ∈ bs →
          (∀ u, T t u ∈ D β) ∨ (∀ u, T t u ∉ D β) := by
  classical
  induction bs generalizing d ε with
  | nil =>
    obtain ⟨N,hN⟩ := partition_single_available hs d he
    refine ⟨N,?_⟩
    intro J inst hJ D hD
    obtain ⟨n,T,hT,_⟩ := hN J hJ (Classical.arbitrary α) Set.univ (by
      intro x y _; simp)
    exact ⟨n,T,hT,by simp⟩
  | cons β bs ih =>
    obtain ⟨h,hh⟩ := partition_single_available hs d (show 0 < ε/2 by linarith)
    obtain ⟨N,hN⟩ := ih h (show 0 < ε/2 by linarith)
    refine ⟨N,?_⟩
    intro J inst hJ D hD
    obtain ⟨n,T,hT,hconst⟩ := hN J hJ D (fun γ hγ => hD γ (List.mem_cons_of_mem _ hγ))
    have hlocal (t : Fin n) : ∃ m : ℕ, ∃ U : Fin m → Subspace (Fin d) (Option α) (Fin h),
        Partition U (ε/2) ∧ ∀ i, (∀ u, T t (U i u) ∈ D β) ∨
          (∀ u, T t (U i u) ∉ D β) :=
      hh (Fin h) (by simp) β {v | T t v ∈ D β}
        (insensitive_pullback (T t) (hD β (by simp)))
    choose m U hU hUc using hlocal
    obtain ⟨k,V,hV,hVc⟩ := partition_refine T hT (show 0 ≤ ε/2 by linarith) m U hU
    rw [show ε/2+ε/2 = ε by ring] at hV
    refine ⟨k,V,hV,?_⟩
    intro v γ hγ
    obtain ⟨t,i,hvi⟩ := hVc v
    rw [hvi]
    rcases List.mem_cons.mp hγ with rfl | hm
    · simpa only [composeSpace_apply] using hUc t i
    · rcases hconst t γ hm with hp | hn
      · exact Or.inl (fun u => by simpa only [composeSpace_apply] using hp (U t i u))
      · exact Or.inr (fun u => by simpa only [composeSpace_apply] using hn (U t i u))

theorem partition_all {α : Type} [Fintype α] [Nonempty α]
    (hs : SmallSubspaces α) (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ (J : Type) [Fintype J], N ≤ Fintype.card J →
      ∀ D : α → Set (Word (Option α) J), (∀ β, Insensitive β (D β)) →
      ∃ n : ℕ, ∃ T : Fin n → Subspace (Fin d) (Option α) J,
        Partition T ε ∧ ∀ t β, (∀ u, T t u ∈ D β) ∨ (∀ u, T t u ∉ D β) := by
  classical
  obtain ⟨N,hN⟩ := partition_list hs (Finset.univ : Finset α).toList d he
  refine ⟨N,?_⟩
  intro J inst hJ D hD
  obtain ⟨n,T,hT,hconst⟩ := hN J hJ D (fun β _ => hD β)
  exact ⟨n,T,hT,fun t β => hconst t β (by simp)⟩

end DensityHalesJewett
