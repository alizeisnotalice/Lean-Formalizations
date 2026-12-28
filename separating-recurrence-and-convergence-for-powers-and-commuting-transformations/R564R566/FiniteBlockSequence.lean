module
public import R564R566.SingleBlockCodes
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Set
namespace PTZ.R564R566

def positiveBlockCodes (m P:ℕ → ℕ) (S:∀j,Finset (Fin (m j) → ℤ)) (j:ℕ) : Finset ℕ :=
  ((S j).filter fun h=>0 < blockLinearCode m P j h).image fun h=>(blockLinearCode m P j h).toNat

theorem positiveBlockCodes_mem (m P:ℕ → ℕ) (S:∀j,Finset (Fin (m j) → ℤ)) (j n:ℕ) :
    n∈positiveBlockCodes m P S j ↔ ∃ h∈S j,0 < blockLinearCode m P j h ∧ (n:ℤ)=blockLinearCode m P j h := by
  unfold positiveBlockCodes
  constructor
  · intro hn
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hn
    obtain ⟨hs,hp⟩ := mem_filter.mp hh
    exact ⟨h,hs,hp,Int.toNat_of_nonneg hp.le⟩
  · rintro ⟨h,hs,hp,he⟩
    refine mem_image.mpr ⟨h,mem_filter.mpr ⟨hs,hp⟩,?_⟩
    omega

theorem positiveBlockCodes_card (m P:ℕ → ℕ) (S:∀j,Finset (Fin (m j) → ℤ)) (j:ℕ) :
    (positiveBlockCodes m P S j).card ≤ (S j).card :=
  card_image_le.trans (card_filter_le _ _)

theorem positiveBlockCodes_nonempty (m:ℕ → ℕ) (S:∀j,Finset (Fin (m j) → ℤ)) (h0:∀j,0∈S j)
    (hSym:∀j h,h∈S j →  -h∈S j) (b:ℕ → ℕ) (P₀:ℕ) (hP:0 < P₀)
    (hb:∀i,4*universalDigitBound m S i+1 < b i)
    (j:ℕ) (hn:∃h∈S j,h≠0) :
    (positiveBlockCodes m (radixPos b P₀) S j).Nonempty := by
  obtain ⟨h,hh,hne⟩ := hn
  have hCode : blockLinearCode m (radixPos b P₀) j h≠0 := by
    intro he
    apply hne
    apply single_code_injective m S h0 b P₀ hP hb hh (h0 j)
    simpa using he
  rcases lt_or_gt_of_ne hCode with hn|hp
  · let v := -h
    have hv : 0 < blockLinearCode m (radixPos b P₀) j v := by rw [show v= -h by rfl,map_neg]; omega
    exact ⟨_,(positiveBlockCodes_mem m _ S j _).mpr
      ⟨v,hSym j h hh,hv,Int.toNat_of_nonneg hv.le⟩⟩
  · exact ⟨_,(positiveBlockCodes_mem m _ S j _).mpr ⟨h,hh,hp,Int.toNat_of_nonneg hp.le⟩⟩

def countedDigits (m:ℕ → ℕ) (S:∀j,Finset (Fin (m j) → ℤ)) (k:ℕ) : ℕ :=
    ∑j∈range (k+1),(S j).card

theorem countedDigits_mono (m:ℕ → ℕ) (S:∀j,Finset (Fin (m j) → ℤ)) : Monotone (countedDigits m S) := by
  intro j k hjk
  exact sum_le_sum_of_subset (range_mono (by omega))

def gapRequest (m:ℕ → ℕ) (S:∀j,Finset (Fin (m j) → ℤ)) (F:ℕ → ℕ) (i:ℕ) : ℕ :=
    2*((range (countedDigits m S i+2)).sup F)+1

theorem offset_ge_block (m:ℕ → ℕ) (hm:∀j,0 < m j) (k:ℕ) :
    k ≤ blockOffset m k := by
  induction k with
  | zero => simp [blockOffset]
  | succ k ih => rw [blockOffset_succ]; have h:=hm k; omega

theorem gapRequest_bound (m:ℕ → ℕ) (S:∀j,Finset (Fin (m j) → ℤ)) (hm:∀j,0 < m j) (F:ℕ → ℕ)
    (k a:ℕ) (ha:a ≤ countedDigits m S k+1) :
    2*F a ≤ gapRequest m S F (blockOffset m k) := by
  have hmono := countedDigits_mono m S (offset_ge_block m hm k)
  have hS : F a  ≤  (range (countedDigits m S (blockOffset m k)+2)).sup F :=
    le_sup (f:=F) (mem_range.mpr (by omega))
  unfold gapRequest
  omega

theorem positive_blocks_order (m:ℕ → ℕ) (S:∀j,Finset (Fin (m j) → ℤ)) (h0:∀j,0∈S j)
    (b:ℕ → ℕ) (P₀:ℕ) (hP:0 < P₀) (hb:∀i,4*universalDigitBound m S i+1 < b i)
    {j k n q:ℕ} (hjk:j < k) (hn:n∈positiveBlockCodes m (radixPos b P₀) S j)
    (hq:q∈positiveBlockCodes m (radixPos b P₀) S k) :
    n < q := by
  obtain ⟨u,hu,hup,heu⟩ := (positiveBlockCodes_mem m _ S j n).mp hn
  obtain ⟨v,hv,hvp,hev⟩ := (positiveBlockCodes_mem m _ S k q).mp hq
  have h := single_later_gap m S h0 b P₀ hP hb hjk hv hu hvp 0 (by omega)
  omega

theorem positive_blocks_gap (m:ℕ → ℕ) (S:∀j,Finset (Fin (m j) → ℤ)) (h0:∀j,0∈S j)
    (b:ℕ → ℕ) (P₀:ℕ) (hP:0 < P₀) (hb:∀i,4*universalDigitBound m S i+1 < b i)
    {j k n q:ℕ} (hjk:j ≤ k) (hn:n∈positiveBlockCodes m (radixPos b P₀) S j)
    (hq:q∈positiveBlockCodes m (radixPos b P₀) S k) (hstrict:n < q)
    (D:ℕ) (hGap:2*D ≤ radixPos b P₀ (blockOffset m k)) :
    D < q-n := by
  obtain ⟨u,hu,hup,heu⟩ := (positiveBlockCodes_mem m _ S j n).mp hn
  obtain ⟨v,hv,hvp,hev⟩ := (positiveBlockCodes_mem m _ S k q).mp hq
  rcases lt_or_eq_of_le hjk with hlt|rfl
  · have h := single_later_gap m S h0 b P₀ hP hb hlt hv hu hvp D hGap
    omega
  · have h := single_same_gap m S h0 b P₀ hP hb hv hu (by omega) D hGap
    omega

theorem positive_block_initial_gap (m:ℕ → ℕ) (S:∀j,Finset (Fin (m j) → ℤ)) (h0:∀j,0∈S j)
    (b:ℕ → ℕ) (P₀:ℕ) (hP:0 < P₀) (hb:∀i,4*universalDigitBound m S i+1 < b i)
    {k q:ℕ} (hq:q∈positiveBlockCodes m (radixPos b P₀) S k)
    (D:ℕ) (hGap:2*D ≤ radixPos b P₀ (blockOffset m k)) : D < q := by
  obtain ⟨v,hv,hvp,hev⟩ := (positiveBlockCodes_mem m _ S k q).mp hq
  have h := single_same_gap m S h0 b P₀ hP hb hv (h0 k) (by simpa using hvp) D hGap
  rw [map_zero,sub_zero] at h
  omega

def blockUnion (B:ℕ → Finset ℕ) : Set ℕ := {n | ∃j,n∈B j}

theorem blockUnion_infinite (B:ℕ → Finset ℕ) (hNe:∀j,(B j).Nonempty)
    (hOrd:∀j k,j < k  →  ∀n∈B j,∀q∈B k,n < q) :
    (blockUnion B).Infinite := by
  choose b hb using hNe
  have h : StrictMono b := fun j k hjk=>hOrd j k hjk _ (hb j) _ (hb k)
  exact (Set.infinite_range_of_injective h.injective).mono (by rintro _ ⟨j,rfl⟩;exact ⟨j,hb j⟩)

theorem block_rank_bound (B:ℕ → Finset ℕ) (hOrd:∀j k,j < k  →  ∀n∈B j,∀q∈B k,n < q)
    (r:ℕ → ℕ) (hr:StrictMono r) (hMem:∀i,r i∈blockUnion B)
    {i k:ℕ} (hk:r i∈B k) :
    i+1 ≤ ∑ j∈range (k+1),(B j).card := by
  classical
  let T := (range (k+1)).biUnion B
  have hh : (range (i+1)).image r ⊆ T := by
    intro n hn
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hn
    obtain ⟨j,hj⟩ := hMem l
    have hle : l ≤ i := by have :=mem_range.mp hl; omega
    have hjk : j ≤ k := by
      by_contra! hkj
      exact (not_lt_of_ge (hr.monotone hle)) (hOrd k j hkj _ hk _ hj)
    exact mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),hj⟩
  have hc := Finset.card_le_card hh
  rw [Finset.card_image_of_injective _ hr.injective,card_range] at hc
  exact hc.trans (card_biUnion_le)

end PTZ.R564R566
