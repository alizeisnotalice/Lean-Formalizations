module
public import R564R566.RecurrenceAssemblyAux
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset MeasureTheory Set
namespace PTZ.R564R566

universe u

/-- Original Theorem 2.1: one increasing sequence, finite successive nonempty
blocks, every power-pattern recurrence uniformly in all probability systems,
and one jointly ergodic commuting action forbidding both signed corners.
The sequence is indexed from 0, so its first and successor gap requests
are F(1) and F(j+1), exactly the one-based manuscript convention. -/
theorem manuscript_recurrence_separation (β:ℝ) (hβ:0 < β) (hβ1:β < 1/12) (F:ℕ → ℕ) :
    ∃ r:ℕ → ℕ,∃ B:ℕ → Finset ℕ,StrictMono r ∧ F 1 < r 0 ∧ (∀j,F (j+1) < r (j+1)-r j) ∧
      (∀j,(B j).Nonempty) ∧ (∀j k,j < k → ∀n∈B j,∀q∈B k,n < q) ∧ Set.range r=blockUnion B ∧
      (∀ k≥1,∀ δ:ℝ,0 < δ → δ≤1 → ∃ c:ℝ,0 < c ∧ ∃ J:ℕ,∀ j≥J,
        ∀ {Ω:Type u} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
        (V:ProbabilityAction ℤ Ω μ) (A:Set Ω),MeasurableSet A → δ≤μ.real A → 
        ∃ n∈B j,c≤actionRec V A (fun i:Fin (k+1)=>(i.val:ℤ)) (n:ℤ)) ∧
      (∃ν:ProbabilityMeasure EventSymbolSpace,
        (∀h:ℤ×ℤ,MeasurePreserving (planeShift h) (ν:Measure EventSymbolSpace) ν) ∧ JointErgodic ν ∧
        β≤(ν:Measure EventSymbolSpace).real originEvent ∧
        ∀ n:ℤ,(∃j,n=(r j:ℤ) ∨ n=-(r j:ℤ)) → 
          (ν:Measure EventSymbolSpace) (originEvent ∩ planeShift (n,0) ⁻¹' originEvent ∩
            planeShift (0,n) ⁻¹' originEvent)=0) := by
  classical
  obtain ⟨w,ε,hw,hw1,hε,hArea⟩ := choose_hexagon_parameters hβ hβ1
  obtain ⟨C,hC⟩ := rec_constant_choice.{u}
  let G : ∀j,RecurrenceBlock.{u} w (j+2) C :=
    fun j=>(exists_recurrence_block C hC w hw hw1 (j+2) (by omega)).some
  let m : ℕ → ℕ := fun j=>(G j).m
  let S : ∀j,Finset (Fin (m j) → ℤ) := fun j=>(G j).digits
  let A : CircleBlockFunctions m := fun j=>(G j).A
  let D : CircleBlockFunctions m := fun j=>(G j).B
  let q : CircleBlockLabels m := fun j=>(G j).label
  have h0 : ∀j,0∈S j := fun j=>(G j).zero_mem
  have hSym : ∀j h,h∈S j →  -h∈S j := fun j h hh=>(G j).symm h hh
  have hCirc : BlockCircuit m S A D q := fun j h hh x y=>(G j).circuit h hh x y
  have hq0 : ∀j,q j 0=0 := blockCircuit_zero m S A D q hCirc h0
  have hm : ∀j,0 < m j := fun j=>recBlock_dim_pos (G j)
  have hnon : ∀j,∃h∈S j,h≠0 := fun j=>recBlock_nonzero (G j)
  let f := gapRequest m S F
  obtain ⟨b,P₀,hP,hb,hF,hInj,⟨ν,hInv,hMass,hCorner⟩,_⟩ :=
    lemma_mixed_radix_embedding m S h0 A D q hCirc f w ε hw hw1 hε
  let P := radixPos b P₀
  let B : ℕ → Finset ℕ := positiveBlockCodes m P S
  have hBne : ∀j,(B j).Nonempty :=
    fun j=>positiveBlockCodes_nonempty m S h0 hSym b P₀ hP hb j (hnon j)
  have hOrd : ∀j k,j < k → ∀n∈B j,∀q∈B k,n < q :=
    fun j k hjk n hn q hq=>positive_blocks_order m S h0 b P₀ hP hb hjk hn hq
  have hInf : (blockUnion B).Infinite := blockUnion_infinite B hBne hOrd
  let r := Nat.nth (fun n=>n∈blockUnion B)
  have hr : StrictMono r := Nat.nth_strictMono hInf
  have hMem : ∀i,r i∈blockUnion B := Nat.nth_mem_of_infinite hInf
  have hRange : Set.range r=blockUnion B := Nat.range_nth_of_infinite hInf
  have hGap : ∀ k a,a≤countedDigits m S k+1 → 2*F a≤P (blockOffset m k) := by
    intro k a ha
    exact (gapRequest_bound m S hm F k a ha).trans (hF _).le
  refine ⟨r,B,hr,?_,?_,hBne,hOrd,hRange,?_,?_⟩
  · obtain ⟨k,hk⟩ := hMem 0
    exact positive_block_initial_gap m S h0 b P₀ hP hb hk (F 1) (hGap k 1 (by omega))
  · intro i
    obtain ⟨j,hj⟩ := hMem i
    obtain ⟨k,hk⟩ := hMem (i+1)
    have hstrict := hr (show i < i+1 by omega)
    have hjk : j≤k := by
      by_contra! h
      exact (not_lt_of_ge hstrict.le) (hOrd k j h _ hk _ hj)
    have hRank := block_rank_bound B hOrd r hr hMem hk
    have hCount : (∑ a∈range (k+1),(B a).card)≤countedDigits m S k :=
      sum_le_sum fun a ha=>positiveBlockCodes_card m P S a
    have hLe : i+1≤countedDigits m S k+1 := by omega
    exact positive_blocks_gap m S h0 b P₀ hP hb hjk hj hk hstrict (F (i+1)) (hGap k _ hLe)
  · intro k hk δ hδ hδ1
    obtain ⟨s,hs⟩ := recDensity_arbitrarily_small hδ
    refine ⟨C k s,(hC k s).1,max k s,?_⟩
    intro j hj Ω _ μ _ V E hE hMass
    have hcodeInj : ∀h∈(G j).digits,∀u∈(G j).digits,
        blockLinearCode m P j h=
        blockLinearCode m P j u → h=u := by
      intro h hh u hu he
      exact single_code_injective m S h0 b P₀ hP hb hh hu he
    obtain ⟨h,hh,hpos,hRec⟩ := block_recurrence_positive (G j) (blockLinearCode m P j) hcodeInj k s
      (by omega) (by omega) V E hE (hs.trans hMass)
    let n := (blockLinearCode m P j h).toNat
    have he : (n:ℤ)=blockLinearCode m P j h := Int.toNat_of_nonneg hpos.le
    refine ⟨n,(positiveBlockCodes_mem m P S j n).mpr ⟨h,hh,hpos,he⟩,?_⟩
    simpa only [he] using hRec
  · let R : Set ℤ := {n | ∃j,n=(r j:ℤ) ∨ n=-(r j:ℤ)}
    have hR : ∀ n∈R,(ν:Measure EventSymbolSpace) (cornerEvent n)=0 := by
      intro n hn
      obtain ⟨l,hl⟩ := hn
      obtain ⟨j,hj⟩ := hMem l
      obtain ⟨v,hv,hvp,hev⟩ := (positiveBlockCodes_mem m P S j (r l)).mp hj
      have hne : v≠0 := by intro h; rw [h,map_zero] at hvp; omega
      have zeroCorner : ∀ t∈S j,t≠0 → 
          (ν:Measure EventSymbolSpace) (cornerEvent (blockLinearCode m P j t))=0 := by
        intro t ht htn
        have hgt : 3*w/2≤‖q j t‖ := (G j).large t ht htn
        rw [←singleBlock_code]
        rw [cornerEvent_actual]
        apply hCorner (j+1) (singleBlock m j t) (singleBlock_allowed m S h0 j t ht)
        rwa [singleBlock_label m q hq0]
      rcases hl with rfl|rfl
      · rw [hev]; exact zeroCorner v hv hne
      · rw [hev,←map_neg]
        exact zeroCorner (-v) (hSym j v hv) (neg_ne_zero.mpr hne)
    obtain ⟨ν',hνInv,hErg,hνMass,hνZero⟩:=ergodic_corner_receiver R ν hInv hR
    refine ⟨ν',hνInv,hErg,hArea.trans (hMass.trans hνMass),?_⟩
    intro n hn; rw [←cornerEvent_actual]; exact hνZero n hn

end PTZ.R564R566
