module
public import R564R566.PollardCount
@[expose] public section
noncomputable section
open scoped BigOperators Pointwise
open Finset

namespace PTZ.R564R566
variable {p : ℕ} [Fact p.Prime]

theorem pollard_partial_translate (F G : Finset (ZMod p)) (hF : 1<F.card)
    (hG : G.Nonempty) (hGp : G.card<p) :
    ∃ h : ZMod p, 0<(translateCountSet F h∩G).card ∧ (translateCountSet F h∩G).card < F.card := by
  classical
  by_contra hn
  push_neg at hn
  obtain ⟨f₀,h₀,f₁,h₁,hne⟩ := one_lt_card.mp hF
  let d := f₁-f₀
  have hd : d≠0 := sub_ne_zero.mpr hne.symm
  have hperiod : ∀ g∈G,g+d∈G := by
    intro g hg
    let h := g-f₀
    have hMem : f₀+h∈translateCountSet F h∩G := by
      refine mem_inter.mpr ⟨mem_image.mpr ⟨f₀,h₀,rfl⟩,?_⟩
      simpa [h,add_comm f₀] using hg
    have hPos : 0<(translateCountSet F h∩G).card := card_pos.mpr ⟨_,hMem⟩
    have hCard : (translateCountSet F h).card ≤ (translateCountSet F h∩G).card := by
      rw [translateCountSet_card]; exact hn h hPos
    have hEq : translateCountSet F h∩G = translateCountSet F h := eq_of_subset_of_card_le inter_subset_left hCard
    have hNew : f₁+h∈translateCountSet F h := mem_image.mpr ⟨f₁,h₁,rfl⟩
    rw [←hEq] at hNew
    have hh := (mem_inter.mp hNew).2
    convert hh using 1
    dsimp [h,d]; abel
  let B : Finset (ZMod p) := {0,d}
  have hB : B.Nonempty := ⟨0,by simp [B]⟩
  have hBc : B.card=2 := by simp [B,hd,Ne.symm hd]
  have hsub : G+B⊆G := by
    intro z hz
    obtain ⟨g,hg,a,ha,rfl⟩ := mem_add.mp hz
    simp only [B,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · simpa using hg
    · exact hperiod g hg
  have hCD := ZMod.cauchy_davenport (Fact.out : Nat.Prime p) hG hB
  rw [hBc] at hCD
  have hcard := card_le_card hsub
  omega

def truncatedCount (F G : Finset (ZMod p)) (t : ℕ) : ℕ :=
  ∑ z,min t (pairCount F G z)

/- Pollard's truncated convolution estimate, reconstructed by actual finite induction. -/
set_option maxHeartbeats 2000000 in
theorem pollard_actual (F G : Finset (ZMod p)) (t : ℕ)
    (ht : 1≤t) (hta : t≤F.card) (hab : F.card≤G.card) (hp : F.card+G.card≤p) :
    t*(F.card+G.card-t) ≤ truncatedCount F G t := by
  classical
  have H : ∀ a : ℕ, ∀ F G : Finset (ZMod p), ∀ t : ℕ,
      F.card=a → 1≤t → t≤a → a≤G.card → a+G.card≤p →
      t*(a+G.card-t) ≤ truncatedCount F G t := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      intro F G t hFa ht hta hab hp
      by_cases hta' : t=a
      · subst t
        unfold truncatedCount
        have he : ∀ z : ZMod p,min a (pairCount F G z)=pairCount F G z := by
          intro z; apply min_eq_right; rw [←hFa]; exact pairCount_le_left _ _ _
        simp_rw [he,pairCount_mass,hFa]
        simp
      · have ha : 1<F.card := by omega
        have hG : G.Nonempty := card_pos.mp (by omega : 0<G.card)
        obtain ⟨h,hIpos,hIlt⟩ := pollard_partial_translate F G ha hG (by omega)
        let F' := translateCountSet F h
        let I := F'∩G
        let J := F'∪G
        let A := F'\G
        let B := G\F'
        have hFc : F'.card=a := (translateCountSet_card F h).trans hFa
        have hIc : I.card<a := by simpa [I,F',hFa] using hIlt
        have hIcpos : 0<I.card := hIpos
        have hIJ : I.card≤J.card := card_le_card (inter_subset_left.trans subset_union_left)
        have hIJsum : I.card+J.card=a+G.card := by
          have h := card_union_add_card_inter F' G
          dsimp [I,J]; omega
        have hA : A.card = a-I.card := by
          rw [←hFc]
          have hh := card_sdiff_add_card_inter F' G
          dsimp [A,I]; omega
        have hB : B.card = G.card-I.card := by
          have h := card_sdiff_add_card_inter G F'
          rw [inter_comm] at h
          dsimp [B,I]; omega
        have hDecomp : ∀ z, pairCount F' G z = pairCount I J z + pairCount A B z := pairCount_decomposition F' G
        have htrans : truncatedCount F' G t=truncatedCount F G t := truncCount_translate F G h t
        rw [←htrans]
        by_cases htI : t≤I.card
        · have hh := ih I.card hIc I J t rfl ht htI hIJ (by omega)
          rw [hIJsum] at hh
          refine hh.trans (sum_le_sum ?_)
          intro z hz; rw [hDecomp]; exact min_le_min_left _ (Nat.le_add_right _ _)
        · have htI' : I.card<t := by omega
          have hApos : t-I.card≤A.card := by omega
          have hAsmall : A.card<a := by omega
          have hAB : A.card≤B.card := by omega
          have hABsum : A.card+B.card≤p := by omega
          have hrec := ih A.card hAsmall A B (t-I.card) rfl (by omega) hApos hAB hABsum
          have hm : (∑ z : ZMod p, (pairCount I J z + min (t-I.card) (pairCount A B z))) ≤ truncatedCount F' G t := by
            unfold truncatedCount
            apply sum_le_sum
            intro z hz
            rw [hDecomp]
            have h1:=pairCount_le_left I J z
            omega
          rw [sum_add_distrib,pairCount_mass] at hm
          have hcalc : t*(a+G.card-t) = I.card*J.card+(t-I.card)*(A.card+B.card-(t-I.card)) := by
            have h1 : t-I.card+I.card=t := by omega
            have h2 : A.card+I.card=a := by omega
            have h3 : B.card+I.card=G.card := by omega
            have h4 : a+G.card-t + t = a+G.card := by omega
            have h5 : A.card+B.card-(t-I.card)+(t-I.card)=A.card+B.card := by omega
            nlinarith
          rw [hcalc]
          exact (Nat.add_le_add_left hrec _).trans hm
  exact H F.card F G t rfl ht hta hab hp

end PTZ.R564R566
