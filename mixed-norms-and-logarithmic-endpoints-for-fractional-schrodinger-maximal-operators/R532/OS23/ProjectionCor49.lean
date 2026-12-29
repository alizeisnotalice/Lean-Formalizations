module
public import R532.OS23.ProjectionGainAllScales

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- The exact strong asymmetric ABC input proved separately (including
signed directions, arbitrary dense graphs, and the strict lower bound).
This is not a projection theorem or an incidence assumption. -/
def StrongABCAll : Prop:=
  ∀α β γ:ℝ,0 < β → β ≤ α → α < 1 → 0 < γ → γ ≤ 1 → α < β+γ → 
    ∃χ:ℝ,0 < χ ∧ ∃N:ℕ,∀m ≥ N,StrongABCAt m α β γ χ

/-- Infimum closure of the actual quantitative improvement. The ABC
parameters are chosen at the infimum itself, so no unproved uniform
dependence of its gain on the parameters is needed. -/
theorem actual_projection_cor49_of_abc (hABC:StrongABCAll)
    {s t σ:ℝ}(hs:0 < s)(hst:s < t)(hst2:s < 2-t)(hσ:(t-s)/2 < σ):
    ProjectionProperty s t σ:=by
  let a:=(t-s)/2
  let S: Set ℝ:={x|a < x ∧ ProjectionProperty s t x}
  let sig:=sInf S
  have ht:0 < t:=lt_trans hs hst
  have hs1:s ≤ 1:=by linarith
  have ht2:t ≤ 2:=by linarith
  have ha:0 < a:=by dsimp [a];linarith
  have hNE:S.Nonempty:=⟨t/2+1,by
    refine ⟨?_,projectionProperty_base hs (by linarith)⟩
    dsimp [a];linarith⟩
  have hBelow:BddBelow S:=⟨a,fun x hx=>hx.1.le⟩
  have hsiga:a ≤ sig:=le_csInf hNE (fun x hx=>hx.1.le)
  have hsigt:sig ≤ t/2:=by
    by_contra! hbad
    let x:=(sig+t/2)/2
    have hx:t/2 < x:=by dsimp [x];linarith
    have hxS:x∈S:=⟨by dsimp [a];linarith,projectionProperty_base hs hx⟩
    have hh:sig ≤ x:=csInf_le hBelow hxS
    dsimp [x] at hh;linarith
  have hsig1:sig < 1:=by linarith
  have hsiga':sig ≤ a:=by
    by_contra! hAssume
    let η:=min (sig/4) (min ((1-(t-sig))/4) (min ((s+2*sig-t)/8) (s/4)))
    have hsigp:0 < sig:=ha.trans hAssume
    have hη:0 < η:=lt_min (by positivity) (lt_min (by dsimp [a] at hAssume;linarith)
      (lt_min (by dsimp [a] at hAssume;linarith) (by positivity)))
    have hηsig:η ≤ sig/4:=min_le_left _ _
    have hηα:η ≤ (1-(t-sig))/4:=(min_le_right _ _).trans (min_le_left _ _)
    have hηγ:η ≤ (s+2*sig-t)/8:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hηs:η ≤ s/4:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    let α:=t-sig+η
    let β:=sig-η
    let γ:=s-η
    have hβ:0 < β:=by dsimp [β];linarith
    have hβα:β ≤ α:=by dsimp [α,β];linarith
    have hα:α < 1:=by dsimp [α];linarith
    have hγ:0 < γ:=by dsimp [γ];linarith
    have hγ1:γ ≤ 1:=by dsimp [γ];linarith
    have hSum:α < β+γ:=by dsimp [α,β,γ];linarith
    obtain ⟨χ,hχ,N,hN⟩:=hABC α β γ hβ hβα hα hγ hγ1 hSum
    let ζ:=min 1 (min (χ/40) (min (η/6) ((sig-a)/2)))
    have hζ:0 < ζ:=lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by linarith)))
    have hζ1:ζ ≤ 1:=min_le_left _ _
    have hζχ:40*ζ ≤ χ:=by have hh:ζ ≤ χ/40:=(min_le_right _ _).trans (min_le_left _ _);linarith
    have hζη:6*ζ ≤ η:=by have hh:ζ ≤ η/6:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _));linarith
    have hζgap:ζ ≤ (sig-a)/2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hη1:η ≤ 1:=by linarith
    let gain:=ζ*η/96
    have hGain:0 < gain:=by dsimp [gain];positivity
    have hGainBound:gain ≤ ζ:=by dsimp [gain];nlinarith only [mul_le_mul_of_nonneg_left hη1 hζ.le,hζ]
    let b:=min 1 (sig+gain/2)
    have hb:sig < b:=lt_min hsig1 (by linarith)
    obtain ⟨x,hxS,hxB⟩:=exists_lt_of_csInf_lt hNE hb
    have hxsig:sig ≤ x:=csInf_le hBelow hxS
    have hx1:x ≤ 1:=(hxB.trans_le (min_le_left _ _)).le
    have hx0:0 ≤ x:=hsigp.le.trans hxsig
    have hxGain:x-gain < sig:=by have hh:=hxB.trans_le (min_le_right _ _);linarith
    have hxAbove:a < x-gain:=by linarith only [hGainBound,hζgap,hxsig,hAssume]
    have hβx:β ≤ x:=by dsimp [β];linarith
    have hαx:t-x+6*ζ ≤ α:=by dsimp [α];linarith
    have hxImproved:ProjectionProperty s t (x-gain):=actual_projection_improvement hs hs1 ht ht2 hx0 hx1
      hζ hζ1 hη (by linarith) hβ.le hβx rfl hζχ hαx (ha.le.trans hxAbove.le) ⟨N,hN⟩ hxS.2
    have hLower:sig ≤ x-gain:=csInf_le hBelow (show x-gain∈S from ⟨hxAbove,hxImproved⟩)
    exact (not_lt_of_ge hLower) hxGain
  have hClose:sig < σ:=hsiga'.trans_lt hσ
  obtain ⟨x,hx,hxσ⟩:=exists_lt_of_csInf_lt hNE hClose
  exact projectionProperty_larger_sigma hxσ.le hx.2

/-- Dense-subset projection form used by the incidence aggregation:
the high set bound refers to the full original point support and
therefore holds simultaneously for every retained dense subset. -/
theorem actual_dense_projection_cor49_of_abc (hABC:StrongABCAll)
    {s t v:ℝ}(hs:0 < s)(hst:s < t)(hst2:s < 2-t)(hv:v < (s+t)/2):
    ∃e:ℝ,0 < e ∧ ∀W:ℝ,1 ≤ W → ∃N:ℕ,∀n ≥ N,
      ∀P:Finset GridPoint,P.Nonempty → (∀p∈P,inBox n p) → regularCover n t ((delta n)^(-e)) P → 
      ∀E:Finset ℝ,E.Nonempty → (∀θ∈E,0 ≤ θ ∧ θ < 1) → onGrid (delta n) E → 
      lineNC (delta n) s ((delta n)^(-e)) E → 
      ∃θ∈E,∀Q ⊆ P,(2*(delta n)^(-t+e)) ≤ Q.card → 
        (Q.card:ℝ)/2*(delta n)^(t-v) ≤ (projectionCells n θ Q).card:=by
  obtain ⟨e,he,h⟩:=actual_projection_cor49_of_abc hABC hs hst hst2 (show (t-s)/2 < t-v by linarith)
  refine ⟨e,he,?_⟩
  intro W hW
  obtain ⟨N,hN⟩:=h W hW
  refine ⟨N,?_⟩
  intro n hn P hP hBox hReg E hE hEbox hGrid hNC
  obtain ⟨θ,hθ,hHigh⟩:=hN n hn P hP hBox hReg E hE hEbox hGrid hNC
  refine ⟨θ,hθ,?_⟩
  intro Q hQ hMass
  let G:=Q\projectionHigh n θ W ((delta n)^(-(t-v))) P
  have hG:G ⊆ Q:=Finset.sdiff_subset
  have hGCard:(Q.card:ℝ)/2 ≤ G.card:=by
    have hh:=Finset.card_sdiff_add_card_inter Q (projectionHigh n θ W ((delta n)^(-(t-v))) P)
    have hsub:=Finset.card_le_card (Finset.inter_subset_right : Q∩projectionHigh n θ W ((delta n)^(-(t-v))) P ⊆ _)
    have hCard:(Q.card:ℝ) ≤ G.card+(projectionHigh n θ W ((delta n)^(-(t-v))) P).card:=by exact_mod_cast (show Q.card ≤ G.card+(projectionHigh n θ W ((delta n)^(-(t-v))) P).card by
      change (G.card)+(Q∩projectionHigh n θ W ((delta n)^(-(t-v))) P).card=Q.card at hh
      omega)
    linarith only [hMass,hHigh,hCard]
  have hEach:=projection_fiber_card_of_good (hG.trans hQ) hW (fun p hp=>(Finset.mem_sdiff.mp hp).2)
  have hCount:(G.card:ℝ) ≤ (delta n)^(-(t-v))*(projectionCells n θ G).card:=by
    rw [projection_partition n θ G,Nat.cast_sum]
    exact (Finset.sum_le_sum hEach).trans_eq (by simp [mul_comm])
  have hSub:((projectionCells n θ G).card:ℝ) ≤ (projectionCells n θ Q).card:=by exact_mod_cast Finset.card_le_card (Finset.image_subset_image hG)
  have hProd:=mul_le_mul_of_nonneg_right (hGCard.trans (hCount.trans (mul_le_mul_of_nonneg_left hSub (Real.rpow_nonneg (delta_pos _).le _))))
    (Real.rpow_nonneg (delta_pos n).le (t-v))
  rw [mul_comm ((delta n)^(-(t-v))),mul_assoc,←Real.rpow_add (delta_pos _),neg_add_cancel,Real.rpow_zero,mul_one] at hProd
  exact hProd

end
end R532.OS23
