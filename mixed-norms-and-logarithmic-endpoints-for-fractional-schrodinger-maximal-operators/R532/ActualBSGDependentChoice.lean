module
public import R532.ActualBSGGraphCounts

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

variable {α β:Type*}

theorem bsgCommon_second_moment (A:Finset α)(B:Finset β)(E:α → β → Prop)
    (hA:A.Nonempty)(hB:B.Nonempty)
    {d:ℝ}(hd:0 ≤ d)(hDense:d*(A.card:ℝ)*(B.card:ℝ) ≤ bsgEdgeCount A B E):
    d^4*(A.card:ℝ)^2*(B.card:ℝ)^2 ≤ ∑p∈B ×ˢ B,((bsgCommonA A E p.1 p.2).card:ℝ)^2:=by
  let a:ℝ:=A.card
  let b:ℝ:=B.card
  let S:=∑p∈B ×ˢ B,((bsgCommonA A E p.1 p.2).card:ℝ)
  let T:=∑p∈B ×ˢ B,((bsgCommonA A E p.1 p.2).card:ℝ)^2
  have ha:0<a:=by dsimp[a];exact_mod_cast Finset.card_pos.mpr hA
  have hb:0<b:=by dsimp[b];exact_mod_cast Finset.card_pos.mpr hB
  have hCS1:(bsgEdgeCount A B E)^2 ≤ a*S:=by
    dsimp[S,a,bsgEdgeCount]
    rw [bsgCommon_sum]
    exact sq_sum_le_card_mul_sum_sq
  have hD:0 ≤ d*a*b:=by positivity
  have H1:(d*a*b)^2 ≤ a*S:=(pow_le_pow_left₀ hD hDense 2).trans hCS1
  have H1':d^2*a*b^2 ≤ S:=by
    apply le_of_mul_le_mul_left _ ha
    nlinarith only [H1]
  have hCS2:S^2 ≤ b^2*T:=by
    have H:=sq_sum_le_card_mul_sum_sq (s:=B ×ˢ B) (f:=fun p=>((bsgCommonA A E p.1 p.2).card:ℝ))
    simpa only [S,T,b,Finset.card_product,Nat.cast_mul,pow_two] using H
  have H2:(d^2*a*b^2)^2 ≤ b^2*T:=(pow_le_pow_left₀ (by positivity) H1' 2).trans hCS2
  change d^4*a^2*b^2 ≤ T
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hb)
  nlinarith only [H2]

/-- Actual two-random-neighbor dependent choice. The selected
common neighborhood U has  ≥ d²|A|/2 vertices and at most
τ|U|²/32 bad ordered pairs, where τ=d⁴/64. These explicit
polynomial constants are sufficient for the actual BSG
length-three-path proof; no combinatorial selection assumed. -/
theorem bsgDependentChoice (A:Finset α)(B:Finset β)(E:α → β → Prop)
    (hA:A.Nonempty)(hB:B.Nonempty)
    {d:ℝ}(hd:0<d)(hd1:d ≤ 1)(hDense:d*(A.card:ℝ)*(B.card:ℝ) ≤ bsgEdgeCount A B E):
    ∃U:Finset α,U ⊆ A∧d^2*(A.card:ℝ)/2 ≤ (U.card:ℝ)∧
      ((bsgBadPairs U B E (d^4/64)).card:ℝ) ≤ (d^4/64)/32*(U.card:ℝ)^2:=by
  let a:ℝ:=A.card
  let b:ℝ:=B.card
  let τ:ℝ:=d^4/64
  let γ:ℝ:=τ/32
  let F:β × β → ℝ:=fun p=>((bsgCommonA A E p.1 p.2).card:ℝ)^2-
    ((bsgBadPairs (bsgCommonA A E p.1 p.2) B E τ).card:ℝ)/γ
  have ha:0<a:=by dsimp[a];exact_mod_cast Finset.card_pos.mpr hA
  have hb:0<b:=by dsimp[b];exact_mod_cast Finset.card_pos.mpr hB
  have hτ:0<τ:=by dsimp[τ];positivity
  have hγ:0<γ:=by dsimp[γ];positivity
  have hS:=bsgCommon_second_moment A B E hA hB hd.le hDense
  have hBad:=bsgBadPairs_le A B E τ hτ.le
  have hSum: (∑p∈B ×ˢ B,F p)  ≥  (d^4/2)*a^2*b^2:=by
    dsimp[F]
    rw [Finset.sum_sub_distrib,←Finset.sum_div]
    have hB':(∑p∈B ×ˢ B,((bsgBadPairs (bsgCommonA A E p.1 p.2) B E τ).card:ℝ))/γ ≤ 
        (d^4/2)*a^2*b^2:=by
      apply (div_le_iff₀ hγ).2
      have hEq:a^2*(τ*b)^2=(d^4/2)*a^2*b^2*γ:=by dsimp[γ,τ];ring
      exact hBad.trans_eq hEq
    linarith only [hS,hB']
  have hNE:(B ×ˢ B).Nonempty:=hB.product hB
  obtain ⟨p,hp,hFp⟩:∃p∈B ×ˢ B,(d^4/2)*a^2 ≤ F p:=by
    by_contra hn
    push_neg at hn
    have H:∑p∈B ×ˢ B,F p<∑_p∈B ×ˢ B,(d^4/2)*a^2:=Finset.sum_lt_sum_of_nonempty hNE hn
    have he:∑_p∈B ×ˢ B,(d^4/2)*a^2=(d^4/2)*a^2*b^2:=by simp [b,nsmul_eq_mul,Finset.card_product];ring
    rw [he] at H
    linarith only [H,hSum]
  let U:=bsgCommonA A E p.1 p.2
  let u:ℝ:=U.card
  let m:ℝ:=(bsgBadPairs U B E τ).card
  have hm:0 ≤ m:=by positivity
  have hu:0 ≤ u:=by positivity
  have hF:(d^4/2)*a^2 ≤ u^2-m/γ:=hFp
  have hU: (d^4/2)*a^2 ≤ u^2:=hF.trans (sub_le_self _ (div_nonneg hm hγ.le))
  have hU':d^2*a/2 ≤ u:=by
    by_contra! hn
    have hSq:=pow_lt_pow_left₀ hn hu (show (2:ℕ)≠0 by norm_num)
    nlinarith only [hSq,hU]
  have hBadU:m ≤ γ*u^2:=by
    have hh:m/γ ≤ u^2:=by
      have H:0 ≤ (d^4/2)*a^2:=by positivity
      linarith only [hF,H]
    exact ((div_le_iff₀ hγ).1 hh).trans_eq (by ring)
  exact ⟨U,Finset.filter_subset _ _,hU',hBadU⟩

end
end R532
