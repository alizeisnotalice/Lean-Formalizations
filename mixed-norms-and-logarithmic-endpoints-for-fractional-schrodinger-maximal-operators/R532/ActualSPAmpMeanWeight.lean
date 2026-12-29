module
public import R532.ActualSPAmpMeanPenalty
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

/-- Finite weighted Markov: at least half the actual slope labels
have exponent penalty at most half the total budget. -/
theorem spPenalty_good_count {ι:Type*}(P:Finset ι)(f:ι→ℕ)(B:ℕ)
    (hCap:∀u∈P,f u≤ B)
    (hAvg:(∑u∈P,(f u:ℝ))≤(B:ℝ)*(P.card:ℝ)/4):
    (P.card:ℝ)≤ 2*((P.filter (fun u=>2*f u≤ B)).card:ℝ):=by
  let U:=P.filter (fun u=>2*f u≤ B)
  let V:=P.filter (fun u=>¬2*f u≤ B)
  have hCard:U.card+V.card=P.card:=Finset.card_filter_add_card_filter_not (s:=P) _
  by_cases hB:B=0
  · have he:U=P:=Finset.filter_eq_self.mpr (fun u hu=>by have H:=hCap u hu;omega)
    change (P.card:ℝ)≤2*(U.card:ℝ)
    rw [he];linarith
  · have hBPos:0<(B:ℝ):=by exact_mod_cast (Nat.pos_of_ne_zero hB)
    have H:(B:ℝ)*(V.card:ℝ)/2≤ ∑u∈P,(f u:ℝ):=by
      calc
        _=∑_u∈V,(B:ℝ)/2:=by simp;ring
        _≤ ∑u∈V,(f u:ℝ):=Finset.sum_le_sum (fun u hu=>by
          have hn:= (Finset.mem_filter.mp hu).2
          have HH:(B:ℝ)<2*(f u:ℝ):=by exact_mod_cast (Nat.lt_of_not_ge hn)
          linarith only [HH])
        _≤ _:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi hj=>by positivity)
    have hV:2*(V.card:ℝ)≤P.card:=by
      apply le_of_mul_le_mul_left _ hBPos
      nlinarith only [H.trans hAvg]
    have hC:(U.card:ℝ)+(V.card:ℝ)=P.card:=by exact_mod_cast hCard
    change (P.card:ℝ)≤ 2*(U.card:ℝ)
    linarith only [hV,hC]

/-- The real slope-average of the product of local overlap weights,
all evaluated on a single actual slope, with the exact dyadic
penalty count.  No independence is used. -/
theorem spAmpWeight_average {C:Finset ℝ}{δ v τ:ℝ}
    (hC:(spPosPairs C v).Nonempty)(hv:0<v)
    (hSlope:∀a r:ℝ,δ≤r*v→ r<1→ spSlopeFrac C v a r≤ 14*r^τ)
    {sh:List SPAmpLayer}(A B:SPAmpTree sh){leafCount:ℕ}(hA:spAmpGood leafCount A)
    (hB:spAmpGood leafCount B)(hLayers:∀L∈sh,spAmpLayerGood δ v τ L)
    (p q:SPPath sh):
    ((spPosPairs C v).card:ℝ)*((2:ℝ)^(spAmpBase sh+spAmpBudget sh/2+1))⁻¹≤
      ∑u∈spPosPairs C v,spAmpWeight (spNormSlope v u) A B p q:=by
  let P:=spPosPairs C v
  let f(u:ℝ × ℝ):ℕ:=spAmpPenalty (spNormSlope v u) A B p q
  let U:=P.filter (fun u=>2*f u≤ spAmpBudget sh)
  let g:ℝ:=((2:ℝ)^(spAmpBase sh+spAmpBudget sh/2))⁻¹
  have hAvg:=spAmpPenalty_average hC hv hSlope A B hA hB hLayers p q
  have hCard:(P.card:ℝ)≤ 2*(U.card:ℝ):=
    spPenalty_good_count P f (spAmpBudget sh) (fun u _=>spAmpPenalty_le_budget _ A B p q) hAvg
  have hW(u:ℝ × ℝ)(hu:u∈U):g≤ spAmpWeight (spNormSlope v u) A B p q:=by
    have hF:2*f u≤ spAmpBudget sh:=(Finset.mem_filter.mp hu).2
    have hL:f u≤ spAmpBudget sh/2:=by omega
    rw [spAmpWeight_exact]
    change ((2:ℝ)^(spAmpBase sh+spAmpBudget sh/2))⁻¹≤ ((2:ℝ)^(spAmpBase sh+f u))⁻¹
    exact (inv_le_inv₀ (by positivity) (by positivity)).2 (pow_le_pow_right₀ (by norm_num) (by omega))
  have hG:0≤g:=by unfold g;positivity
  have hC2:((P.card:ℝ)/2)*g≤ (U.card:ℝ)*g:=mul_le_mul_of_nonneg_right (by linarith only [hCard]) hG
  have hProof:((P.card:ℝ)/2)*g≤ ∑u∈P,spAmpWeight (spNormSlope v u) A B p q:=by
    apply hC2.trans
    calc
      _=∑_u∈U,g:=by simp
      _≤ ∑u∈U,spAmpWeight (spNormSlope v u) A B p q:=Finset.sum_le_sum hW
      _≤ _:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun u hu hnot=>spAmpWeight_nonneg _ A B p q)
  change _≤ ∑u∈P,spAmpWeight (spNormSlope v u) A B p q
  apply le_trans _ hProof
  dsimp [g]
  rw [pow_succ,mul_inv]
  dsimp [P]
  ring_nf <;> exact le_rfl

end
end R532
