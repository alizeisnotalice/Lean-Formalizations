module
public import R532.ActualSPAmpExpansion
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spAmpLayerGood (δ v τ:ℝ)(L:SPAmpLayer):Prop:=
  0≤ L.diameter∧4*L.diameter+1<L.separation∧
  δ≤((4*L.diameter+1)/L.separation)*v∧
  (L.M:ℝ)^2*14*((4*L.diameter+1)/L.separation)^τ≤ 1/4

theorem spAmpPenalty_le_budget {sh:List SPAmpLayer}(c:ℝ)(A B:SPAmpTree sh)(p q:SPPath sh):
    spAmpPenalty c A B p q≤ spAmpBudget sh:=by
  induction sh with
  |nil=>cases A;cases B;simp [spAmpPenalty,spAmpBudget]
  |cons L rest ih=>
    cases A with
    |node _ _ A=>
      cases B with
      |node _ _ B=>
        simp only [spAmpPenalty,spAmpBudget]
        apply Nat.add_le_add _ (ih (A p.1) (B q.1) p.2 q.2)
        split <;> omega

/-- No independence between levels is used.  Linearity of the actual
finite slope average controls the accumulated bad exponent of any
fixed ordered pair of leaf paths. -/
theorem spAmpPenalty_average {C:Finset ℝ}{δ v τ:ℝ}
    (hC:(spPosPairs C v).Nonempty)(hv:0<v)
    (hSlope:∀a r:ℝ,δ≤r*v→ r<1→ spSlopeFrac C v a r≤ 14*r^τ)
    {sh:List SPAmpLayer}(A B:SPAmpTree sh){leafCount:ℕ}(hA:spAmpGood leafCount A)
    (hB:spAmpGood leafCount B)(hLayers:∀L∈sh,spAmpLayerGood δ v τ L)
    (p q:SPPath sh):
    (∑u∈spPosPairs C v,(spAmpPenalty (spNormSlope v u) A B p q:ℝ))≤
      (spAmpBudget sh:ℝ)*((spPosPairs C v).card:ℝ)/4:=by
  induction sh with
  |nil=>cases A;cases B;simp [spAmpPenalty,spAmpBudget]
  |cons L rest ih=>
    cases A with
    |node _ _ A=>
      cases B with
      |node _ _ B=>
        let P:=spPosPairs C v
        let bad(u:ℝ × ℝ):Prop:=spBlockBad L.M (spNormSlope v u) (spAmpChildCarrier A) (spAmpChildCarrier B) (p.1.val,q.1.val)
        obtain ⟨hD,hG,hScale,hProb⟩:=hLayers L (by simp)
        obtain ⟨hAg,a,hAc,hAW⟩:=hA
        obtain ⟨hBg,b,hBc,hBW⟩:=hB
        have H:=spBlockBad_count hC hv hD hG hSlope (spAmpChildCarrier A) (spAmpChildCarrier B) a b
          L.M L.R L.M_pos (p.1.val,q.1.val) p.1.isLt q.1.isLt hAc hBc hAW hBW hScale
        have hBadCount:((P.filter bad).card:ℝ)≤ (P.card:ℝ)/4:=by
          apply H.trans
          calc
            _=((L.M:ℝ)^2*14*((4*L.diameter+1)/L.separation)^τ)*(P.card:ℝ):=by ring
            _≤ _:=by have H:=mul_le_mul_of_nonneg_right hProb (show 0≤ (P.card:ℝ) by positivity);linarith only [H]
        have hLocal:(∑u∈P,((if bad u then L.m+2 else 0:ℕ):ℝ))≤ ((L.m:ℝ)+2)*(P.card:ℝ)/4:=by
          have hEq:(∑u∈P,((if bad u then L.m+2 else 0:ℕ):ℝ))=
              ∑u∈P,if bad u then ((L.m:ℝ)+2) else 0:=by
            apply Finset.sum_congr rfl
            intro u hu
            split <;> simp_all
          rw [hEq,←Finset.sum_filter]
          simp only [Finset.sum_const,nsmul_eq_mul]
          have H:=mul_le_mul_of_nonneg_right hBadCount (show 0≤(L.m:ℝ)+2 by positivity)
          linarith only [H]
        have hTail:=ih (A p.1) (B q.1) (hAg p.1) (hBg q.1)
          (fun K hK=>hLayers K (List.mem_cons_of_mem _ hK)) p.2 q.2
        simp only [spAmpPenalty,Nat.cast_add,spAmpBudget]
        change (∑u∈P,(((if bad u then L.m+2 else 0:ℕ):ℝ)+(spAmpPenalty (spNormSlope v u) (A p.1) (B q.1) p.2 q.2:ℝ)))≤_
        rw [Finset.sum_add_distrib]
        push_cast
        push_cast at hLocal hTail
        change (∑u∈P,(spAmpPenalty (spNormSlope v u) (A p.1) (B q.1) p.2 q.2:ℝ))≤(spAmpBudget rest:ℝ)*(P.card:ℝ)/4 at hTail
        linarith only [hLocal,hTail]

end
end R532
