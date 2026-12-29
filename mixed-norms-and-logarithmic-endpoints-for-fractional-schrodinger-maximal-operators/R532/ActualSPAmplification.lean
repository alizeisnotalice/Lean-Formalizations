module
public import R532.ActualSPAmpMeanWeight
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spAmpGain (sh:List SPAmpLayer)(leafCount:ℕ):ℝ:=
  (leafCount:ℝ)*(2^(spAmpLeafExp sh):ℝ)^2*((2:ℝ)^(spAmpBase sh+spAmpBudget sh/2+1))⁻¹

/-- Genuine whole finite multiplicative amplification, with no
independence of the chosen slope across levels.  The same actual
difference-law slope works for the entire pair of trees. -/
theorem spAmplification_actual {C:Finset ℝ}{δ v τ:ℝ}
    (hC:(spPosPairs C v).Nonempty)(hv:0<v)
    (hSlope:∀a r:ℝ,δ≤r*v→ r<1→ spSlopeFrac C v a r≤ 14*r^τ)
    {sh:List SPAmpLayer}(A B:SPAmpTree sh){leafCount:ℕ}
    (hA:spAmpGood leafCount A)(hB:spAmpGood leafCount B)
    (hLayers:∀L∈sh,spAmpLayerGood δ v τ L):
    ∃u∈spPosPairs C v,spAmpGain sh leafCount≤
      (spProjectedCells (spNormSlope v u) (spAmpCarrier A) (spAmpCarrier B)).card:=by
  let P:=spPosPairs C v
  let W(u:ℝ × ℝ)(p q:SPPath sh):ℝ:=spAmpWeight (spNormSlope v u) A B p q
  let F(u:ℝ × ℝ):ℝ:=(spProjectedCells (spNormSlope v u) (spAmpCarrier A) (spAmpCarrier B)).card
  let g:ℝ:=((2:ℝ)^(spAmpBase sh+spAmpBudget sh/2+1))⁻¹
  have hGeom:∀L∈sh,0≤ L.diameter∧4*L.diameter+1<L.separation:=fun L hL=>⟨(hLayers L hL).1,(hLayers L hL).2.1⟩
  have hEach(u:ℝ × ℝ)(hu:u∈P):
      (∑p:SPPath sh,∑q:SPPath sh,(leafCount:ℝ)*W u p q)≤ F u:=by
    apply le_trans _ (spAmp_projection_expand A B hA hB hGeom (spNormSlope_range hv hu).1)
    apply Finset.sum_le_sum
    intro p hp
    apply Finset.sum_le_sum
    intro q hq
    have HU:=spProjectedCells_card_left (A:=spAmpLeaf A p) (spAmpLeaf_good B hB q).1 (spNormSlope v u)
    have H:leafCount≤ (spProjectedCells (spNormSlope v u) (spAmpLeaf A p) (spAmpLeaf B q)).card:=
      (spAmpLeaf_good A hA p).2.trans HU
    change (leafCount:ℝ)*W u p q≤W u p q*_
    rw [mul_comm (leafCount:ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast H) (spAmpWeight_nonneg _ A B p q)
  have hAll:(∑u∈P,∑p:SPPath sh,∑q:SPPath sh,(leafCount:ℝ)*W u p q)≤ ∑u∈P,F u:=Finset.sum_le_sum hEach
  have hSwap:(∑u∈P,∑p:SPPath sh,∑q:SPPath sh,(leafCount:ℝ)*W u p q)=
      ∑p:SPPath sh,∑q:SPPath sh,∑u∈P,(leafCount:ℝ)*W u p q:=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.sum_comm]
  rw [hSwap] at hAll
  have hWeights(p q:SPPath sh):(leafCount:ℝ)*(P.card:ℝ)*g≤ ∑u∈P,(leafCount:ℝ)*W u p q:=by
    rw [←Finset.mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left (spAmpWeight_average hC hv hSlope A B hA hB hLayers p q) (by positivity)
  have hTotal:spAmpGain sh leafCount*(P.card:ℝ)≤ ∑u∈P,F u:=by
    apply le_trans _ hAll
    calc
      _=∑_p:SPPath sh,∑_q:SPPath sh,(leafCount:ℝ)*(P.card:ℝ)*g:=by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,spAmpPath_card]
        unfold spAmpGain g
        push_cast
        ring
      _≤ _:=Finset.sum_le_sum (fun p hp=>Finset.sum_le_sum (fun q hq=>hWeights p q))
  obtain ⟨u,hu,hmax⟩:=Finset.exists_max_image P F hC
  have H:(∑p∈P,F p)≤(P.card:ℝ)*F u:=by
    calc
      _≤ ∑_p∈P,F u:=Finset.sum_le_sum hmax
      _=_:=by simp
  have hPos:(0:ℝ)<P.card:=by exact_mod_cast hC.card_pos
  refine ⟨u,hu,?_⟩
  exact le_of_mul_le_mul_right (hTotal.trans (by rw [mul_comm];exact H)) hPos

end
end R532
