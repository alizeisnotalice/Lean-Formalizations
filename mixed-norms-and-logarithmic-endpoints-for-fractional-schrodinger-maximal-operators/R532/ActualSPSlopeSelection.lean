module
public import R532.ActualSPNormalizedSlope
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

theorem spDiffPairs_fibers (C:Finset ℝ)(r:ℝ):
    ((spDiffPairs C 0 r).card:ℝ)=∑x∈C,((C.filter (fun y=>|x-y|≤ r)).card:ℝ):=by
  unfold spDiffPairs
  rw [bsgCard_filter_real,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x hx
  rw [bsgCard_filter_real]
  simp only [sub_zero]

theorem spDiffMass_local {C:Finset ℝ}(hC:C.Nonempty){K r:ℝ}
    (hLocal:∀x∈C,((C.filter (fun y=>|x-y|≤ r)).card:ℝ)≤ K*C.card):
    spDiffMass C 0 r≤ K:=by
  have H : (0:ℝ)<C.card:=by exact_mod_cast hC.card_pos
  have hPos:0<(C.card:ℝ)^2:=by positivity
  unfold spDiffMass
  apply (div_le_iff₀ hPos).2
  rw [spDiffPairs_fibers]
  calc
    _≤ ∑_x∈C,K*(C.card:ℝ):=Finset.sum_le_sum hLocal
    _=_:=by simp;ring

/-- No assumed self-similar slope distribution.  The selected
normalization of the actual input slopes is quantitatively Frostman at
every active physical scale, on the same finite ordered pair law. -/
theorem spSlopeSelection_actual {C:Finset ℝ}(hC:C.Nonempty)
    (hBox:∀x∈C,x∈Icc (0:ℝ) 1){δ b κ:ℝ}(hδ:0<δ)(hδb:δ≤b)(hb1:b<1)(hκ:0<κ)
    (hLocal:∀r∈Icc δ b,∀x∈C,((C.filter (fun y=>|x-y|≤ r)).card:ℝ)≤ r^κ*(C.card:ℝ)):
    ∃v:ℝ,b<v∧v≤1∧(∃a∈C,∃a'∈C,v=a-a')∧(spPosPairs C v).Nonempty∧
      (∀p∈spPosPairs C v,spNormSlope v p∈Icc (0:ℝ) 1)∧
      ∀a r:ℝ,δ≤ r*v→ r<1 → spSlopeFrac C v a r≤ 14*r^(κ/2):=by
  have hκ2:0<κ/2:=by positivity
  have hSmall:∀r∈Icc δ b,spDiffMass C 0 r<r^(κ/2):=by
    intro r hr
    exact (spDiffMass_local hC (hLocal r hr)).trans_lt
      (Real.rpow_lt_rpow_of_exponent_gt (hδ.trans_le hr.1) (hr.2.trans_lt hb1) (by linarith))
  obtain ⟨v,hvB,hv1,hvS,hvMass,hvFirst⟩:=spDiffMass_choose_scale hC hBox hδ (hδb.trans_lt hb1) hδb hκ2 hSmall
  have hv:0<v:=(hδ.trans_le hδb).trans hvB
  exact ⟨v,hvB,hv1,spDiffSize_signed hvS,spPosPairs_nonempty hC hv.le,
    fun p hp=>spNormSlope_range hv hp, fun a r hr hr1=>spSlopeFrac_bound hC hδ hκ2 hv hvMass hvFirst a r hr hr1⟩

end
end R532
