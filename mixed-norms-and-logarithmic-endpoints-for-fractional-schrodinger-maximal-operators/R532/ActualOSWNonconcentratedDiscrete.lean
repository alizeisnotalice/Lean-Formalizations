module
public import R532.ActualOSWNonconcentratedFamily

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Exact source-side data for the remaining discrete
supercritical Furstenberg incidence estimate. Every point and
label is genuinely constructed from the common Borel pair law.
The full two-end upper cardinal bound is already actual.
No lower incidence theorem appears as an input. -/
theorem oswNonconcentrated_discrete (μ ν:Measure ℂ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)(hBox:G ⊆ oswBox ×ˢ oswBox)
    {K K' s t C η κ:ℝ}(hK:0<K)(hs:0<s)(ht:0<t)(ht2:t<2)(hC:0<C)(hκ:0<κ)
    (hSep:∀x y,(x,y)∈G → κ ≤ max |y.re-x.re| |y.im-x.im|)
    (hThin:oswPhysicalThin ν G K s)
    (hFrost:∀y:ℂ,∀r>0,μ.real (ball y r) ≤ C*r^t)
    (n:ℕ){R:ℝ}(hR:0<R)
    (A:Set ℂ)(hA:MeasurableSet A)(hAb:A ⊆ oswBox)
    (hAm:(rwScale 2 n)^η/2 ≤ μ.real A)
    (hMajor:A ⊆ (oswMajorityConcentrated ν G K' (s+η) n ((rwScale 2 n)^(s+3*η)) R)ᶜ)
    (hY:∀x∈A,(rwScale 2 n)^(2*η) ≤ ν.real {y|(x,y)∈oswPrunedAt ν G K' (s+η) n ((rwScale 2 n)^(s+3*η))}):
    ∃Q:Finset ℂ,∃v:Bool,∃F:ℂ → Finset (ℤ × ℤ),
      (↑Q:Set ℂ) ⊆ A ∧ (rwScale 2 n)^η/(360*C*(rwScale 2 n)^t) ≤ (Q.card:ℝ) ∧
      (∀x∈Q,∀y∈Q,x≠y → rwScale 2 n ≤ dist x y) ∧
      (∀z:ℂ,∀r:ℝ,rwScale 2 n ≤ r → r ≤ 2 → 
        ((Q.filter (fun x=>x∈ball z r)).card:ℝ) ≤ 35*(r/rwScale 2 n)^t) ∧
      (∀x∈Q,(rwScale 2 n)^(2*η) ≤ 4*(F x).card*(K*(3*rwScale 2 n)^s)∧
        F x ⊆ oswStripLabels n ∧ ∀q∈F x,x∈oswGridStrip n v q) ∧
      (∀x∈Q,∀u:ℝ,∀w:ℝ,rwScale 2 n ≤ w → 
        (((F x).filter (fun q=>|(rwScale 2 n*q.1)-u| ≤ w)).card:ℝ)*(rwScale 2 n)^(s+3*η) ≤ 
          7*(24/κ+1)*K*(8*w)^s) ∧
      (((Q.biUnion F).card:ℝ)*((2/3:ℝ)*((rwScale 2 n)^(s+3*η))^2)) ≤ 7*(48/R+1):=by
  let δ:=rwScale 2 n
  let a:=δ^(s+3*η)
  let Z:=oswPrunedAt ν G K' (s+η) n a
  have hδ:0<δ:=rwScale_pos (by norm_num) n
  have hδ1:δ ≤ 1:=by simpa only [rwScale_zero] using rwScale_decreasing (Nat.zero_le n)
  have ha:0<a:=Real.rpow_pos_of_pos hδ _
  obtain ⟨P,hP,hPm,hPs,hPb⟩:=oswFrostman_select_points μ hA hAb hδ hδ1 hC ht ht2 hFrost
  obtain ⟨v,Q,hQ,hQP,hQr⟩:=oswNonconcentrated_common_chart ν G K' (s+η) n a R P
    (fun x hx=>hMajor (hP hx))
  let F:=fun x:ℂ=>oswNonconcentratedLabels ν G K' (s+η) n a R x v
  have hQa:(↑Q:Set ℂ) ⊆ A:=fun x hx=>hP (hQ hx)
  have hQcard:(P.card:ℝ) ≤ 2*Q.card:=by exact_mod_cast hQP
  have hD:0<90*C*δ^t:=by positivity
  have hD':0<360*C*δ^t:=by positivity
  have hMass:δ^η/(360*C*δ^t) ≤ (Q.card:ℝ):=by
    have H:μ.real A ≤ (P.card:ℝ)*(90*C*δ^t):=(div_le_iff₀ hD).1 hPm
    have H':(P.card:ℝ)*(90*C*δ^t) ≤ (2*Q.card)*(90*C*δ^t):=mul_le_mul_of_nonneg_right hQcard hD.le
    apply (div_le_iff₀ hD').2
    nlinarith only [hAm,H,H']
  have hQb:∀z:ℂ,∀r:ℝ,δ ≤ r → r ≤ 2 → ((Q.filter (fun x=>x∈ball z r)).card:ℝ) ≤ 35*(r/δ)^t:=by
    intro z r hr hr2
    exact (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hQ) :
      ((Q.filter (fun x=>x∈ball z r)).card:ℝ) ≤ ((P.filter (fun x=>x∈ball z r)).card:ℝ)).trans (hPb z r hr hr2)
  refine ⟨Q,v,F,hQa,hMass,fun x hx y hy he=>hPs x (hQ hx) y (hQ hy) he,hQb,?_,?_,?_⟩
  · intro x hx
    have hRow:=oswPruned_row_upper_general ν G (K':=K') (se:=s+η) hK.le hThin n a x (hAb (hQa hx))
    have hYx:=hY x (hQa hx)
    have hFcard:((oswPrunedLabels ν G K' (s+η) n a x).card:ℝ) ≤ 4*(F x).card:=by
      dsimp[F];exact_mod_cast hQr x hx
    refine ⟨(hYx.trans hRow).trans (mul_le_mul_of_nonneg_right hFcard (by positivity)),Finset.filter_subset _ _,?_⟩
    intro q hq
    have hh:=Finset.mem_filter.mp ((oswAllHeavyLabels_mem ν G K' (s+η) n x (v,q)).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq).2.1).1)
    exact hh.2.1
  · intro x hx u w hw
    let Y:Set ℂ:={y|(x,y)∈Z}
    have hm:MeasurableSet Y:=(oswPrunedAt_measurable ν hG K' (s+η) n a).preimage
      (measurable_const.prodMk measurable_id)
    have hYG:∀y∈Y,(x,y)∈G:=fun y hy=>(oswPrunedAt_subset ν G K' (s+η) n a hy).1
    have hxB:=hAb (hQa hx)
    have hI:F x ⊆ oswStripLabels n:=Finset.filter_subset _ _
    have hX:∀q∈F x,x∈oswGridStrip n v q:=by
      intro q hq
      have hh:=Finset.mem_filter.mp ((oswAllHeavyLabels_mem ν G K' (s+η) n x (v,q)).1
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).2.1).1)
      exact hh.2.1
    have hM:∀q∈F x,a ≤ ν.real (oswGridStrip n v q∩Y):=by
      intro q hq
      have H:=oswPrunedAt_row_exact ν G K' (s+η) n a x (v,q) (Finset.mem_filter.mp hq).2.1
      have he:oswGridStrip n v q∩Y=oswSection Z (oswGridStrip n v q) x:=by ext y;change (_∧_)↔(_∧_);tauto
      rw [he];exact H
    exact oswSlopeCluster_card ν hG hBox x hxB hκ (hSep x) hK.le hThin n v (F x) hI hX Y hm hYG ha.le hM u hw
  · exact oswNonconcentrated_union_upper ν hG K' (s+η) n ha.le hR v Q

end
end R532
