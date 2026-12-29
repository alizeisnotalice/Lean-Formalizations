module
public import R532.ActualOSWWeakCounterexample
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4500000

/-- Exact native weak OSW exclusion interface. The following compact
parameter argument consumes a pointwise proof of this statement; it
does not declare the pointwise deep theorem. -/
def OSWWeakConclusion (s t:ℝ):Prop:=
    ∃e:ℝ,0 < e ∧ e ≤ 1 ∧ ∃N:ℕ,∀n ≥ N,∀D:OSWStripConfig s t e n,¬oswStripWeakFailure D

theorem oswWeak_append_exponent {n:ℕ}{s u e a t e':ℝ}
    (he:0 ≤ e) (ha:0 ≤ a) (hNear:|s-u| ≤ a) (hLoss:e+2*a ≤ e')
    (D:OSWStripConfig s t e n) (hF:oswStripWeakFailure D):
    ∃E:OSWStripConfig u t e' n,oswStripWeakFailure E:=by
  let δ:=rwScale 2 n
  have hd:=rwScale_pos (by norm_num : 0 < 2) n
  have hd1:=rwScale_le_one (by norm_num : 1 ≤ 2) n
  have hδ:(δ^(-e)) ≤ δ^(-e'):=Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)
  have hNear':u-a ≤ s:=by linarith [(abs_le.mp hNear).1]
  have hCoeff:∀r:ℝ,δ ≤ r → r ≤ 1 → δ^(-e)*r^s ≤ δ^(-e')*r^u:=by
    intro r hr hr1
    have hrp:0 < r:=hd.trans_le hr
    have H:r^s ≤ r^(u-a):=Real.rpow_le_rpow_of_exponent_ge hrp hr1 hNear'
    rw [Real.rpow_sub hrp] at H
    have hA:r^(-a) ≤ δ^(-a):=Real.rpow_le_rpow_of_nonpos hd hr (by linarith)
    have H':r^s ≤ r^u*δ^(-a):=by
      rw [Real.rpow_neg hrp.le] at hA
      exact H.trans (by rw [div_eq_mul_inv];gcongr)
    calc
      _ ≤ δ^(-e)*(r^u*δ^(-a)):=mul_le_mul_of_nonneg_left H' (Real.rpow_nonneg hd.le _)
      _ = δ^(-(e+a))*r^u:=by rw [show -(e+a)= -e+ -a by ring,Real.rpow_add hd];ring
      _ ≤ _:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)) (Real.rpow_nonneg hrp.le _)
  let E:OSWStripConfig u t e' n:=
    {
      P := D.P
      v := D.v
      F := D.F
      nonempty := D.nonempty
      box := D.box
      separated := D.separated
      pointGrowth := fun z r hr hr1=> (D.pointGrowth z r hr hr1).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ (Real.rpow_nonneg (hd.le.trans hr) _)) (Nat.cast_nonneg _))
      rowNonempty := D.rowNonempty
      rowLabels := D.rowLabels
      incidence := D.incidence
      slopeGrowth := fun x hx a r hr hr1=>(D.slopeGrowth x hx a r hr hr1).trans
        (mul_le_mul_of_nonneg_right (hCoeff r hr hr1) (Nat.cast_nonneg _)) }
  refine ⟨E,?_⟩
  have hExp:-2*u-e' ≤ -2*s-e:=by linarith [(abs_le.mp hNear).2]
  exact hF.trans_le (Real.rpow_le_rpow_of_exponent_ge hd hd1 hExp)

/-- Actual compact parameter crosswalk: exponent and threshold in
the exclusion can be uniform on a compact interval of dimensions.
All changes preserve the precise physical point and strip arrays. -/
theorem oswStripWeak_uniform_of_pointwise {s₀ S t:ℝ}
    (hPoint:∀s∈Icc s₀ S,OSWWeakConclusion s t):
    ∃e:ℝ,0 < e ∧ e ≤ 1 ∧ ∃N:ℕ,∀n ≥ N,∀s∈Icc s₀ S,∀D:OSWStripConfig s t e n,¬oswStripWeakFailure D:=by
  let T:=Icc s₀ S
  have H:∀s:T,OSWWeakConclusion s t:=fun s=>hPoint _ s.prop
  choose E hE hE1 N hN using H
  let U:=fun s:T=>Ioo ((s:ℝ)-E s/4) ((s:ℝ)+E s/4)
  have hU:∀s:T,IsOpen (U s):=fun _=>isOpen_Ioo
  have hCov:T⊆⋃s:T,U s:=by
    intro s hs
    exact Set.mem_iUnion.mpr ⟨⟨s,hs⟩,⟨by linarith [hE ⟨s,hs⟩],by linarith [hE ⟨s,hs⟩]⟩⟩
  obtain ⟨F,hF⟩:=isCompact_Icc.elim_finite_subcover U hU hCov
  let e:=∏s∈F,E s/4
  have he:0 < e:=Finset.prod_pos fun s hs=>by positivity [hE s]
  have he1:e ≤ 1:=Finset.prod_le_one₀ (fun s hs=>by positivity [hE s]) (fun s hs=>by linarith [hE1 s])
  have heF:∀s∈F,e ≤ E s/4:=by
    intro s hs
    have h:(∏u∈F.erase s,E u/4) ≤ 1:=Finset.prod_le_one₀ (fun u hu=>by positivity [hE u]) (fun u hu=>by linarith [hE1 u])
    dsimp[e]
    rw [←Finset.prod_erase_mul _ _ hs]
    simpa using mul_le_mul_of_nonneg_right h (by positivity [hE s]:0 ≤ E s/4)
  refine ⟨e,he,he1,F.sup N,?_⟩
  intro n hn s hs D hFail
  obtain ⟨u,hu,hu'⟩:=Set.mem_iUnion₂.mp (hF hs)
  have hNear:|s-(u:ℝ)| ≤ E u/4:=abs_le.mpr ⟨by linarith [hu'.1],by linarith [hu'.2]⟩
  have hSmall:e+2*(E u/4) ≤ E u:=by linarith [heF u hu,hE u]
  obtain ⟨D',hD'⟩:=oswWeak_append_exponent he.le (by positivity [hE u]) hNear hSmall D hFail
  exact hN u n ((Finset.le_sup hu).trans hn) D' hD'

end
end R532
