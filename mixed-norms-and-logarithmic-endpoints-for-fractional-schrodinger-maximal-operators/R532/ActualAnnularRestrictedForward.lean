module
public import R532.ActualAnnularWeightedBroad
public import R532.ActualAnnularPhysicalBilinear

@[expose] public section
namespace R532.AnnularPhase
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal BigOperators Classical
noncomputable section
variable {E:Set ℝ}

abbrev baseν:=volume.restrict (Ioc (-2:ℝ) 2)
def measurableLpRep (g:AnnularL2 baseν):ℝ→ℂ:=(Lp.memLp g).aestronglyMeasurable.mk g

theorem measurableLpRep_measurable (g:AnnularL2 baseν):Measurable (measurableLpRep g):=
  (Lp.memLp g).aestronglyMeasurable.measurable_mk

theorem measurableLpRep_memLp (g:AnnularL2 baseν):MemLp (measurableLpRep g) 2 baseν:=
  (Lp.memLp g).ae_eq (Lp.memLp g).aestronglyMeasurable.ae_eq_mk

theorem measurableLpRep_energy (g:AnnularL2 baseν):
    (∫ξ,‖measurableLpRep g ξ‖^2∂baseν)=‖g‖^2:=by
  calc
    _=∫ξ,‖g ξ‖^2∂baseν:=by
      apply integral_congr_ae
      filter_upwards [(Lp.memLp g).aestronglyMeasurable.ae_eq_mk] with ξ h
      rw[measurableLpRep,←h]
    _=‖g‖^2:=by simpa using (annularLp_norm_square baseν g (Lp.memLp g)).symm

/-- Actual sharp selection equals the restricted integral with the
same measurable frequency vector and potentially smaller support. -/
theorem restrictedForward_eq (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (g:AnnularL2 baseν)(l r s t:ℝ)(hs:-2≤s)(ht:t≤2)(hst:s≤t)
    (hχ:∀ξ∈Ioc l r,ξ∉Ioc s t→χ ξ=0)(hsub:Ioc s t⊆Ioc l r)(u:ℝ):
    annularFiniteForward baseν (P.intervalTest G χ (fun _=>l) (fun _=>r)) g u=
      annularFiniteForward (volume.restrict (Ioc s t)) ((P.restrict s t (fun ξ hξ=>⟨hs.trans hξ.1,hξ.2.trans ht⟩)).frequencyKernel G χ)
        (measurableLpRep g) u:=by
  have H:∀ᵐ ξ∂volume,ξ∈Ioc (-2:ℝ) 2→measurableLpRep g ξ=g ξ:=
    ae_imp_of_ae_restrict (Lp.memLp g).aestronglyMeasurable.ae_eq_mk.symm
  unfold annularFiniteForward baseν
  rw[←integral_indicator measurableSet_Ioc,←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [H] with ξ h
  have hB:Ioc s t⊆Ioc (-2:ℝ) 2:=fun ξ hξ=>⟨hs.trans_lt hξ.1,hξ.2.trans ht⟩
  by_cases h1:ξ∈Ioc s t
  · rw[indicator_of_mem h1,indicator_of_mem (hB h1),intervalTest,indicator_of_mem (hsub h1),h (hB h1)]
    rfl
  · rw[indicator_of_notMem h1]
    by_cases h2:ξ∈Ioc (-2:ℝ) 2
    · rw[indicator_of_mem h2]
      by_cases h3:ξ∈Ioc l r
      · rw[intervalTest,indicator_of_mem h3,frequencyKernel,hχ ξ h3 h1,zero_mul,zero_mul]
      · rw[intervalTest,indicator_of_notMem h3,zero_mul]
    · rw[indicator_of_notMem h2]
end
end R532.AnnularPhase
