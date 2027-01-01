module
public import Gap.Recovery.ActualPhaseP31AccumulatedBounds
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {n:ℕ}{V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V][CompleteSpace V]
  [MeasurableSpace V][BorelSpace V][SecondCountableTopology V]
  {T a:ℝ}

theorem P31_late_integral_ae {F:ℝ→Amb n→V}
    (hF:Measurable (Function.uncurry F))
    (hZ:∀ᵐt∂logTime T, t≤a→∀ᵐx∂round n,F t x=0):
    ∀ᵐx∂round n,(∫t,F t x∂logTime T)=∫t,F t x∂(logTime T).restrict (Ioi a):=by
  let S: Set (ℝ×Amb n):={z|z.1≤a→F z.1 z.2=0}
  have hS:MeasurableSet S:=by
    have he:S={z:ℝ×Amb n|a<z.1}∪{z:ℝ×Amb n|F z.1 z.2=0}:=by
      ext z; simp [S,not_le,imp_iff_not_or]
    rw [he]
    exact (measurableSet_lt measurable_const measurable_fst).union (measurableSet_eq_fun hF measurable_const)
  have hProd:∀ᵐz∂(logTime T).prod (round n),z∈S:=by
    apply (Measure.ae_prod_iff_ae_ae hS).mpr
    filter_upwards [hZ] with t ht
    by_cases he:t≤a
    · filter_upwards [ht he] with x hx
      exact fun _=>hx
    · exact ae_of_all _ fun x hx=>False.elim (he hx)
  have hp:=Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hProd)
  filter_upwards [hp] with x hx
  rw [←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [hx] with t ht
  by_cases he:t∈Ioi a
  · rw [indicator_of_mem he]
  · rw [indicator_of_notMem he]
    exact ht (le_of_not_gt he)
end YauGap.Recovery
