module
public import R532.OtherEdge.CZBadEstimate

@[expose] public section
namespace R532.OtherEdge
open MeasureTheory Set Filter CFJLZ36 Metric Function
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 6000000

theorem lpBad_L1_off {s:ℝ}(hs:0<s):
    ∃D>0,∀{f:ℝ→ℂ},Measurable f→Integrable f→∀(lam:ℝ)(I:Finset ℕ),
      (∫⁻x in (enlargedBadSet f lam)ᶜ,∑j∈I,‖lpConvolution s j (badPart f lam) x‖ₑ)≤
        ENNReal.ofReal D*(∫⁻x,‖badPart f lam x‖ₑ):=by
  obtain ⟨D,hD,H⟩:=lpDifference_integral hs
  refine ⟨D,hD,?_⟩
  intro f hf hI lam I
  let b:=badPart f lam
  let E:=(enlargedBadSet f lam)ᶜ
  let A:=fun (Q:BadIndex f lam)(x y:ℝ)=>
    (∑j∈I,lpDifference s j (dyadicCenter Q.val) x y)*‖b y‖ₑ
  have hb:Measurable b:=badPart_measurable hf _
  have hm(Q:BadIndex f lam):Measurable (fun z:ℝ×ℝ=>A Q z.1 z.2):=
    (Finset.measurable_sum _ (fun j _=>lpDifference_measurable hs j (dyadicCenter Q.val))).mul (hb.comp measurable_snd).eNorm
  have hP (x:ℝ): (∑j∈I,‖lpConvolution s j b x‖ₑ)≤
    ∑'Q:BadIndex f lam,∫⁻y in dyadicCell Q.val,A Q x y:=by
    refine (Finset.sum_le_sum (fun j _=>lpBad_pointwise hs hf hI lam j x)).trans ?_
    rw [←Summable.tsum_finsetSum (fun _ _=>ENNReal.summable)]
    apply tsum_le_tsum
    intro Q
    unfold A
    simp_rw [Finset.sum_mul]
    rw [lintegral_finsetSum I]
    intro j hj
    exact ((lpDifference_measurable hs j (dyadicCenter Q.val)).comp (measurable_const.prodMk measurable_id)).mul hb.eNorm
  refine (lintegral_mono hP).trans ?_
  have hMeas(Q:BadIndex f lam):Measurable (fun x=>∫⁻y in dyadicCell Q.val,A Q x y):=(hm Q).lintegral_prod_right'
  rw [lintegral_tsum (fun Q=>(hMeas Q).aemeasurable)]
  have hLocal(Q:BadIndex f lam):
      (∫⁻x in E,∫⁻y in dyadicCell Q.val,A Q x y)≤ENNReal.ofReal D*(∫⁻y in dyadicCell Q.val,‖b y‖ₑ):=by
    rw [lintegral_lintegral_swap (hm Q).aemeasurable]
    rw [←lintegral_const_mul _ hb.eNorm]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (dyadicCell_measurable Q.val)] with y hy
    have hMj(j:ℕ):Measurable (fun x:ℝ=>lpDifference s j (dyadicCenter Q.val) x y):=by
      unfold lpDifference
      exact (((lpKernel_continuous hs j).measurable.comp (measurable_id.sub_const _)).sub ((lpKernel_continuous hs j).measurable.comp (measurable_id.sub_const _))).eNorm
    have hMeas':Measurable (fun x:ℝ=>∑j∈I,lpDifference s j (dyadicCenter Q.val) x y):=Finset.measurable_sum _ (fun j _=>hMj j)
    unfold A
    rw [lintegral_mul_const _ hMeas']
    have hSubset:E⊆(enlargedCell Q.val)ᶜ:=by
      intro x hx hQ
      exact hx (mem_iUnion.mpr ⟨Q,hQ⟩)
    have hbound:(∫⁻x in E,∑j∈I,lpDifference s j (dyadicCenter Q.val) x y)≤ENNReal.ofReal D:=
      (lintegral_mono' (Measure.restrict_mono hSubset le_rfl) le_rfl).trans (H I Q.val hy)
    exact mul_le_mul_left hbound _
  refine (tsum_le_tsum hLocal).trans ?_
  rw [ENNReal.tsum_mul_left,←lintegral_iUnion (s:=fun Q:BadIndex f lam=>dyadicCell Q.val)
    (fun Q=>dyadicCell_measurable Q.val) (badIndex_disjoint f lam)]
  exact mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _

end
end R532.OtherEdge
