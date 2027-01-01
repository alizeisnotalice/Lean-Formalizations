module
public import Gap.Recovery.Section10.ActualPhaseP32WedgeBudget
@[expose] public noncomputable section
namespace YauGap.Endpoint
open MeasureTheory Filter Set Geometry Heat Selection Moving Mixed Limit Recovery
open scoped ContDiff NNReal ENNReal InnerProductSpace Topology

theorem phase_exterior_from_actual_product {n:ℕ}(R:Finset ℕ){T:ℝ}
    (F:Amb n×(ℕ×ℝ)→Amb n)(G:Amb n×(ℕ×ℝ)→TensorCoordinates n)
    (hF:Measurable F)(hG:Measurable G)
    (hSlice:∀ i∈R,∀ t∈Ioc 0 T,∃ (q:Form n)(d:Two n),
      (q=ᵐ[round n] fun x=>F (x,i,t))∧(d=ᵐ[round n] fun x=>G (x,i,t))∧Exterior q d)
    {B₀ B₁:ℝ}(hB₀:0≤B₀)(hB₁:0≤B₁)
    (hV:(∫⁻z,ENNReal.ofReal (‖F z‖^2)∂(round n).prod (dyadicLogTime R T))≤ENNReal.ofReal B₀)
    (hD:(∫⁻z,ENNReal.ofReal (‖G z‖^2)∂(round n).prod (dyadicLogTime R T))≤ENNReal.ofReal B₁):
    ∃ X:DyadicExteriorFamily n R T,X.form=F∧X.derivative=G∧
      (∫z,‖X.form z‖^2∂(round n).prod (dyadicLogTime R T))≤B₀∧
      (∫z,‖X.derivative z‖^2∂(round n).prod (dyadicLogTime R T))≤B₁:=by
  classical
  have hex (z:ℕ×ℝ)(hz:z.1∈R∧z.2∈Ioc 0 T):=hSlice z.1 hz.1 z.2 hz.2
  choose q₀ d₀ hq₀ hd₀ hExt₀ using hex
  let q (z:ℕ×ℝ):Form n:=if h:z.1∈R∧z.2∈Ioc 0 T then q₀ z h else 0
  let d (z:ℕ×ℝ):Two n:=if h:z.1∈R∧z.2∈Ioc 0 T then d₀ z h else 0
  have hq (i:ℕ)(hi:i∈R)(t:ℝ)(ht:t∈Ioc 0 T):q (i,t)=ᵐ[round n] fun x=>F (x,i,t):=by
    rw [show q (i,t)=q₀ (i,t) ⟨hi,ht⟩ by unfold q; exact dif_pos ⟨hi,ht⟩]
    exact hq₀ (i,t) ⟨hi,ht⟩
  have hd (i:ℕ)(hi:i∈R)(t:ℝ)(ht:t∈Ioc 0 T):d (i,t)=ᵐ[round n] fun x=>G (x,i,t):=by
    rw [show d (i,t)=d₀ (i,t) ⟨hi,ht⟩ by unfold d; exact dif_pos ⟨hi,ht⟩]
    exact hd₀ (i,t) ⟨hi,ht⟩
  have hExt (i:ℕ)(hi:i∈R)(t:ℝ)(ht:t∈Ioc 0 T):Exterior (q (i,t)) (d (i,t)):=by
    rw [show q (i,t)=q₀ (i,t) ⟨hi,ht⟩ by unfold q; exact dif_pos ⟨hi,ht⟩,
      show d (i,t)=d₀ (i,t) ⟨hi,ht⟩ by unfold d; exact dif_pos ⟨hi,ht⟩]
    exact hExt₀ (i,t) ⟨hi,ht⟩
  apply dyadic_exterior_from_slices R F G hF hG q d hq hd hExt hB₀ hB₁
  · rw [lintegral_prod_symm _ (hF.norm.pow_const (2:ℕ)).ennreal_ofReal.aemeasurable] at hV
    refine (le_of_eq (lintegral_congr_ae ?_)).trans hV
    filter_upwards [ae_dyadic_logTime_mem R T] with z hz
    rw [hilbert_Lp_normSq,ofReal_integral_eq_lintegral_ofReal
      ((Lp.memLp (q z)).integrable_norm_pow (p:=2) (by norm_num))
      (ae_of_all _ fun _=>sq_nonneg _)]
    apply lintegral_congr_ae
    filter_upwards [hq z.1 hz.1 z.2 hz.2] with x hx
    rw [hx]
  · rw [lintegral_prod_symm _ (hG.norm.pow_const (2:ℕ)).ennreal_ofReal.aemeasurable] at hD
    refine (le_of_eq (lintegral_congr_ae ?_)).trans hD
    filter_upwards [ae_dyadic_logTime_mem R T] with z hz
    rw [hilbert_Lp_normSq,ofReal_integral_eq_lintegral_ofReal
      ((Lp.memLp (d z)).integrable_norm_pow (p:=2) (by norm_num))
      (ae_of_all _ fun _=>sq_nonneg _)]
    apply lintegral_congr_ae
    filter_upwards [hd z.1 hz.1 z.2 hz.2] with x hx
    rw [hx]
end YauGap.Endpoint
