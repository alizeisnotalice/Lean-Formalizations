module
public import R604.ActualHilbertFubini
public import R604.ActualPlaneAE
public import R604.ActualLineFiniteBounds
public import R604.ActualHilbertFiniteBounds
public import R604.ActualPlaneFiniteBounds
@[expose] public section
namespace R604
open Set MeasureTheory Filter Metric
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem actual_mixed_slice_budget {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    (μ:Measure X)(ν:Measure Y)[SFinite μ][SFinite ν]
    (g h:X×Y→ℂ)(hg:Measurable g)(hh:Measurable h)
    (hG:(∫⁻p,ENNReal.ofReal ‖g p‖∂μ.prod ν)≠⊤)(hH:(∫⁻p,ENNReal.ofReal (‖h p‖^2)∂μ.prod ν)≠⊤):
    ∀ᵐy∂ν,(∫⁻x,ENNReal.ofReal ‖g (x,y)‖∂μ)≠⊤∧(∫⁻x,ENNReal.ofReal (‖h (x,y)‖^2)∂μ)≠⊤:=by
  let G:=fun p:X×Y=>ENNReal.ofReal ‖g p‖
  let H:=fun p:X×Y=>ENNReal.ofReal (‖h p‖^2)
  have hGM:Measurable G:=hg.norm.ennreal_ofReal
  have hHM:Measurable H:=(hh.norm.pow_const 2).ennreal_ofReal
  have hGI:(∫⁻y,∫⁻x,G (x,y)∂μ∂ν)≠⊤:=by rw [←lintegral_prod_symm' _ hGM];exact hG
  have hHI:(∫⁻y,∫⁻x,H (x,y)∂μ∂ν)≠⊤:=by rw [←lintegral_prod_symm' _ hHM];exact hH
  filter_upwards [ae_lt_top hGM.lintegral_prod_left' hGI,ae_lt_top hHM.lintegral_prod_left' hHI] with y hy hz
  exact ⟨hy.ne,hz.ne⟩

theorem mixed_integrable_restrict_of_cost {X:Type*}[MeasurableSpace X](μ:Measure X)
    (g h:X→ℂ)(hg:Measurable g)(hh:Measurable h)
    (hG:(∫⁻x,ENNReal.ofReal ‖g x‖∂μ)≠⊤)(hH:(∫⁻x,ENNReal.ofReal (‖h x‖^2)∂μ)≠⊤)
    (A:Set X)(hA:μ A≠⊤):
    Integrable g (μ.restrict A) ∧ Integrable h (μ.restrict A) ∧ Integrable (g+h) (μ.restrict A):=by
  have hI:Integrable g μ:=⟨hg.aestronglyMeasurable,(hasFiniteIntegral_iff_norm g).mpr hG.lt_top⟩
  have hs:Integrable (fun x=>‖h x‖^2) μ:=by
    refine ⟨(hh.norm.pow_const 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (‖h _‖))] using hH.lt_top
  have hIr:Integrable g (μ.restrict A):=hI.mono_measure Measure.restrict_le_self
  have hs':Integrable (fun x=>‖h x‖^2) (μ.restrict A):=hs.mono_measure Measure.restrict_le_self
  have hc:Integrable (fun _:X=>(1:ℝ)) (μ.restrict A):=integrableOn_const hA
  have hHr:Integrable h (μ.restrict A):=by
    apply (hc.add hs').mono' hh.aestronglyMeasurable
    filter_upwards [] with x
    change ‖h x‖≤1+‖h x‖^2
    nlinarith [sq_nonneg (‖h x‖-1/2)]
  exact ⟨hIr,hHr,hIr.add hHr⟩

end
end R604
