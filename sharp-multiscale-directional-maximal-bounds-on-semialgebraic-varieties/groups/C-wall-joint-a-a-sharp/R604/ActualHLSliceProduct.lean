module
public import R604.ActualHLRational

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

variable {Y:Type*} [MeasurableSpace Y] (ν:Measure Y) [SFinite ν]

def slicedHL (g:ℝ×Y→ℝ≥0∞) (p:ℝ×Y):ℝ≥0∞ :=
  realCenteredHL (fun t=>g (t,p.2)) p.1

theorem slicedHL_measurable {g:ℝ×Y→ℝ≥0∞} (hg:Measurable g) :
    Measurable (slicedHL g) := realCenteredHL_joint_measurable g hg

/-- True Fubini square bound on parallel real slices, uniform in
the whole transverse measure space. No assumption of global L¹. -/
theorem slicedHL_strong_two (g:ℝ×Y→ℝ) (hg:Measurable g) (hn:∀p,0≤g p)
    (hFin:(∫⁻p,ENNReal.ofReal (g p^2) ∂(volume.prod ν))≠⊤) :
    (∫⁻p,(slicedHL (fun p=>ENNReal.ofReal (g p)) p)^2 ∂(volume.prod ν))≤
      24*(∫⁻p,ENNReal.ofReal (g p^2) ∂(volume.prod ν)) := by
  let h:ℝ×Y→ℝ≥0∞:=fun p=>ENNReal.ofReal (g p^2)
  have hh:Measurable h:=(hg.pow_const 2).ennreal_ofReal
  have hm:Measurable (fun p=>(slicedHL (fun p=>ENNReal.ofReal (g p)) p)^2):=
    (slicedHL_measurable hg.ennreal_ofReal).pow_const 2
  have hInner:Measurable (fun y:Y=>∫⁻x:ℝ,h (x,y) ∂volume):=hh.lintegral_prod_left'
  have hFinite:(∫⁻y: Y,∫⁻x:ℝ,h (x,y) ∂volume ∂ν)≠⊤:=by
    rw [←lintegral_prod_symm' h hh]
    exact hFin
  have hAE:∀ᵐ y ∂ν,(∫⁻x:ℝ,ENNReal.ofReal (g (x,y)^2) ∂volume)≠⊤:=
    (ae_lt_top hInner hFinite).mono (fun _ hy=>hy.ne)
  rw [lintegral_prod_symm' _ hm]
  change _≤24*(∫⁻p,h p ∂(volume.prod ν))
  rw [lintegral_prod_symm' h hh,←lintegral_const_mul _ hInner]
  apply lintegral_mono_ae
  filter_upwards [hAE] with y hy
  exact realCenteredHL_strong_two (fun x=>g (x,y))
    (hg.comp (measurable_id.prodMk measurable_const)) (fun _=>hn _) hy

/-- True weak (1,1) for the parallel-slice positive maximal operator. -/
theorem slicedHL_weak_one (g:ℝ×Y→ℝ≥0∞) (hg:Measurable g)
    (hFin:(∫⁻p,g p ∂(volume.prod ν))≠⊤) {c:ℝ≥0∞} (hc:0<c) (hct:c≠⊤) :
    (volume.prod ν) {p:ℝ×Y| c<slicedHL g p}≤
      3*(∫⁻p,g p ∂(volume.prod ν))/c := by
  have hm:=slicedHL_measurable hg
  have hInner:Measurable (fun y:Y=>∫⁻x:ℝ,g (x,y) ∂volume):=hg.lintegral_prod_left'
  have hF:(∫⁻y:Y,∫⁻x:ℝ,g (x,y) ∂volume ∂ν)≠⊤:=by
    rw [←lintegral_prod_symm' g hg]
    exact hFin
  have hAE:∀ᵐ y ∂ν,(∫⁻x:ℝ,g (x,y) ∂volume)≠⊤:=
    (ae_lt_top hInner hF).mono (fun _ h=>h.ne)
  rw [Measure.prod_apply_symm (measurableSet_lt measurable_const hm),
    lintegral_prod_symm' g hg]
  have hC:(3:ℝ≥0∞)*(∫⁻y:Y,∫⁻x:ℝ,g (x,y) ∂volume ∂ν)/c =
      ∫⁻y:Y,3*(∫⁻x:ℝ,g (x,y) ∂volume)/c ∂ν := by
    simp only [div_eq_mul_inv]
    rw [←lintegral_const_mul _ hInner]
    have h3:Measurable (fun y:Y=>(3:ℝ≥0∞)*∫⁻x:ℝ,g (x,y) ∂volume):=measurable_const.mul hInner
    exact (lintegral_mul_const (μ:=ν) c⁻¹ h3).symm
  rw [hC]
  apply lintegral_mono_ae
  filter_upwards [hAE] with y hy
  exact realCenteredHL_weak (fun x=>g (x,y))
    (hg.comp (measurable_id.prodMk measurable_const)) hy hc hct

end
end R604
