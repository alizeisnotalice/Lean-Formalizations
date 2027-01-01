module
public import R604.ActualDimHLRational

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

variable {d:ℕ} {Y:Type*} [MeasurableSpace Y] (ν:Measure Y) [SFinite ν]

/-- True Fubini square bound on parallel real slices, uniform in
the whole transverse measure space. No assumption of global L¹. -/
theorem slicedDimHL_strong_two (hd:0<d) (g:Ambient d×Y→ℝ) (hg:Measurable g) (hn:∀p,0≤g p)
    (hFin:(∫⁻p,ENNReal.ofReal (g p^2) ∂(volume.prod ν))≠⊤) :
    (∫⁻p,(slicedDimHL (fun p=>ENNReal.ofReal (g p)) p)^2 ∂(volume.prod ν))≤
      (8*3^d:ℝ≥0∞)*(∫⁻p,ENNReal.ofReal (g p^2) ∂(volume.prod ν)) := by
  let h:Ambient d×Y→ℝ≥0∞:=fun p=>ENNReal.ofReal (g p^2)
  letI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩

  have hh:Measurable h:=(hg.pow_const 2).ennreal_ofReal
  have hm:Measurable (fun p=>(slicedDimHL (fun p=>ENNReal.ofReal (g p)) p)^2):=
    (slicedDimHL_measurable hd _ hg.ennreal_ofReal).pow_const 2
  have hInner:Measurable (fun y:Y=>∫⁻x:Ambient d,h (x,y) ∂volume):=hh.lintegral_prod_left'
  have hFinite:(∫⁻y: Y,∫⁻x:Ambient d,h (x,y) ∂volume ∂ν)≠⊤:=by
    rw [←lintegral_prod_symm' h hh]
    exact hFin
  have hAE:∀ᵐ y ∂ν,(∫⁻x:Ambient d,ENNReal.ofReal (g (x,y)^2) ∂volume)≠⊤:=
    (ae_lt_top hInner hFinite).mono (fun _ hy=>hy.ne)
  rw [lintegral_prod_symm' _ hm]
  change _≤(8*3^d:ℝ≥0∞)*(∫⁻p,h p ∂(volume.prod ν))
  rw [lintegral_prod_symm' h hh,←lintegral_const_mul _ hInner]
  apply lintegral_mono_ae
  filter_upwards [hAE] with y hy
  exact HL.actual_centered_HL_strong_two (hf:=hg.comp (measurable_id.prodMk measurable_const)) (fun _=>hn _) hy

/-- True weak (1,1) for the parallel-slice positive maximal operator. -/
theorem slicedDimHL_weak_one (hd:0<d) (g:Ambient d×Y→ℝ≥0∞) (hg:Measurable g)
    (hFin:(∫⁻p,g p ∂(volume.prod ν))≠⊤) {c:ℝ≥0∞} (hc:0<c) (hct:c≠⊤) :
    (volume.prod ν) {p:Ambient d×Y| c<slicedDimHL g p}≤
      (3:ℝ≥0∞)^d*(∫⁻p,g p ∂(volume.prod ν))/c := by
  have hm:=slicedDimHL_measurable hd _ hg
  have hInner:Measurable (fun y:Y=>∫⁻x:Ambient d,g (x,y) ∂volume):=hg.lintegral_prod_left'
  have hF:(∫⁻y:Y,∫⁻x:Ambient d,g (x,y) ∂volume ∂ν)≠⊤:=by
    rw [←lintegral_prod_symm' g hg]
    exact hFin
  have hAE:∀ᵐ y ∂ν,(∫⁻x:Ambient d,g (x,y) ∂volume)≠⊤:=
    (ae_lt_top hInner hF).mono (fun _ h=>h.ne)
  rw [Measure.prod_apply_symm (measurableSet_lt measurable_const hm),
    lintegral_prod_symm' g hg]
  have hC:((3:ℝ≥0∞)^d)*(∫⁻y:Y,∫⁻x:Ambient d,g (x,y) ∂volume ∂ν)/c =
      ∫⁻y:Y,(3:ℝ≥0∞)^d*(∫⁻x:Ambient d,g (x,y) ∂volume)/c ∂ν := by
    simp only [div_eq_mul_inv]
    rw [←lintegral_const_mul _ hInner]
    have h3:Measurable (fun y:Y=>((3:ℝ≥0∞)^d)*∫⁻x:Ambient d,g (x,y) ∂volume):=measurable_const.mul hInner
    exact (lintegral_mul_const (μ:=ν) c⁻¹ h3).symm
  rw [hC]
  apply lintegral_mono_ae
  filter_upwards [hAE] with y hy
  exact HL.centered_weak_11 hd (fun x=>g (x,y)) hy hc hct

end
end R604
