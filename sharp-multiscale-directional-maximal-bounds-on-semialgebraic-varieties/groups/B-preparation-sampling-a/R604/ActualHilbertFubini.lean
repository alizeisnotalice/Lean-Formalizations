module
public import R604.ActualHilbertSlice

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

theorem memLp_two_of_lintegral_sq {f:ℝ→ℂ} (hf:Measurable f)
    (hFin:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≠⊤):MemLp f 2:=by
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  refine ⟨(hf.norm.pow_const 2).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (‖f _‖))] using hFin.lt_top

theorem integrable_of_lintegral_norm {f:ℝ→ℂ} (hf:Measurable f)
    (hFin:(∫⁻x,ENNReal.ofReal ‖f x‖)≠⊤):Integrable f :=
  ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_norm f).mpr hFin.lt_top⟩

variable {Y:Type*} [MeasurableSpace Y] (ν:Measure Y) [SFinite ν]

theorem slicedHilbert_strong_two (f:ℝ×Y→ℂ) (hf:Measurable f)
    (hFin:(∫⁻p,ENNReal.ofReal (‖f p‖^2) ∂(volume.prod ν))≠⊤) :
    (∫⁻p,(slicedHilbert f p)^2 ∂(volume.prod ν))≤24576*(∫⁻p,ENNReal.ofReal (‖f p‖^2) ∂(volume.prod ν)) := by
  let h:ℝ×Y→ℝ≥0∞:=fun p=>ENNReal.ofReal (‖f p‖^2)
  have hh:Measurable h:=(hf.norm.pow_const 2).ennreal_ofReal
  have hm:Measurable (fun p=>(slicedHilbert f p)^2):=(slicedHilbert_measurable f hf).pow_const 2
  have hInner:Measurable (fun y:Y=>∫⁻x:ℝ,h (x,y)):=hh.lintegral_prod_left'
  have hF:(∫⁻y:Y,∫⁻x:ℝ,h (x,y) ∂volume ∂ν)≠⊤:=by
    rw [←lintegral_prod_symm' h hh]
    exact hFin
  have hAE:∀ᵐy∂ν,(∫⁻x:ℝ,ENNReal.ofReal (‖f (x,y)‖^2))≠⊤:=
    (ae_lt_top hInner hF).mono (fun _ h=>h.ne)
  rw [lintegral_prod_symm' _ hm]
  change _≤24576*(∫⁻p,h p ∂(volume.prod ν))
  rw [lintegral_prod_symm' h hh,←lintegral_const_mul _ hInner]
  apply lintegral_mono_ae
  filter_upwards [hAE] with y hy
  let F:ℝ→ℂ:=fun x=>f (x,y)
  have hM:Measurable F:=hf.comp (measurable_id.prodMk measurable_const)
  have hL:=memLp_two_of_lintegral_sq hM hy
  have hEq:∀x:ℝ,slicedHilbert f (x,y)=realHilbertMax F x:=fun x=>(realHilbertMax_eq_rat F hL x).symm
  simp_rw [hEq]
  exact (realHilbertMax_strong_two F hL).2

theorem slicedHilbert_weak_one (f:ℝ×Y→ℂ) (hf:Measurable f)
    (hFin:(∫⁻p,ENNReal.ofReal ‖f p‖ ∂(volume.prod ν))≠⊤) {t:ℝ} (ht:0<t) :
    ENNReal.ofReal t*(volume.prod ν) {p|ENNReal.ofReal (4*t)<slicedHilbert f p}≤
      100000*(∫⁻p,ENNReal.ofReal ‖f p‖ ∂(volume.prod ν)) := by
  let h:ℝ×Y→ℝ≥0∞:=fun p=>ENNReal.ofReal ‖f p‖
  have hh:Measurable h:=hf.norm.ennreal_ofReal
  have hm:=slicedHilbert_measurable f hf
  have hSet:MeasurableSet {p|ENNReal.ofReal (4*t)<slicedHilbert f p}:=measurableSet_lt measurable_const hm
  have hInner:Measurable (fun y:Y=>∫⁻x:ℝ,h (x,y)):=hh.lintegral_prod_left'
  have hF:(∫⁻y:Y,∫⁻x:ℝ,h (x,y) ∂volume ∂ν)≠⊤:=by
    rw [←lintegral_prod_symm' h hh]
    exact hFin
  have hAE:∀ᵐy∂ν,(∫⁻x:ℝ,ENNReal.ofReal ‖f (x,y)‖)≠⊤:=
    (ae_lt_top hInner hF).mono (fun _ h=>h.ne)
  rw [Measure.prod_apply_symm hSet]
  change ENNReal.ofReal t*(∫⁻y:Y,volume {x:ℝ|ENNReal.ofReal (4*t)<slicedHilbert f (x,y)} ∂ν)≤
    100000*(∫⁻p,h p ∂(volume.prod ν))
  have hMeasure:Measurable (fun y:Y=>volume {x:ℝ|ENNReal.ofReal (4*t)<slicedHilbert f (x,y)}):=by
    exact measurable_measure_prodMk_right hSet
  rw [←lintegral_const_mul _ hMeasure,lintegral_prod_symm' h hh,←lintegral_const_mul _ hInner]
  apply lintegral_mono_ae
  filter_upwards [hAE] with y hy
  let F:ℝ→ℂ:=fun x=>f (x,y)
  have hM:Measurable F:=hf.comp (measurable_id.prodMk measurable_const)
  have hI:=integrable_of_lintegral_norm hM hy
  have hEq:∀x:ℝ,slicedHilbert f (x,y)=realHilbertMax F x:=fun x=>(realHilbertMax_eq_rat_L1 F hI x).symm
  simp_rw [hEq]
  exact realHilbertMax_weak_all F hI ht

theorem line_unit_hilbert_strong_two_measurable (n:ℕ) {u:Ambient (n+1)} (hu:‖u‖=1)
    (f:Ambient (n+1)→ℂ) (hf:Measurable f)
    (hFin:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≠⊤) :
    AEMeasurable (lineHilbertMaximal {u} f) volume ∧
    (∫⁻x,(lineHilbertMaximal {u} f x)^2 ∂volume)≤24576*(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume) := by
  let e:=directionSliceEquiv n u
  let g:ℝ×(Fin n→ℝ)→ℂ:=fun p=>f (e p)
  have hg:Measurable g:=hf.comp e.measurable
  have hp:=directionSliceEquiv_measurePreserving n u
  have hInt:(∫⁻p,ENNReal.ofReal (‖g p‖^2) ∂(volume.prod volume))=
      ∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume:=
    hp.lintegral_comp (hf.norm.pow_const 2).ennreal_ofReal
  have hInner:Measurable (fun z:Fin n→ℝ=>∫⁻a:ℝ,ENNReal.ofReal (‖g (a,z)‖^2)):=
    (hg.norm.pow_const 2).ennreal_ofReal.lintegral_prod_left'
  have hF:(∫⁻z:Fin n→ℝ,∫⁻a:ℝ,ENNReal.ofReal (‖g (a,z)‖^2))≠⊤ := by
    rw [←lintegral_prod_symm' _ (hg.norm.pow_const 2).ennreal_ofReal,hInt]
    exact hFin
  have hAe:∀ᵐz:Fin n→ℝ ∂volume,(∫⁻a:ℝ,ENNReal.ofReal (‖g (a,z)‖^2))≠⊤ :=
    (ae_lt_top hInner hF).mono (fun _ h=>h.ne)
  have hAeP:∀ᵐ p:ℝ×(Fin n→ℝ) ∂volume,(∫⁻a:ℝ,ENNReal.ofReal (‖g (a,p.2)‖^2))≠⊤ :=
    Measure.quasiMeasurePreserving_snd.ae hAe
  have hEq:(fun p=>lineHilbertMaximal {u} f (e p)) =ᵐ[volume] slicedHilbert g := by
    filter_upwards [hAeP] with p hP
    rw [lineHilbertMax_slice_eq n hu]
    exact realHilbertMax_eq_rat _ (memLp_two_of_lintegral_sq (hg.comp (measurable_id.prodMk measurable_const)) hP) p.1
  have hm:=slicedHilbert_measurable g hg
  have hMap:=hp.symm e
  constructor
  · have hEq':lineHilbertMaximal {u} f =ᵐ[volume] fun x=>slicedHilbert g (e.symm x):=by
      filter_upwards [hMap.quasiMeasurePreserving.ae_eq_comp hEq] with x hx
      simpa only [Function.comp_apply,MeasurableEquiv.apply_symm_apply] using hx
    exact (hm.comp e.symm.measurable).aemeasurable.congr hEq'.symm
  · rw [←hp.lintegral_comp_emb e.measurableEmbedding]
    have hh:(∫⁻p,(lineHilbertMaximal {u} f (e p))^2)=
        ∫⁻p,(slicedHilbert g p)^2:=by
      apply lintegral_congr_ae
      filter_upwards [hEq] with p he
      rw [he]
    rw [hh,←hInt]
    exact slicedHilbert_strong_two volume g hg (hInt.symm ▸ hFin)

theorem line_unit_hilbert_weak_one_measurable (n:ℕ) {u:Ambient (n+1)} (hu:‖u‖=1)
    (f:Ambient (n+1)→ℂ) (hf:Measurable f)
    (hFin:(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)≠⊤) {t:ℝ} (ht:0<t) :
    ENNReal.ofReal t*volume {x|ENNReal.ofReal (4*t)<lineHilbertMaximal {u} f x}≤
      100000*(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume) := by
  let e:=directionSliceEquiv n u
  let g:ℝ×(Fin n→ℝ)→ℂ:=fun p=>f (e p)
  have hg:Measurable g:=hf.comp e.measurable
  have hp:=directionSliceEquiv_measurePreserving n u
  have hInt:(∫⁻p,ENNReal.ofReal ‖g p‖ ∂(volume.prod volume))=
      ∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume:=
    hp.lintegral_comp hf.norm.ennreal_ofReal
  have hInner:Measurable (fun z:Fin n→ℝ=>∫⁻a:ℝ,ENNReal.ofReal ‖g (a,z)‖):=
    hg.norm.ennreal_ofReal.lintegral_prod_left'
  have hF:(∫⁻z:Fin n→ℝ,∫⁻a:ℝ,ENNReal.ofReal ‖g (a,z)‖)≠⊤ := by
    rw [←lintegral_prod_symm' _ hg.norm.ennreal_ofReal,hInt]
    exact hFin
  have hAe:∀ᵐz:Fin n→ℝ ∂volume,(∫⁻a:ℝ,ENNReal.ofReal ‖g (a,z)‖)≠⊤ :=
    (ae_lt_top hInner hF).mono (fun _ h=>h.ne)
  have hAeP:∀ᵐ p:ℝ×(Fin n→ℝ) ∂volume,(∫⁻a:ℝ,ENNReal.ofReal ‖g (a,p.2)‖)≠⊤ :=
    Measure.quasiMeasurePreserving_snd.ae hAe
  have hEq:(fun p=>lineHilbertMaximal {u} f (e p)) =ᵐ[volume] slicedHilbert g := by
    filter_upwards [hAeP] with p hP
    rw [lineHilbertMax_slice_eq n hu]
    exact realHilbertMax_eq_rat_L1 _ (integrable_of_lintegral_norm (hg.comp (measurable_id.prodMk measurable_const)) hP) p.1
  let B:Set (ℝ×(Fin n→ℝ)):={p|ENNReal.ofReal (4*t)<slicedHilbert g p}
  have hB:MeasurableSet B:=measurableSet_lt measurable_const (slicedHilbert_measurable g hg)
  have hMap:=hp.symm e
  have hEq':lineHilbertMaximal {u} f =ᵐ[volume] fun x=>slicedHilbert g (e.symm x):=by
    filter_upwards [hMap.quasiMeasurePreserving.ae_eq_comp hEq] with x hx
    simpa only [Function.comp_apply,MeasurableEquiv.apply_symm_apply] using hx
  have hSets:{x|ENNReal.ofReal (4*t)<lineHilbertMaximal {u} f x} =ᵐ[volume] e.symm ⁻¹' B:=by
    apply Filter.eventuallyEqSet_iff.mpr
    filter_upwards [hEq'] with x hx
    change ENNReal.ofReal (4*t)<lineHilbertMaximal {u} f x ↔ ENNReal.ofReal (4*t)<slicedHilbert g (e.symm x)
    rw [hx]
  rw [measure_congr hSets,hMap.measure_preimage hB.nullMeasurableSet,←hInt]
  exact slicedHilbert_weak_one volume g hg (hInt.symm ▸ hFin) ht

end
end R604
