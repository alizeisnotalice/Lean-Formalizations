module
public import R604.ActualPlaneHLComparison

@[expose] public section
namespace R604
open MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace
noncomputable section

theorem plane_singleton_strong_two_measurable {n d:ℕ} (hd:0<d) (P:PlaneMatrix n)
    (hP:IsPlaneProjection d P) (f:Ambient n→ℂ) (hf:Measurable f)
    (hFin:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≠⊤):
    AEMeasurable (planeMaximal d {P} f) volume ∧
    (∫⁻x,(planeMaximal d {P} f x)^2 ∂volume)≤
      (HL.unitVolume d)^2*(8*3^d)*(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume):=by
  let e:=planeSliceEquiv P hP
  let Y:=(planeSubspace P)ᗮ
  let g:Ambient d×Y→ℝ:=fun p=>‖f (e p)‖
  have hg:Measurable g:=(hf.comp e.measurable).norm
  have hp:=planeSliceEquiv_measurePreserving P hP
  have hInt:(∫⁻p,ENNReal.ofReal (g p^2) ∂(volume.prod volume))=
      ∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume:=hp.lintegral_comp (hf.norm.pow_const 2).ennreal_ofReal
  have hInner:Measurable (fun z:Y=>∫⁻a:Ambient d,ENNReal.ofReal (g (a,z)^2)):=
    (hg.pow_const 2).ennreal_ofReal.lintegral_prod_left'
  have hF:(∫⁻z:Y,∫⁻a:Ambient d,ENNReal.ofReal (g (a,z)^2))≠⊤:=by
    rw [←lintegral_prod_symm' _ (hg.pow_const 2).ennreal_ofReal,hInt]
    exact hFin
  have hAe:∀ᵐz:Y ∂volume,(∫⁻a:Ambient d,ENNReal.ofReal (g (a,z)^2))≠⊤:=
    (ae_lt_top hInner hF).mono (fun _ h=>h.ne)
  have hAeP:∀ᵐp:Ambient d×Y ∂volume,(∫⁻a:Ambient d,ENNReal.ofReal (g (a,p.2)^2))≠⊤:=
    Measure.quasiMeasurePreserving_snd.ae hAe
  have hEq:(fun p=>planeMaximal d {P} f (e p))=ᵐ[volume]
      fun p=>HL.unitVolume d*slicedDimHL (fun p=>ENNReal.ofReal (g p)) p:=by
    filter_upwards [hAeP] with p hP'
    exact planeSlice_maximal_eq_good hd P hP f hf p hP'
  have hm:Measurable (fun p=>HL.unitVolume d*slicedDimHL (fun p=>ENNReal.ofReal (g p)) p):=
    measurable_const.mul (slicedDimHL_measurable hd _ hg.ennreal_ofReal)
  have hMap:=hp.symm e
  constructor
  · have hEq':planeMaximal d {P} f=ᵐ[volume] fun x=>HL.unitVolume d*slicedDimHL (fun p=>ENNReal.ofReal (g p)) (e.symm x):=by
      filter_upwards [hMap.quasiMeasurePreserving.ae_eq_comp hEq] with x hx
      simpa only [Function.comp_apply,MeasurableEquiv.apply_symm_apply] using hx
    exact (hm.comp e.symm.measurable).aemeasurable.congr hEq'.symm
  · rw [←hp.lintegral_comp_emb e.measurableEmbedding]
    have hh:(∫⁻p,(planeMaximal d {P} f (e p))^2)=
        (HL.unitVolume d)^2*(∫⁻p,(slicedDimHL (fun p=>ENNReal.ofReal (g p)) p)^2):=by
      rw [←lintegral_const_mul _ ((slicedDimHL_measurable hd _ hg.ennreal_ofReal).pow_const 2)]
      apply lintegral_congr_ae
      filter_upwards [hEq] with p he
      rw [he,mul_pow]
    rw [hh,←hInt,mul_assoc]
    exact mul_le_mul' le_rfl (slicedDimHL_strong_two volume hd g hg (fun _=>norm_nonneg _) (hInt.symm ▸ hFin))

theorem plane_singleton_weak_one_measurable {n d:ℕ} (hd:0<d) (P:PlaneMatrix n)
    (hP:IsPlaneProjection d P) (f:Ambient n→ℂ) (hf:Measurable f)
    (hFin:(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)≠⊤)
    {c:ℝ≥0∞} (hc:0<c) (hct:c≠⊤):
    volume {x|c<planeMaximal d {P} f x}≤
      HL.unitVolume d*(3:ℝ≥0∞)^d*(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)/c:=by
  let e:=planeSliceEquiv P hP
  let Y:=(planeSubspace P)ᗮ
  let g:Ambient d×Y→ℝ≥0∞:=fun p=>ENNReal.ofReal ‖f (e p)‖
  have hg:Measurable g:=(hf.comp e.measurable).norm.ennreal_ofReal
  have he:=planeSliceEquiv_measurePreserving P hP
  have hInt:(∫⁻p,g p ∂(volume.prod volume))=∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume:=he.lintegral_comp hf.norm.ennreal_ofReal
  let v:=HL.unitVolume d
  have hv:0<v:=HL.unitVolume_pos d
  have hvf:v≠⊤:=HL.unitVolume_ne_top d
  have hcv:0<c/v:=ENNReal.div_pos hc.ne' hvf
  have hcvf:c/v≠⊤:=ENNReal.div_ne_top hct hv.ne'
  let B:Set (Ambient d×Y):={p|c/v<slicedDimHL g p}
  have hB:MeasurableSet B:=measurableSet_lt measurable_const (slicedDimHL_measurable hd _ hg)
  have hSub:{x|c<planeMaximal d {P} f x}⊆e.symm ⁻¹' B:=by
    intro x hx
    change c/v<slicedDimHL g (e.symm x)
    have H:=planeSlice_maximal_le hd P hP f (e.symm x)
    rw [MeasurableEquiv.apply_symm_apply] at H
    apply (ENNReal.div_lt_iff (Or.inl hv.ne') (Or.inl hvf)).mpr
    change planeMaximal d {P} f x≤v*slicedDimHL g (e.symm x) at H
    simpa only [mul_comm] using lt_of_lt_of_le hx H
  apply (measure_mono hSub).trans
  rw [(he.symm e).measure_preimage hB.nullMeasurableSet,←hInt]
  have H:=slicedDimHL_weak_one volume hd g hg (hInt.symm ▸ hFin) hcv hcvf
  apply H.trans_eq
  simp only [div_eq_mul_inv,ENNReal.mul_inv (Or.inl hc.ne') (Or.inl hct),inv_inv]
  change _=v*3^d*(∫⁻p,g p ∂(volume.prod volume))*c⁻¹
  ac_rfl

end
end R604
