module
public import R604.ActualLineSliceStrong

@[expose] public section
namespace R604
open MeasureTheory Set Filter Metric
open scoped ENNReal
noncomputable section

/-- Almost every transverse slice sees the same input representative
at almost every longitudinal location, simultaneously for all radii. -/
theorem line_unit_shift_ae (n:ℕ) {u:Ambient (n+1)} (hu:‖u‖=1)
    {f g:Ambient (n+1)→ℂ} (hfg:f =ᵐ[volume] g) :
    ∀ᵐx:Ambient (n+1) ∂volume, ∀ᵐt:ℝ ∂volume, f (x-t • u)=g (x-t • u) := by
  let e:=directionSliceEquiv n u
  have he:=directionSliceEquiv_measurePreserving n u
  have hP:(fun p=>f (e p)) =ᵐ[volume] fun p=>g (e p):=
    he.quasiMeasurePreserving.ae_eq_comp hfg
  have hs:∀ᵐp:(Fin n→ℝ)×ℝ ∂volume,f (e p.swap)=g (e p.swap):=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hP
  have hSlices:∀ᵐz:(Fin n→ℝ) ∂volume,∀ᵐa:ℝ ∂volume,f (e (a,z))=g (e (a,z)):=
    Measure.ae_ae_of_ae_prod hs
  have hB:∀ᵐp:ℝ×(Fin n→ℝ) ∂volume,∀ᵐa:ℝ ∂volume,f (e (a,p.2))=g (e (a,p.2)):=
    Measure.quasiMeasurePreserving_snd.ae hSlices
  have hMap:=he.symm e
  filter_upwards [hMap.quasiMeasurePreserving.ae hB] with x hx
  have hT:=((volume:Measure ℝ).measurePreserving_sub_left (e.symm x).1).quasiMeasurePreserving.ae hx
  filter_upwards [hT] with t ht
  change f (e ((e.symm x).1-t,(e.symm x).2))=g (e ((e.symm x).1-t,(e.symm x).2)) at ht
  rw [directionSliceEquiv_shift n hu,Prod.mk.eta,MeasurableEquiv.apply_symm_apply] at ht
  exact ht

theorem line_unit_maximal_ae_eq (n:ℕ) {u:Ambient (n+1)} (hu:‖u‖=1)
    {f g:Ambient (n+1)→ℂ} (hfg:f =ᵐ[volume] g) :
    lineMaximal {u} f =ᵐ[volume] lineMaximal {u} g := by
  filter_upwards [line_unit_shift_ae n hu hfg] with x hx
  unfold lineMaximal
  simp only [Finset.mem_singleton,iSup_iSup_eq_left]
  congr 1
  funext r
  congr 1
  funext hr
  unfold lineAverage
  congr 2
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hx] with t ht _
  rw [ht]

theorem line_unit_hilbert_ae_eq (n:ℕ) {u:Ambient (n+1)} (hu:‖u‖=1)
    {f g:Ambient (n+1)→ℂ} (hfg:f =ᵐ[volume] g) :
    lineHilbertMaximal {u} f =ᵐ[volume] lineHilbertMaximal {u} g := by
  filter_upwards [line_unit_shift_ae n hu hfg] with x hx
  unfold lineHilbertMaximal
  simp only [Finset.mem_singleton,iSup_iSup_eq_left]
  congr 1
  funext r
  congr 1
  funext hr
  unfold lineHilbertTruncation
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hx] with t ht
  rw [ht]

theorem line_unit_weak_one_measurable (n:ℕ) {u:Ambient (n+1)} (hu:‖u‖=1)
    (f:Ambient (n+1)→ℂ) (hf:Measurable f)
    (hFin:(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)≠⊤)
    {c:ℝ≥0∞} (hc:0<c) (hct:c≠⊤) :
    volume {x|c<lineMaximal {u} f x} ≤ 3*(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)/c := by
  let e:=directionSliceEquiv n u
  let g:ℝ×(Fin n→ℝ)→ℝ≥0∞:=fun p=>ENNReal.ofReal ‖f (e p)‖
  have hg:Measurable g:=(hf.comp e.measurable).norm.ennreal_ofReal
  have he:=directionSliceEquiv_measurePreserving n u
  have hInt:(∫⁻p,g p ∂(volume.prod volume))=∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume:=
    he.lintegral_comp hf.norm.ennreal_ofReal
  let B:Set (ℝ×(Fin n→ℝ)):={p|c<slicedHL g p}
  have hB:MeasurableSet B:=measurableSet_lt measurable_const (slicedHL_measurable hg)
  have hSub:{x|c<lineMaximal {u} f x}⊆e.symm ⁻¹' B:=by
    intro x hx
    change c<slicedHL g (e.symm x)
    have hv:=lineSlice_maximal_le n hu f hf (e.symm x)
    rw [MeasurableEquiv.apply_symm_apply] at hv
    exact lt_of_lt_of_le hx hv
  apply (measure_mono hSub).trans
  rw [(he.symm e).measure_preimage hB.nullMeasurableSet,←hInt]
  exact slicedHL_weak_one volume g hg (hInt.symm ▸ hFin) hc hct

theorem line_unit_strong_two (n:ℕ) {u:Ambient (n+1)} (hu:‖u‖=1)
    (f:Ambient (n+1)→ℂ) (hf:AEStronglyMeasurable f volume)
    (hFin:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≠⊤) :
    AEMeasurable (lineMaximal {u} f) volume ∧
    (∫⁻x,(lineMaximal {u} f x)^2 ∂volume)≤24*(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume) := by
  let g:=hf.mk f
  have hg:Measurable g:=hf.stronglyMeasurable_mk.measurable
  have heq:f =ᵐ[volume] g:=hf.ae_eq_mk
  have hi:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)=∫⁻x,ENNReal.ofReal (‖g x‖^2) ∂volume:=by
    apply lintegral_congr_ae
    filter_upwards [heq] with x hx
    rw [hx]
  have H:=line_unit_strong_two_measurable n hu g hg (hi ▸ hFin)
  have hM:=line_unit_maximal_ae_eq n hu heq
  refine ⟨H.1.congr hM.symm,?_⟩
  have hI:(∫⁻x,(lineMaximal {u} f x)^2 ∂volume)=∫⁻x,(lineMaximal {u} g x)^2 ∂volume:=by
    apply lintegral_congr_ae
    filter_upwards [hM] with x hx
    rw [hx]
  rw [hI,hi]
  exact H.2

theorem line_unit_weak_one (n:ℕ) {u:Ambient (n+1)} (hu:‖u‖=1)
    (f:Ambient (n+1)→ℂ) (hf:AEStronglyMeasurable f volume)
    (hFin:(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)≠⊤)
    {c:ℝ≥0∞} (hc:0<c) (hct:c≠⊤) :
    volume {x|c<lineMaximal {u} f x} ≤ 3*(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)/c := by
  let g:=hf.mk f
  have hg:Measurable g:=hf.stronglyMeasurable_mk.measurable
  have heq:f =ᵐ[volume] g:=hf.ae_eq_mk
  have hi:(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)=∫⁻x,ENNReal.ofReal ‖g x‖ ∂volume:=by
    apply lintegral_congr_ae
    filter_upwards [heq] with x hx
    rw [hx]
  have hM:=line_unit_maximal_ae_eq n hu heq
  have hSets:{x|c<lineMaximal {u} f x} =ᵐ[volume] {x|c<lineMaximal {u} g x}:=by
    apply Filter.eventuallyEqSet_iff.mpr
    filter_upwards [hM] with x hx
    simp only [mem_setOf_eq,hx]
  rw [measure_congr hSets,hi]
  exact line_unit_weak_one_measurable n hu g hg (hi ▸ hFin) hc hct

end
end R604
