module
public import R604.ActualPlaneMeasurableBounds

@[expose] public section
namespace R604
open MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace
noncomputable section

/-- Actual all-radii representative invariance on the d-dimensional
orthogonal Haar slices of the physical plane, not just a.e. per radius. -/
theorem plane_maximal_ae_eq {n d:ℕ} (P:PlaneMatrix n) (hP:IsPlaneProjection d P)
    {f g:Ambient n→ℂ} (hfg:f =ᵐ[volume] g):
    planeMaximal d {P} f=ᵐ[volume] planeMaximal d {P} g:=by
  let e:=planeSliceEquiv P hP
  let Y:=(planeSubspace P)ᗮ
  have he:=planeSliceEquiv_measurePreserving P hP
  have hP':(fun p=>f (e p))=ᵐ[volume] fun p=>g (e p):=
    he.quasiMeasurePreserving.ae_eq_comp hfg
  have hs:∀ᵐp:Y×Ambient d ∂volume,f (e p.swap)=g (e p.swap):=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hP'
  have hSlices:∀ᵐz:Y ∂volume,∀ᵐa:Ambient d ∂volume,f (e (a,z))=g (e (a,z)):=
    Measure.ae_ae_of_ae_prod hs
  have hB:∀ᵐp:Ambient d×Y ∂volume,∀ᵐa:Ambient d ∂volume,f (e (a,p.2))=g (e (a,p.2)):=
    Measure.quasiMeasurePreserving_snd.ae hSlices
  have hMap:=he.symm e
  filter_upwards [hMap.quasiMeasurePreserving.ae hB] with x hx
  have H:∀r:ℝ,planeAverage d P r f x=planeAverage d P r g x:=by
    intro r
    nth_rw 1 [←e.apply_symm_apply x]
    nth_rw 2 [←e.apply_symm_apply x]
    change planeAverage d P r f (planeSliceEquiv P hP ((e.symm x).1,(e.symm x).2))=
      planeAverage d P r g (planeSliceEquiv P hP ((e.symm x).1,(e.symm x).2))
    rw [planeSlice_ball_integral P hP,planeSlice_ball_integral P hP]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hx] with t ht
    rw [ht]
  unfold planeMaximal
  simp only [Finset.mem_singleton,iSup_iSup_eq_left]
  simp_rw [H]

theorem plane_singleton_strong_two {n d:ℕ} (hd:0<d) (P:PlaneMatrix n) (hP:IsPlaneProjection d P)
    (f:Ambient n→ℂ) (hf:AEStronglyMeasurable f volume)
    (hFin:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≠⊤) :
    AEMeasurable (planeMaximal d {P} f) volume ∧
    (∫⁻x,(planeMaximal d {P} f x)^2 ∂volume)≤(HL.unitVolume d)^2*(8*3^d)*(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume) := by
  let g:=hf.mk f
  have hg:Measurable g:=hf.stronglyMeasurable_mk.measurable
  have heq:f =ᵐ[volume] g:=hf.ae_eq_mk
  have hi:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)=∫⁻x,ENNReal.ofReal (‖g x‖^2) ∂volume:=by
    apply lintegral_congr_ae
    filter_upwards [heq] with x hx
    rw [hx]
  have H:=plane_singleton_strong_two_measurable hd P hP g hg (hi ▸ hFin)
  have hM:=plane_maximal_ae_eq P hP heq
  refine ⟨H.1.congr hM.symm,?_⟩
  have hI:(∫⁻x,(planeMaximal d {P} f x)^2 ∂volume)=∫⁻x,(planeMaximal d {P} g x)^2 ∂volume:=by
    apply lintegral_congr_ae
    filter_upwards [hM] with x hx
    rw [hx]
  rw [hI,hi]
  exact H.2

theorem plane_singleton_weak_one {n d:ℕ} (hd:0<d) (P:PlaneMatrix n) (hP:IsPlaneProjection d P)
    (f:Ambient n→ℂ) (hf:AEStronglyMeasurable f volume)
    (hFin:(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)≠⊤)
    {c:ℝ≥0∞} (hc:0<c) (hct:c≠⊤) :
    volume {x|c<planeMaximal d {P} f x} ≤HL.unitVolume d*(3:ℝ≥0∞)^d*(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)/c := by
  let g:=hf.mk f
  have hg:Measurable g:=hf.stronglyMeasurable_mk.measurable
  have heq:f =ᵐ[volume] g:=hf.ae_eq_mk
  have hi:(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)=∫⁻x,ENNReal.ofReal ‖g x‖ ∂volume:=by
    apply lintegral_congr_ae
    filter_upwards [heq] with x hx
    rw [hx]
  have hM:=plane_maximal_ae_eq P hP heq
  have hSets:{x|c<planeMaximal d {P} f x} =ᵐ[volume] {x|c<planeMaximal d {P} g x}:=by
    apply Filter.eventuallyEqSet_iff.mpr
    filter_upwards [hM] with x hx
    simp only [mem_setOf_eq,hx]
  rw [measure_congr hSets,hi]
  exact plane_singleton_weak_one_measurable hd P hP g hg (hi ▸ hFin) hc hct

end
end R604
