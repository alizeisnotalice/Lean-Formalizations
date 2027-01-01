module
public import R604.HelperMixedPositiveAverage
@[expose] public section
namespace R604
open Set MeasureTheory Filter Metric
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2500000

theorem helper_planeSlice_maximal_subadd_local {n d:ℕ}(hd:0<d)(P:PlaneMatrix n)(hP:IsPlaneProjection d P)
    (g h:Ambient n→ℂ) (hg:Measurable g) (hh:Measurable h) (p:Ambient d×(planeSubspace P)ᗮ)
    (hG:∀a r,Integrable (fun t:Ambient d=>‖g (planeSliceEquiv P hP (t,p.2))‖) (volume.restrict (ball a r)))
    (hH:∀a r,Integrable (fun t:Ambient d=>‖h (planeSliceEquiv P hP (t,p.2))‖) (volume.restrict (ball a r)))
    (hSum:∀a r,Integrable (fun t:Ambient d=>‖(g+h) (planeSliceEquiv P hP (t,p.2))‖) (volume.restrict (ball a r))):
    planeMaximal d {P} (g+h) (planeSliceEquiv P hP p) ≤
      planeMaximal d {P} g (planeSliceEquiv P hP p)+planeMaximal d {P} h (planeSliceEquiv P hP p):=by
  let G:=fun t:Ambient d=>g (planeSliceEquiv P hP (t,p.2))
  let H:=fun t:Ambient d=>h (planeSliceEquiv P hP (t,p.2))
  have hGM:Measurable G:=hg.comp ((planeSliceEquiv P hP).measurable.comp (measurable_id.prodMk measurable_const))
  have hHM:Measurable H:=hh.comp ((planeSliceEquiv P hP).measurable.comp (measurable_id.prodMk measurable_const))
  unfold planeMaximal
  simp only [Finset.mem_singleton,iSup_iSup_eq_left]
  refine iSup_le fun r=>iSup_le fun hr=>?_
  have hE:∀f:Ambient n→ℂ,(∀a r,Integrable (fun t:Ambient d=>‖f (planeSliceEquiv P hP (t,p.2))‖) (volume.restrict (ball a r)))→
      ENNReal.ofReal (planeAverage d P r f (planeSliceEquiv P hP p))=
        HL.unitVolume d*HL.posBallAvg (fun t=>ENNReal.ofReal ‖f (planeSliceEquiv P hP (t,p.2))‖) p.1 r:=by
    intro f hf
    rw [planeSlice_ball_integral P hP]
    exact dimHardAverage_eq hd _ (fun _=>norm_nonneg _) p.1 hr (hf p.1 r)
  rw [hE (g+h) hSum]
  have hA:HL.posBallAvg (fun t=>ENNReal.ofReal ‖(g+h) (planeSliceEquiv P hP (t,p.2))‖) p.1 r≤
    HL.posBallAvg (fun t=>ENNReal.ofReal ‖g (planeSliceEquiv P hP (t,p.2))‖) p.1 r+
    HL.posBallAvg (fun t=>ENNReal.ofReal ‖h (planeSliceEquiv P hP (t,p.2))‖) p.1 r:=by
    unfold HL.posBallAvg
    rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,←add_mul]
    exact mul_le_mul' (mixed_norm_lintegral_subadd volume G H hGM hHM (ball p.1 r)) le_rfl
  apply (mul_le_mul' le_rfl hA).trans
  rw [mul_add]
  exact add_le_add (le_iSup_of_le r (le_iSup_of_le hr ((hE g hG).symm.le)))
    (le_iSup_of_le r (le_iSup_of_le hr ((hE h hH).symm.le)))

theorem actual_plane_singleton_mixed {n d:ℕ}(hd:0<d)(P:PlaneMatrix n)(hP:IsPlaneProjection d P)
    (g h:Ambient n→ℂ)(hg:Measurable g)(hh:Measurable h)
    (hG:(∫⁻x,ENNReal.ofReal ‖g x‖∂volume)≠⊤)(hH:(∫⁻x,ENNReal.ofReal (‖h x‖^2)∂volume)≠⊤):
    AEMeasurable (planeMaximal d {P} (g+h)) volume ∧
    (planeMaximal d {P} (g+h)≤ᵐ[volume]fun x=>planeMaximal d {P} g x+planeMaximal d {P} h x):=by
  let e:=planeSliceEquiv P hP
  let Y:=(planeSubspace P)ᗮ
  have he:=planeSliceEquiv_measurePreserving P hP
  have hMap:=he.symm e
  let G:=fun p:Ambient d×Y=>g (e p)
  let H:=fun p:Ambient d×Y=>h (e p)
  have hGM:Measurable G:=hg.comp e.measurable
  have hHM:Measurable H:=hh.comp e.measurable
  have hI1:(∫⁻p,ENNReal.ofReal ‖G p‖∂(volume.prod volume))≠⊤:=by
    rw [show (∫⁻p,ENNReal.ofReal ‖G p‖∂(volume.prod volume))=(∫⁻x,ENNReal.ofReal ‖g x‖) from he.lintegral_comp hg.norm.ennreal_ofReal]
    exact hG
  have hI2:(∫⁻p,ENNReal.ofReal (‖H p‖^2)∂(volume.prod volume))≠⊤:=by
    rw [show (∫⁻p,ENNReal.ofReal (‖H p‖^2)∂(volume.prod volume))=(∫⁻x,ENNReal.ofReal (‖h x‖^2)) from he.lintegral_comp (hh.norm.pow_const 2).ennreal_ofReal]
    exact hH
  have hCost:∀ᵐp:Ambient d×Y∂volume,
      (∫⁻a:Ambient d,ENNReal.ofReal ‖G (a,p.2)‖)≠⊤∧
      (∫⁻a:Ambient d,ENNReal.ofReal (‖H (a,p.2)‖^2))≠⊤:=
    Measure.quasiMeasurePreserving_snd.ae (actual_mixed_slice_budget volume volume G H hGM hHM hI1 hI2)
  let S:=fun p:Ambient d×Y=>HL.unitVolume d*slicedDimHL (fun q=>ENNReal.ofReal ‖(g+h) (e q)‖) p
  have hS:Measurable S:=measurable_const.mul (slicedDimHL_measurable hd _ ((hg.add hh).comp e.measurable).norm.ennreal_ofReal)
  have hLocal:∀ᵐp:Ambient d×Y∂volume,
      planeMaximal d {P} (g+h) (e p)=S p∧planeMaximal d {P} (g+h) (e p)≤planeMaximal d {P} g (e p)+planeMaximal d {P} h (e p):=by
    filter_upwards [hCost] with p hp
    let G₀:=fun t:Ambient d=>G (t,p.2)
    let H₀:=fun t:Ambient d=>H (t,p.2)
    have hGM₀:Measurable G₀:=hGM.comp (measurable_id.prodMk measurable_const)
    have hHM₀:Measurable H₀:=hHM.comp (measurable_id.prodMk measurable_const)
    have hI:∀a r,Integrable G₀ (volume.restrict (ball a r))∧Integrable H₀ (volume.restrict (ball a r))∧Integrable (G₀+H₀) (volume.restrict (ball a r)):=by
      intro a r
      exact mixed_integrable_restrict_of_cost volume G₀ H₀ hGM₀ hHM₀ hp.1 hp.2 _ (by finiteness)
    exact ⟨helper_planeSlice_maximal_eq_local hd P hP (g+h) (hg.add hh) p (fun a r=>(hI a r).2.2.norm),
      helper_planeSlice_maximal_subadd_local hd P hP g h hg hh p (fun a r=>(hI a r).1.norm) (fun a r=>(hI a r).2.1.norm) (fun a r=>(hI a r).2.2.norm)⟩
  have hAE:∀ᵐx∂volume,planeMaximal d {P} (g+h) x=S (e.symm x)∧planeMaximal d {P} (g+h) x≤planeMaximal d {P} g x+planeMaximal d {P} h x:=by
    filter_upwards [hMap.quasiMeasurePreserving.ae hLocal] with x hx
    simpa only [MeasurableEquiv.apply_symm_apply] using hx
  exact ⟨(hS.comp e.symm.measurable).aemeasurable.congr (hAE.mono (fun _ hx=>hx.1.symm)),hAE.mono (fun _ hx=>hx.2)⟩

end
end R604
