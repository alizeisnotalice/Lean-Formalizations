module
public import R604.HelperMixedPositiveAverage
public import R604.HelperMixedHilbertReal
@[expose] public section
namespace R604
open Set MeasureTheory Filter Metric
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2500000

theorem helper_line_unit_mixed_costs (n:ℕ){u:Ambient (n+1)}(g h:Ambient (n+1)→ℂ)
    (hg:Measurable g)(hh:Measurable h)
    (hG:(∫⁻x,ENNReal.ofReal ‖g x‖∂volume)≠⊤)(hH:(∫⁻x,ENNReal.ofReal (‖h x‖^2)∂volume)≠⊤):
    ∀ᵐp:ℝ×(Fin n→ℝ)∂volume,
      (∫⁻a:ℝ,ENNReal.ofReal ‖g (directionSliceEquiv n u (a,p.2))‖)≠⊤∧
      (∫⁻a:ℝ,ENNReal.ofReal (‖h (directionSliceEquiv n u (a,p.2))‖^2))≠⊤:=by
  let e:=directionSliceEquiv n u
  have he:=directionSliceEquiv_measurePreserving n u
  let G:=fun p:ℝ×(Fin n→ℝ)=>g (e p)
  let H:=fun p:ℝ×(Fin n→ℝ)=>h (e p)
  have hGM:Measurable G:=hg.comp e.measurable
  have hHM:Measurable H:=hh.comp e.measurable
  have hI1:(∫⁻p,ENNReal.ofReal ‖G p‖∂(volume.prod volume))≠⊤:=by
    rw [show (∫⁻p,ENNReal.ofReal ‖G p‖∂(volume.prod volume))=(∫⁻x,ENNReal.ofReal ‖g x‖) from he.lintegral_comp hg.norm.ennreal_ofReal]
    exact hG
  have hI2:(∫⁻p,ENNReal.ofReal (‖H p‖^2)∂(volume.prod volume))≠⊤:=by
    rw [show (∫⁻p,ENNReal.ofReal (‖H p‖^2)∂(volume.prod volume))=(∫⁻x,ENNReal.ofReal (‖h x‖^2)) from he.lintegral_comp (hh.norm.pow_const 2).ennreal_ofReal]
    exact hH
  exact Measure.quasiMeasurePreserving_snd.ae (actual_mixed_slice_budget volume volume G H hGM hHM hI1 hI2)

theorem actual_line_unit_mixed (n:ℕ){u:Ambient (n+1)}(hu:‖u‖=1)(g h:Ambient (n+1)→ℂ)
    (hg:Measurable g)(hh:Measurable h)
    (hG:(∫⁻x,ENNReal.ofReal ‖g x‖∂volume)≠⊤)(hH:(∫⁻x,ENNReal.ofReal (‖h x‖^2)∂volume)≠⊤):
    AEMeasurable (lineMaximal {u} (g+h)) volume ∧
    (lineMaximal {u} (g+h)≤ᵐ[volume]fun x=>lineMaximal {u} g x+lineMaximal {u} h x):=by
  let e:=directionSliceEquiv n u
  have he:=directionSliceEquiv_measurePreserving n u
  have hMap:=he.symm e
  let S:=fun p:ℝ×(Fin n→ℝ)=>slicedHL (fun q=>ENNReal.ofReal ‖(g+h) (e q)‖) p
  have hS:Measurable S:=slicedHL_measurable ((hg.add hh).comp e.measurable).norm.ennreal_ofReal
  have hLocal:∀ᵐp:ℝ×(Fin n→ℝ)∂volume,
      lineMaximal {u} (g+h) (e p)=S p∧lineMaximal {u} (g+h) (e p)≤lineMaximal {u} g (e p)+lineMaximal {u} h (e p):=by
    filter_upwards [helper_line_unit_mixed_costs n (u:=u) g h hg hh hG hH] with p hp
    let G:=fun t:ℝ=>g (e (t,p.2))
    let H:=fun t:ℝ=>h (e (t,p.2))
    have hGM:Measurable G:=hg.comp (e.measurable.comp (measurable_id.prodMk measurable_const))
    have hHM:Measurable H:=hh.comp (e.measurable.comp (measurable_id.prodMk measurable_const))
    have hI:∀a r:ℝ,Integrable G (volume.restrict (ball a r))∧Integrable H (volume.restrict (ball a r))∧Integrable (G+H) (volume.restrict (ball a r)):=by
      intro a r
      exact mixed_integrable_restrict_of_cost volume G H hGM hHM hp.1 hp.2 _ (by finiteness)
    exact ⟨helper_lineSlice_maximal_eq_local n hu (g+h) (hg.add hh) p (fun a r=>(hI a r).2.2.norm),
      helper_lineSlice_maximal_subadd_local n hu g h hg hh p (fun a r=>(hI a r).1.norm) (fun a r=>(hI a r).2.1.norm) (fun a r=>(hI a r).2.2.norm)⟩
  have hAE:∀ᵐx∂volume,lineMaximal {u} (g+h) x=S (e.symm x)∧lineMaximal {u} (g+h) x≤lineMaximal {u} g x+lineMaximal {u} h x:=by
    filter_upwards [hMap.quasiMeasurePreserving.ae hLocal] with x hx
    simpa only [MeasurableEquiv.apply_symm_apply] using hx
  exact ⟨(hS.comp e.symm.measurable).aemeasurable.congr (hAE.mono (fun _ hx=>hx.1.symm)),hAE.mono (fun _ hx=>hx.2)⟩

theorem actual_hilbert_unit_mixed (n:ℕ){u:Ambient (n+1)}(hu:‖u‖=1)(g h:Ambient (n+1)→ℂ)
    (hg:Measurable g)(hh:Measurable h)
    (hG:(∫⁻x,ENNReal.ofReal ‖g x‖∂volume)≠⊤)(hH:(∫⁻x,ENNReal.ofReal (‖h x‖^2)∂volume)≠⊤):
    AEMeasurable (lineHilbertMaximal {u} (g+h)) volume ∧
    (lineHilbertMaximal {u} (g+h)≤ᵐ[volume]fun x=>lineHilbertMaximal {u} g x+lineHilbertMaximal {u} h x):=by
  let e:=directionSliceEquiv n u
  have he:=directionSliceEquiv_measurePreserving n u
  have hMap:=he.symm e
  let S:=fun p:ℝ×(Fin n→ℝ)=>slicedHilbert (fun q=>(g+h) (e q)) p
  have hS:Measurable S:=slicedHilbert_measurable _ ((hg.add hh).comp e.measurable)
  have hLocal:∀ᵐp:ℝ×(Fin n→ℝ)∂volume,
      lineHilbertMaximal {u} (g+h) (e p)=S p∧lineHilbertMaximal {u} (g+h) (e p)≤lineHilbertMaximal {u} g (e p)+lineHilbertMaximal {u} h (e p):=by
    filter_upwards [helper_line_unit_mixed_costs n (u:=u) g h hg hh hG hH] with p hp
    let G:=fun t:ℝ=>g (e (t,p.2))
    let H:=fun t:ℝ=>h (e (t,p.2))
    have hGM:Measurable G:=hg.comp (e.measurable.comp (measurable_id.prodMk measurable_const))
    have hHM:Measurable H:=hh.comp (e.measurable.comp (measurable_id.prodMk measurable_const))
    have hGI:Integrable G:=integrable_of_lintegral_norm hGM hp.1
    have hHL:MemLp H 2:=memLp_two_of_lintegral_sq hHM hp.2
    constructor
    · rw [lineHilbertMax_slice_eq n hu]
      exact helper_realHilbertMax_mixed_rat hGI hHL p.1
    · rw [lineHilbertMax_slice_eq n hu,lineHilbertMax_slice_eq n hu,lineHilbertMax_slice_eq n hu]
      exact helper_realHilbertMax_add_mixed hGI hHL p.1
  have hAE:∀ᵐx∂volume,lineHilbertMaximal {u} (g+h) x=S (e.symm x)∧lineHilbertMaximal {u} (g+h) x≤lineHilbertMaximal {u} g x+lineHilbertMaximal {u} h x:=by
    filter_upwards [hMap.quasiMeasurePreserving.ae hLocal] with x hx
    simpa only [MeasurableEquiv.apply_symm_apply] using hx
  exact ⟨(hS.comp e.symm.measurable).aemeasurable.congr (hAE.mono (fun _ hx=>hx.1.symm)),hAE.mono (fun _ hx=>hx.2)⟩

end
end R604
