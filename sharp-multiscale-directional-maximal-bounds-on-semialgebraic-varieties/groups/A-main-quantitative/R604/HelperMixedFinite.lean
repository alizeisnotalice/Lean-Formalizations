module
public import R604.HelperMixedLineUnit
public import R604.HelperMixedPlane
@[expose] public section
namespace R604
open Set MeasureTheory Filter Metric
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2500000

theorem helper_finite_mixed_assembly {X ι:Type*}[MeasurableSpace X](μ:Measure X)(E:Finset ι)
    (F G H:ι→X→ℝ≥0∞)(h:∀i∈E,AEMeasurable (F i) μ∧(F i≤ᵐ[μ]fun x=>G i x+H i x)):
    AEMeasurable (fun x=>⨆i∈E,F i x) μ∧
    ((fun x=>⨆i∈E,F i x)≤ᵐ[μ]fun x=>(⨆i∈E,G i x)+(⨆i∈E,H i x)):=by
  refine ⟨AEMeasurable.biSup (E:Set ι) E.finite_toSet.countable (fun i hi=>(h i hi).1),?_⟩
  have hAll:∀ᵐx∂μ,∀i∈E,F i x≤G i x+H i x:=(ae_ball_iff E.finite_toSet.countable).mpr (fun i hi=>(h i hi).2)
  filter_upwards [hAll] with x hx
  exact iSup_le (fun i=>iSup_le (fun hi=>(hx i hi).trans (add_le_add (le_iSup_of_le i (le_iSup_of_le hi le_rfl)) (le_iSup_of_le i (le_iSup_of_le hi le_rfl)))))

theorem actual_line_singleton_mixed (n:ℕ)(v:Ambient (n+1))(g h:Ambient (n+1)→ℂ)
    (hg:Measurable g)(hh:Measurable h)
    (hG:(∫⁻x,ENNReal.ofReal ‖g x‖∂volume)≠⊤)(hH:(∫⁻x,ENNReal.ofReal (‖h x‖^2)∂volume)≠⊤):
    AEMeasurable (lineMaximal {v} (g+h)) volume ∧
    (lineMaximal {v} (g+h)≤ᵐ[volume]fun x=>lineMaximal {v} g x+lineMaximal {v} h x):=by
  by_cases hv:v=0
  · subst v
    have hZ:∀f:Ambient (n+1)→ℂ,lineMaximal {0} f=fun x=>ENNReal.ofReal ‖f x‖:=fun f=>funext (lineMaximal_zero_singleton f)
    simp_rw [hZ]
    refine ⟨(hg.add hh).norm.ennreal_ofReal.aemeasurable,?_⟩
    filter_upwards [] with x
    change ENNReal.ofReal ‖g x+h x‖≤ENNReal.ofReal ‖g x‖+ENNReal.ofReal ‖h x‖
    rw [←ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
  · let u:=‖v‖⁻¹ • v
    have hN:0<‖v‖:=norm_pos_iff.mpr hv
    have hu:‖u‖=1:=by dsimp [u];rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN),inv_mul_cancel₀ hN.ne']
    have hEq:∀f:Ambient (n+1)→ℂ,lineMaximal {u} f=lineMaximal {v} f:=by
      intro f;funext x;exact lineMaximal_singleton_smul v ‖v‖⁻¹ (inv_ne_zero hN.ne') f x
    simpa only [hEq] using actual_line_unit_mixed n hu g h hg hh hG hH

theorem actual_hilbert_singleton_mixed (n:ℕ)(v:Ambient (n+1))(hv:v≠0)(g h:Ambient (n+1)→ℂ)
    (hg:Measurable g)(hh:Measurable h)
    (hG:(∫⁻x,ENNReal.ofReal ‖g x‖∂volume)≠⊤)(hH:(∫⁻x,ENNReal.ofReal (‖h x‖^2)∂volume)≠⊤):
    AEMeasurable (lineHilbertMaximal {v} (g+h)) volume ∧
    (lineHilbertMaximal {v} (g+h)≤ᵐ[volume]fun x=>lineHilbertMaximal {v} g x+lineHilbertMaximal {v} h x):=by
  let u:=‖v‖⁻¹ • v
  have hN:0<‖v‖:=norm_pos_iff.mpr hv
  have hu:‖u‖=1:=by dsimp [u];rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN),inv_mul_cancel₀ hN.ne']
  have hEq:∀f:Ambient (n+1)→ℂ,lineHilbertMaximal {u} f=lineHilbertMaximal {v} f:=by
    intro f;funext x;exact lineHilbertMaximal_singleton_smul v ‖v‖⁻¹ (inv_ne_zero hN.ne') f x
  simpa only [hEq] using actual_hilbert_unit_mixed n hu g h hg hh hG hH

theorem actual_line_finite_mixed (n:ℕ)(V:Finset (Ambient (n+1)))(g h:Ambient (n+1)→ℂ)
    (hg:Measurable g)(hh:Measurable h)
    (hG:(∫⁻x,ENNReal.ofReal ‖g x‖∂volume)≠⊤)(hH:(∫⁻x,ENNReal.ofReal (‖h x‖^2)∂volume)≠⊤):
    AEMeasurable (lineMaximal V (g+h)) volume ∧
    (lineMaximal V (g+h)≤ᵐ[volume]fun x=>lineMaximal V g x+lineMaximal V h x):=by
  have H:=helper_finite_mixed_assembly volume V (fun v=>lineMaximal {v} (g+h)) (fun v=>lineMaximal {v} g) (fun v=>lineMaximal {v} h)
    (fun v _=>actual_line_singleton_mixed n v g h hg hh hG hH)
  have hEq:∀f:Ambient (n+1)→ℂ,lineMaximal V f=fun x=>⨆v∈V,lineMaximal {v} f x:=fun f=>funext (lineMaximal_eq_biSup V f)
  simpa only [hEq] using H

theorem actual_hilbert_finite_mixed (n:ℕ)(V:Finset (Ambient (n+1)))(hV:∀v∈V,v≠0)(g h:Ambient (n+1)→ℂ)
    (hg:Measurable g)(hh:Measurable h)
    (hG:(∫⁻x,ENNReal.ofReal ‖g x‖∂volume)≠⊤)(hH:(∫⁻x,ENNReal.ofReal (‖h x‖^2)∂volume)≠⊤):
    AEMeasurable (lineHilbertMaximal V (g+h)) volume ∧
    (lineHilbertMaximal V (g+h)≤ᵐ[volume]fun x=>lineHilbertMaximal V g x+lineHilbertMaximal V h x):=by
  have H:=helper_finite_mixed_assembly volume V (fun v=>lineHilbertMaximal {v} (g+h)) (fun v=>lineHilbertMaximal {v} g) (fun v=>lineHilbertMaximal {v} h)
    (fun v hv=>actual_hilbert_singleton_mixed n v (hV v hv) g h hg hh hG hH)
  have hEq:∀f:Ambient (n+1)→ℂ,lineHilbertMaximal V f=fun x=>⨆v∈V,lineHilbertMaximal {v} f x:=fun f=>funext (lineHilbertMaximal_eq_biSup V f)
  simpa only [hEq] using H

theorem actual_plane_finite_mixed {n d:ℕ}(hd:0<d)(V:Finset (PlaneMatrix n))(hV:∀P∈V,IsPlaneProjection d P)
    (g h:Ambient n→ℂ)(hg:Measurable g)(hh:Measurable h)
    (hG:(∫⁻x,ENNReal.ofReal ‖g x‖∂volume)≠⊤)(hH:(∫⁻x,ENNReal.ofReal (‖h x‖^2)∂volume)≠⊤):
    AEMeasurable (planeMaximal d V (g+h)) volume ∧
    (planeMaximal d V (g+h)≤ᵐ[volume]fun x=>planeMaximal d V g x+planeMaximal d V h x):=by
  have H:=helper_finite_mixed_assembly volume V (fun P=>planeMaximal d {P} (g+h)) (fun P=>planeMaximal d {P} g) (fun P=>planeMaximal d {P} h)
    (fun P hP=>actual_plane_singleton_mixed hd P (hV P hP) g h hg hh hG hH)
  have hEq:∀f:Ambient n→ℂ,planeMaximal d V f=fun x=>⨆P∈V,planeMaximal d {P} f x:=fun f=>funext (planeMaximal_eq_biSup V f)
  simpa only [hEq] using H

end
end R604
