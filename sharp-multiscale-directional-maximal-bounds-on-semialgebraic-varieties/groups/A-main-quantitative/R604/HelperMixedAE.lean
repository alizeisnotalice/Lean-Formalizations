module
public import R604.HelperMixedFinite
@[expose] public section
namespace R604
open Set MeasureTheory Filter Metric
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

theorem actual_line_singleton_ae_congr (n:ℕ)(v:Ambient (n+1)){g h:Ambient (n+1)→ℂ}(hEq:g=ᵐ[volume]h):
    lineMaximal {v} g=ᵐ[volume]lineMaximal {v} h:=by
  by_cases hv:v=0
  · subst v
    filter_upwards [hEq] with x hx
    rw [lineMaximal_zero_singleton,lineMaximal_zero_singleton,hx]
  · let u:=‖v‖⁻¹ • v
    have hN:0<‖v‖:=norm_pos_iff.mpr hv
    have hu:‖u‖=1:=by dsimp [u];rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN),inv_mul_cancel₀ hN.ne']
    have hEq':∀f:Ambient (n+1)→ℂ,lineMaximal {u} f=lineMaximal {v} f:=by
      intro f;funext x;exact lineMaximal_singleton_smul v ‖v‖⁻¹ (inv_ne_zero hN.ne') f x
    simpa only [hEq'] using line_unit_maximal_ae_eq n hu hEq

theorem actual_hilbert_singleton_ae_congr (n:ℕ)(v:Ambient (n+1))(hv:v≠0){g h:Ambient (n+1)→ℂ}(hEq:g=ᵐ[volume]h):
    lineHilbertMaximal {v} g=ᵐ[volume]lineHilbertMaximal {v} h:=by
  let u:=‖v‖⁻¹ • v
  have hN:0<‖v‖:=norm_pos_iff.mpr hv
  have hu:‖u‖=1:=by dsimp [u];rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN),inv_mul_cancel₀ hN.ne']
  have hEq':∀f:Ambient (n+1)→ℂ,lineHilbertMaximal {u} f=lineHilbertMaximal {v} f:=by
    intro f;funext x;exact lineHilbertMaximal_singleton_smul v ‖v‖⁻¹ (inv_ne_zero hN.ne') f x
  simpa only [hEq'] using line_unit_hilbert_ae_eq n hu hEq

theorem helper_finite_ae_congr {X ι:Type*}[MeasurableSpace X](μ:Measure X)(E:Finset ι)
    (F G:ι→X→ℝ≥0∞)(h:∀i∈E,F i=ᵐ[μ]G i):
    (fun x=>⨆i∈E,F i x)=ᵐ[μ](fun x=>⨆i∈E,G i x):=by
  have hAll:∀ᵐx∂μ,∀i∈E,F i x=G i x:=(ae_ball_iff E.finite_toSet.countable).mpr (fun i hi=>h i hi)
  filter_upwards [hAll] with x hx
  congr 1;funext i;congr 1;funext hi;exact hx i hi

theorem actual_line_finite_ae_congr (n:ℕ)(V:Finset (Ambient (n+1))){g h:Ambient (n+1)→ℂ}(hEq:g=ᵐ[volume]h):
    lineMaximal V g=ᵐ[volume]lineMaximal V h:=by
  have H:=helper_finite_ae_congr volume V (fun v=>lineMaximal {v} g) (fun v=>lineMaximal {v} h)
    (fun v _=>actual_line_singleton_ae_congr n v hEq)
  have hE:∀f:Ambient (n+1)→ℂ,lineMaximal V f=fun x=>⨆v∈V,lineMaximal {v} f x:=fun f=>funext (lineMaximal_eq_biSup V f)
  simpa only [hE] using H

theorem actual_hilbert_finite_ae_congr (n:ℕ)(V:Finset (Ambient (n+1)))(hV:∀v∈V,v≠0)
    {g h:Ambient (n+1)→ℂ}(hEq:g=ᵐ[volume]h):
    lineHilbertMaximal V g=ᵐ[volume]lineHilbertMaximal V h:=by
  have H:=helper_finite_ae_congr volume V (fun v=>lineHilbertMaximal {v} g) (fun v=>lineHilbertMaximal {v} h)
    (fun v hv=>actual_hilbert_singleton_ae_congr n v (hV v hv) hEq)
  have hE:∀f:Ambient (n+1)→ℂ,lineHilbertMaximal V f=fun x=>⨆v∈V,lineHilbertMaximal {v} f x:=fun f=>funext (lineHilbertMaximal_eq_biSup V f)
  simpa only [hE] using H

theorem actual_plane_finite_ae_congr {n d:ℕ}(V:Finset (PlaneMatrix n))(hV:∀P∈V,IsPlaneProjection d P)
    {g h:Ambient n→ℂ}(hEq:g=ᵐ[volume]h):
    planeMaximal d V g=ᵐ[volume]planeMaximal d V h:=by
  have H:=helper_finite_ae_congr volume V (fun P=>planeMaximal d {P} g) (fun P=>planeMaximal d {P} h)
    (fun P hP=>plane_maximal_ae_eq P (hV P hP) hEq)
  have hE:∀f:Ambient n→ℂ,planeMaximal d V f=fun x=>⨆P∈V,planeMaximal d {P} f x:=fun f=>funext (planeMaximal_eq_biSup V f)
  simpa only [hE] using H

end
end R604
