module
public import R552.ActualComparisonMaps
public import R552.ActualToothBoundaryDerivative
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def uniformToothMapExtended (p : ℝ) (z : ℂ) : ℂ :=
  if 0<z.im then uniformToothMap p z else uniformBoundaryMap p z.re

theorem uniformToothMapExtended_derivative {p : ℝ} (hp : 1<p) {z : ℂ}
    (hz : z∈upperHalfPlane) :
    HasDerivAt (uniformToothMapExtended p) (uniformForcing p/uniformHerglotz p (periodicExp z)) z := by
  apply (uniformToothMap_derivative hp hz).congr_of_eventuallyEq
  exact Filter.Eventually.mono (show ∀ᶠ v in 𝓝 z,v∈upperHalfPlane from actual_upperHalfPlane_open.mem_nhds hz) (fun v hv =>
    (if_pos (show 0<v.im from hv) : uniformToothMapExtended p v=uniformToothMap p v))

theorem uniformToothMapExtended_boundary_diff {p : ℝ} (hp : 1<p) {t : ℝ}
    (ht : t∈Ioo (0:ℝ) (2*Real.pi)) :
    ∃ S : Set ℂ, (∀ᶠ u : ℝ in 𝓝 t,(u:ℂ)∈S) ∧
      HasFDerivWithinAt (uniformToothMapExtended p)
        ((uniformForcing p/uniformBoundaryValue p (periodicExp t)) • (1 : ℂ→L[ℝ]ℂ)) S (t:ℂ) := by
  obtain ⟨r,hr,hnear⟩ := Metric.isOpen_iff.mp (isOpen_Ioo : IsOpen (Ioo (0:ℝ) (2*Real.pi))) t ht
  let U := Metric.ball (t:ℂ) (r/2)∩upperHalfPlane
  have ho : IsOpen U := Metric.isOpen_ball.inter actual_upperHalfPlane_open
  have hv : Convex ℝ U := (convex_ball _ _).inter actual_upperHalfPlane_convex
  have hU : U⊆upperHalfPlane := inter_subset_right
  let F := uniformToothMapExtended p
  have hd : DifferentiableOn ℝ F U := by
    intro z hz
    exact (uniformToothMapExtended_derivative hp (hU hz)).complexToReal_fderiv.differentiableAt.differentiableWithinAt
  have hc : ∀ z∈closure U,ContinuousWithinAt F U z := by
    intro z hz
    have hz1 : z∈Metric.closedBall (t:ℂ) (r/2) := Metric.isClosed_closedBall.closure_subset_iff.mpr
      (inter_subset_left.trans Metric.ball_subset_closedBall) hz
    have hz2 : 0≤z.im := (isClosed_le continuous_const Complex.continuous_im).closure_subset_iff.mpr
      (fun v hv => (show 0<v.im from hU hv).le) hz
    rcases hz2.eq_or_lt with H|H
    · have he : (z.re:ℂ)=z := Complex.ext rfl (by simpa using H)
      have hgap : z.re∈Ioo (0:ℝ) (2*Real.pi) := by
        apply hnear
        rw [Metric.mem_ball,Real.dist_eq]
        have hh := Metric.mem_closedBall.mp hz1
        rw [←he,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
        linarith
      have hL := (actual_uniformMap_boundary_limit hp hgap).mono_left (nhdsWithin_mono _ hU)
      rw [he] at hL
      have hF : F z=uniformBoundaryMap p z.re := if_neg (not_lt.mpr H.ge)
      change Tendsto F (𝓝[U] z) (𝓝 (F z))
      rw [hF]
      apply hL.congr'
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (if_pos (show 0<v.im from hU hv)).symm
    · exact (uniformToothMapExtended_derivative hp H).continuousAt.continuousWithinAt
  have hH := (actual_uniformBoundaryValue_limit hp (periodicExp_real_unit t)).comp (periodicExp_tendsto_disk (t:=t))
  have hH0 : uniformBoundaryValue p (periodicExp t)≠0 := by
    intro h
    have hp := actual_uniformGap_boundary_re_pos hp ht
    rw [h,Complex.zero_re] at hp; linarith
  have hlim := ((tendsto_const_nhds (x:=uniformForcing p)).div hH hH0).mono_left (nhdsWithin_mono _ hU)
  have hL := hlim.smul (tendsto_const_nhds (x:=(1 : ℂ→L[ℝ]ℂ)))
  have hL' : Tendsto (fun z => fderiv ℝ F z) (𝓝[U] (t:ℂ))
      (𝓝 ((uniformForcing p/uniformBoundaryValue p (periodicExp t)) • (1 : ℂ→L[ℝ]ℂ))) := by
    apply hL.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (uniformToothMapExtended_derivative hp (hU hz)).complexToReal_fderiv.fderiv.symm
  refine ⟨closure U,?_,hasFDerivWithinAt_closure_of_tendsto_fderiv hd hv ho hc hL'⟩
  have hN : ∀ᶠ u : ℝ in 𝓝 t, (u:ℂ)∈Metric.ball (t:ℂ) (r/2) :=
    (Complex.continuous_ofReal.tendsto t).eventually_mem (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [hN] with u hu
  exact Metric.isOpen_ball.inter_closure ⟨hu,actual_real_mem_closure_upper u⟩

theorem uniformBoundaryMap_derivative {p : ℝ} (hp : 1<p) {t : ℝ}
    (ht : t∈Ioo (0:ℝ) (2*Real.pi)) : HasDerivAt (uniformBoundaryMap p)
      (uniformForcing p/uniformBoundaryValue p (periodicExp t)) t := by
  obtain ⟨S,hS,hD⟩ := uniformToothMapExtended_boundary_diff hp ht
  let T := {u : ℝ | (u:ℂ)∈S}
  have hT : T∈𝓝 t := hS
  have h := hD.comp_hasDerivWithinAt t Complex.ofRealCLM.hasFDerivAt.hasDerivAt.hasDerivWithinAt
    (show MapsTo (fun u : ℝ => (u:ℂ)) T S from fun u hu => hu)
  have H := h.hasDerivAt hT
  simpa [uniformToothMapExtended,Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_im] using H


theorem actual_uniformBoundaryAngle_derivative {p : ℝ} (hp : 1<p) {t : ℝ}
    (ht : t∈Ioo (0:ℝ) (2*Real.pi)) :
    HasDerivAt (uniformBoundaryAngle p) (uniformForcing p/uniformBoundaryValue p (periodicExp t)).re t := by
  have H := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (uniformBoundaryMap_derivative hp ht)
  have h := H.sub_const Real.pi
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  change uniformBoundaryAngle p u=(uniformBoundaryMap p u).re-Real.pi
  rw [actual_uniformBoundaryMap_re hu,add_sub_cancel_left]

theorem actual_uniformBoundaryAngle_derivative_pos {p : ℝ} (hp : 1<p) {t : ℝ}
    (ht : t∈Ioo (0:ℝ) (2*Real.pi)) :
    0<deriv (uniformBoundaryAngle p) t := by
  rw [(actual_uniformBoundaryAngle_derivative hp ht).deriv,Complex.div_re]
  have hB := actual_uniformGap_boundary_re_pos hp ht
  have hi : (uniformForcing p).im=0 := by unfold uniformForcing; simp [Complex.mul_im]
  rw [hi,zero_mul,zero_div,add_zero]
  exact div_pos (mul_pos (uniformForcing_re_pos (by linarith)) hB)
    (Complex.normSq_pos.mpr (by intro h; rw [h,Complex.zero_re] at hB; linarith))

theorem actual_uniformBoundaryAngle_strictMono {p : ℝ} (hp : 1<p) :
    StrictMonoOn (uniformBoundaryAngle p) (Ioo (0:ℝ) (2*Real.pi)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact actual_uniformBoundaryAngle_continuousOn hp
  · intro t ht
    exact actual_uniformBoundaryAngle_derivative_pos hp (interior_subset ht)


end R552
