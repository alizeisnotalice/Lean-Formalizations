module
public import R552.ActualToothReflectionCompare
public import Mathlib.Analysis.Calculus.FDeriv.Extend
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actualToothMapExtended_boundary_complex_diff {n : ℕ} (hn : 0<n) (p : StrictExponent) {t : ℝ}
    (ht : toothGap n p t) :
    ∃ S : Set ℂ, (∀ᶠ z : ℂ in 𝓝[upperHalfPlane] (t:ℂ),z∈S) ∧
      HasFDerivWithinAt (actualToothMapExtended n p)
        ((toothBoundaryValue n p (periodicExp t))⁻¹ • (1 : ℂ→L[ℝ]ℂ)) S (t:ℂ) := by
  obtain ⟨r,hr,hnear⟩ := Metric.isOpen_iff.mp (actual_toothGap_open (n:=n) p) t ht
  let U := Metric.ball (t:ℂ) (r/2)∩upperHalfPlane
  have ho : IsOpen U := Metric.isOpen_ball.inter actual_upperHalfPlane_open
  have hv : Convex ℝ U := (convex_ball _ _).inter actual_upperHalfPlane_convex
  have hU : U⊆upperHalfPlane := inter_subset_right
  let F := actualToothMapExtended n p
  have hd : DifferentiableOn ℝ F U := by
    intro z hz
    exact (actualToothMapExtended_derivative hn p (hU hz)).complexToReal_fderiv.differentiableAt.differentiableWithinAt
  have hc : ∀ z∈closure U,ContinuousWithinAt F U z := by
    intro z hz
    have hz1 : z∈Metric.closedBall (t:ℂ) (r/2) := Metric.isClosed_closedBall.closure_subset_iff.mpr
      (inter_subset_left.trans Metric.ball_subset_closedBall) hz
    have hz2 : 0≤z.im := (isClosed_le continuous_const Complex.continuous_im).closure_subset_iff.mpr
      (fun v hv => (show 0<v.im from hU hv).le) hz
    rcases hz2.eq_or_lt with H|H
    · have he : (z.re:ℂ)=z := Complex.ext rfl (by simpa using H)
      have hgap : toothGap n p z.re := by
        apply hnear
        rw [Metric.mem_ball,Real.dist_eq]
        have hh := Metric.mem_closedBall.mp hz1
        rw [←he,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
        linarith
      have hL := (actualToothMap_boundary_limit p hgap).mono_left (nhdsWithin_mono _ hU)
      rw [he] at hL
      have hF : F z=toothBoundaryMap n p z.re := if_neg (not_lt.mpr H.ge)
      change Tendsto F (𝓝[U] z) (𝓝 (F z))
      rw [hF]
      apply hL.congr'
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (if_pos (show 0<v.im from hU hv)).symm
    · exact (actualToothMapExtended_derivative hn p H).continuousAt.continuousWithinAt
  have hH := (actual_toothBoundaryValue_limit (n:=n) p (periodicExp_real_unit t)).comp (periodicExp_tendsto_disk (t:=t))
  have hH0 : toothBoundaryValue n p (periodicExp t)≠0 := by
    intro h
    have hp := actual_toothGap_boundary_re_pos p ht
    rw [h,Complex.zero_re] at hp; linarith
  have hlim := (hH.inv₀ hH0).mono_left (nhdsWithin_mono _ hU)
  have hL := hlim.smul (tendsto_const_nhds (x:=(1 : ℂ→L[ℝ]ℂ)))
  have hL' : Tendsto (fun z => fderiv ℝ F z) (𝓝[U] (t:ℂ))
      (𝓝 ((toothBoundaryValue n p (periodicExp t))⁻¹ • (1 : ℂ→L[ℝ]ℂ))) := by
    apply hL.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (actualToothMapExtended_derivative hn p (hU hz)).complexToReal_fderiv.fderiv.symm
  refine ⟨closure U,?_,hasFDerivWithinAt_closure_of_tendsto_fderiv hd hv ho hc hL'⟩

  have hN : ∀ᶠ z : ℂ in 𝓝[upperHalfPlane] (t:ℂ),z∈Metric.ball (t:ℂ) (r/2) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [hN,self_mem_nhdsWithin] with z hz hu
  exact subset_closure ⟨hz,hu⟩

theorem actualToothMap_boundary_slope {n : ℕ} (hn : 0<n) (p : StrictExponent) {t : ℝ}
    (ht : toothGap n p t) :
    Tendsto (fun z : ℂ => (actualToothMap n p z-toothBoundaryMap n p t)/(z-(t:ℂ)))
      (𝓝[upperHalfPlane] (t:ℂ)) (𝓝 (toothBoundaryValue n p (periodicExp t))⁻¹) := by
  obtain ⟨S,hS,hD⟩ := actualToothMapExtended_boundary_complex_diff hn p ht
  let a := (toothBoundaryValue n p (periodicExp t))⁻¹
  have hDC : HasDerivWithinAt (actualToothMapExtended n p) a S (t:ℂ) := by
    rw [hasFDerivWithinAt_iff_isLittleO] at hD
    rw [hasDerivWithinAt_iff_isLittleO]
    convert hD using 1
    funext v
    simp [a,smul_eq_mul,mul_comm]
  have h := hasDerivWithinAt_iff_tendsto_slope.mp hDC
  have hfilter : 𝓝[upperHalfPlane] (t:ℂ)≤𝓝[S \ {(t:ℂ)}] (t:ℂ) := by
    rw [show 𝓝[S \ {(t:ℂ)}] (t:ℂ)=𝓝 (t:ℂ)⊓𝓟 (S \ {(t:ℂ)}) from rfl,le_inf_iff]
    refine ⟨nhdsWithin_le_nhds,le_principal_iff.mpr ?_⟩
    filter_upwards [hS,self_mem_nhdsWithin] with z hz hz'
    refine ⟨hz,?_⟩
    intro he
    have hh : 0<z.im := hz'
    rw [he,Complex.ofReal_im] at hh
    linarith
  apply (h.mono_left hfilter).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h1 : actualToothMapExtended n p z=actualToothMap n p z := if_pos (show 0<z.im from hz)
  have h0 : actualToothMapExtended n p (t:ℂ)=toothBoundaryMap n p t := by simp [actualToothMapExtended]
  rw [slope,vsub_eq_sub,h1,h0,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem actualToothInverse_boundary_slope {n : ℕ} (hn : 0<n) (p : StrictExponent) {t : ℝ}
    (ht : toothGap n p t) :
    Tendsto (fun w : ℂ => (actualToothInverse n hn p w-(t:ℂ))/(w-toothBoundaryMap n p t))
      (𝓝[actualToothDomain n p] (toothBoundaryMap n p t)) (𝓝 (toothBoundaryValue n p (periodicExp t))) := by
  have hZ := actualToothInverse_boundary_limit hn p ht
  have hZ' : Tendsto (actualToothInverse n hn p) (𝓝[actualToothDomain n p] (toothBoundaryMap n p t))
      (𝓝[upperHalfPlane] (t:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hZ,?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (actualToothInverse_right hn p hw).1
  have h := (actualToothMap_boundary_slope hn p ht).comp hZ'
  have h0 : toothBoundaryValue n p (periodicExp t)≠0 := by
    intro he
    have hh := actual_toothGap_boundary_re_pos p ht
    rw [he,Complex.zero_re] at hh; linarith
  have H := h.inv₀ (inv_ne_zero h0)
  rw [inv_inv] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  change ((actualToothMap n p (actualToothInverse n hn p w)-toothBoundaryMap n p t)/
    (actualToothInverse n hn p w-(t:ℂ)))⁻¹=_
  rw [(actualToothInverse_right hn p hw).2]
  simp [div_eq_mul_inv,mul_inv_rev,mul_comm]

end R552
