module
public import R552.ActualLogPotentialTrace
public import Mathlib.Analysis.Calculus.FDeriv.Extend
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actualAngularLogPotential_boundary_diff {n : ℕ} (p : StrictExponent) {t : ℝ}
    (ht : 0<t) (hT : t<2*Real.pi) :
    ∃ S : Set ℂ, (∀ᶠ u : ℝ in 𝓝 t,(u:ℂ)∈S) ∧
      HasFDerivWithinAt (actualAngularLogPotential n p)
        ((Complex.I*toothBoundaryValue n p (periodicExp t)/((4*Real.sin (t/2)^2:ℝ):ℂ)) • (1 : ℂ→L[ℝ]ℂ)) S (t:ℂ) := by
  obtain ⟨r,hr,hnear⟩ := Metric.isOpen_iff.mp isOpen_Ioo t (show t∈Ioo 0 (2*Real.pi) from ⟨ht,hT⟩)
  let U := Metric.ball (t:ℂ) (r/2)∩upperHalfPlane
  have ho : IsOpen U := Metric.isOpen_ball.inter actual_upperHalfPlane_open
  have hv : Convex ℝ U := (convex_ball _ _).inter actual_upperHalfPlane_convex
  have hU : U⊆upperHalfPlane := inter_subset_right
  let F := actualAngularLogPotential n p
  have hd : DifferentiableOn ℝ F U := by
    intro z hz
    exact (actualAngularLogPotential_derivative p (hU hz)).complexToReal_fderiv.differentiableAt.differentiableWithinAt
  have hc : ∀ z∈closure U,ContinuousWithinAt F U z := by
    intro z hz
    have hz1 : z∈Metric.closedBall (t:ℂ) (r/2) := Metric.isClosed_closedBall.closure_subset_iff.mpr
      (inter_subset_left.trans Metric.ball_subset_closedBall) hz
    have hz2 : 0≤z.im := (isClosed_le continuous_const Complex.continuous_im).closure_subset_iff.mpr
      (fun v hv => (show 0<v.im from hU hv).le) hz
    rcases hz2.eq_or_lt with H|H
    · have he : (z.re:ℂ)=z := Complex.ext rfl (by simpa using H)
      have hgap : z.re∈Ioo 0 (2*Real.pi) := by
        apply hnear
        rw [Metric.mem_ball,Real.dist_eq]
        have hh := Metric.mem_closedBall.mp hz1
        rw [←he,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
        linarith
      have hL := (actualAngularLogPotential_boundary_limit (n:=n) p hgap.1 hgap.2).mono_left (nhdsWithin_mono _ hU)
      rwa [he] at hL
    · exact (actualAngularLogPotential_derivative p H).continuousAt.continuousWithinAt
  have hlim := (actualAngularLogPotential_boundary_deriv_limit (n:=n) p ht hT).mono_left (nhdsWithin_mono _ hU)
  have hL := hlim.smul (tendsto_const_nhds (x:=(1 : ℂ→L[ℝ]ℂ)))
  have hL' : Tendsto (fun z => fderiv ℝ F z) (𝓝[U] (t:ℂ))
      (𝓝 ((Complex.I*toothBoundaryValue n p (periodicExp t)/((4*Real.sin (t/2)^2:ℝ):ℂ)) • (1 : ℂ→L[ℝ]ℂ))) := by
    apply hL.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have H := actualAngularLogPotential_derivative (n:=n) p (hU hz)
    rw [H.deriv]
    exact H.complexToReal_fderiv.fderiv.symm
  refine ⟨closure U,?_,hasFDerivWithinAt_closure_of_tendsto_fderiv hd hv ho hc hL'⟩
  have hN : ∀ᶠ u : ℝ in 𝓝 t, (u:ℂ)∈Metric.ball (t:ℂ) (r/2) :=
    (Complex.continuous_ofReal.tendsto t).eventually_mem (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [hN] with u hu
  exact Metric.isOpen_ball.inter_closure ⟨hu,actual_real_mem_closure_upper u⟩


theorem actualBoundaryPotential_derivative {n : ℕ} (p : StrictExponent) {t : ℝ} (ht : 0<t) (hT : t<2*Real.pi) :
    HasDerivAt (actualBoundaryPotential n p)
      (-(toothBoundaryValue n p (periodicExp t)).im/(4*Real.sin (t/2)^2)) t := by
  obtain ⟨S,hS,hD⟩ := actualAngularLogPotential_boundary_diff (n:=n) p ht hT
  let T := {u : ℝ | (u:ℂ)∈S}
  have hT' : T∈𝓝 t := hS
  have h := hD.comp_hasDerivWithinAt t Complex.ofRealCLM.hasFDerivAt.hasDerivAt.hasDerivWithinAt
    (show MapsTo (fun u : ℝ => (u:ℂ)) T S from fun u hu => hu)
  have H := h.hasDerivAt hT'
  have H' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t H
  change HasDerivAt (actualBoundaryPotential n p) ((Complex.I*toothBoundaryValue n p (periodicExp t)/((4*Real.sin (t/2)^2:ℝ):ℂ))*(1:ℂ)).re t at H'
  rw [mul_one] at H'
  have he : (Complex.I*toothBoundaryValue n p (periodicExp t)/((4*Real.sin (t/2)^2:ℝ):ℂ)).re=
      -(toothBoundaryValue n p (periodicExp t)).im/(4*Real.sin (t/2)^2) := by
    rw [Complex.div_ofReal_re,Complex.mul_re]
    simp
  rw [he] at H'
  exact H'

end R552
