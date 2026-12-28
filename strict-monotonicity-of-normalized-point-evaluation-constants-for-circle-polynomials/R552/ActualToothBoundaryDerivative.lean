module
public import R552.ActualToothStrip
public import Mathlib.Analysis.Calculus.FDeriv.Extend
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_toothGap_open {n : ℕ} (p : StrictExponent) : IsOpen {t : ℝ | toothGap n p t} := by
  have hE : Continuous (fun t : ℝ => (extremalPolynomial n p).eval (periodicExp t)) :=
    (extremalPolynomial n p).continuous.comp (continuous_iff_continuousAt.mpr (fun t => (angularExp_hasDerivAt t).continuousAt))
  exact (isOpen_lt continuous_const continuous_id).inter
    ((isOpen_lt continuous_id continuous_const).inter (isOpen_ne_fun hE continuous_const))

theorem actual_real_mem_closure_upper (x : ℝ) : (x:ℂ)∈closure upperHalfPlane := by
  apply Metric.mem_closure_iff.mpr
  intro r hr
  use (x:ℂ)+((r/2:ℝ):ℂ)*Complex.I
  constructor
  · norm_num [upperHalfPlane,Complex.add_im,Complex.mul_im,hr]
  · rw [dist_comm,dist_eq_norm,show (x:ℂ)+((r/2:ℝ):ℂ)*Complex.I-(x:ℂ)=((r/2:ℝ):ℂ)*Complex.I by ring,
        norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith

def actualToothMapExtended (n : ℕ) (p : StrictExponent) (z : ℂ) : ℂ :=
  if 0<z.im then actualToothMap n p z else toothBoundaryMap n p z.re

theorem actualToothMapExtended_derivative {n : ℕ} (hn : 0<n) (p : StrictExponent) {z : ℂ}
    (hz : z∈upperHalfPlane) :
    HasDerivAt (actualToothMapExtended n p) (diskToothHerglotz n p (periodicExp z))⁻¹ z := by
  apply (actualToothMap_derivative hn p hz).congr_of_eventuallyEq
  exact Filter.Eventually.mono (show ∀ᶠ v in 𝓝 z,v∈upperHalfPlane from actual_upperHalfPlane_open.mem_nhds hz) (fun v hv =>
    (if_pos (show 0<v.im from hv) : actualToothMapExtended n p v=actualToothMap n p v))

theorem actualToothMapExtended_boundary_diff {n : ℕ} (hn : 0<n) (p : StrictExponent) {t : ℝ}
    (ht : toothGap n p t) :
    ∃ S : Set ℂ, (∀ᶠ u : ℝ in 𝓝 t,(u:ℂ)∈S) ∧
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
  have hN : ∀ᶠ u : ℝ in 𝓝 t, (u:ℂ)∈Metric.ball (t:ℂ) (r/2) :=
    (Complex.continuous_ofReal.tendsto t).eventually_mem (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [hN] with u hu
  exact Metric.isOpen_ball.inter_closure ⟨hu,actual_real_mem_closure_upper u⟩

theorem actualToothBoundaryMap_derivative {n : ℕ} (hn : 0<n) (p : StrictExponent) {t : ℝ}
    (ht : toothGap n p t) : HasDerivAt (toothBoundaryMap n p)
      (toothBoundaryValue n p (periodicExp t))⁻¹ t := by
  obtain ⟨S,hS,hD⟩ := actualToothMapExtended_boundary_diff hn p ht
  let T := {u : ℝ | (u:ℂ)∈S}
  have hT : T∈𝓝 t := hS
  have h := hD.comp_hasDerivWithinAt t Complex.ofRealCLM.hasFDerivAt.hasDerivAt.hasDerivWithinAt
    (show MapsTo (fun u : ℝ => (u:ℂ)) T S from fun u hu => hu)
  have H := h.hasDerivAt hT
  simpa [actualToothMapExtended,Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_im] using H

theorem actual_toothBoundaryAngle_derivative {n : ℕ} (hn : 0<n) (p : StrictExponent) {t : ℝ}
    (ht : toothGap n p t) (j : Fin (n+1))
    (hi : t∈Ioo (toothNode n p j.castSucc) (toothNode n p j.succ)) :
    HasDerivAt (toothBoundaryAngle n p) ((toothBoundaryValue n p (periodicExp t))⁻¹).re t := by
  have H := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (actualToothBoundaryMap_derivative hn p ht)
  have h := H.sub_const (toothCenter p j.val)
  apply h.congr_of_eventuallyEq
  filter_upwards [(isOpen_Ioo.mem_nhds hi : ∀ᶠ u in 𝓝 t,u∈Ioo (toothNode n p j.castSucc) (toothNode n p j.succ))] with u hu
  change toothBoundaryAngle n p u=(toothBoundaryMap n p u).re-toothCenter p j.val
  rw [actualToothBoundaryMap_re p (actual_toothGap_between_nodes p j hu),actual_rootsBefore_gap_rank p j hu,add_sub_cancel_left]
end R552
