module
public import R552.ActualSmallForwardBoundary
public import Mathlib.Analysis.Complex.RemovableSingularity
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def smallForwardReflectedF (n : ℕ) (hn : 0<n) (p : StrictExponent) (z : ℂ) : ℂ :=
  if 0<z.im then actualComparisonF n hn p z else if z.im<0 then conj (actualComparisonF n hn p (conj z))
  else (smallForwardBoundaryF n hn p z.re:ℂ)

theorem smallForwardReflectedF_upper_derivative {n : ℕ} (hn : 0<n) (p : StrictExponent)
    (hp : (p:ℝ)<2) {z : ℂ} (hz : z∈upperHalfPlane) (h0 : 0≤z.re) (h1 : z.re≤(n+1:ℝ)) :
    HasDerivAt (smallForwardReflectedF n hn p) (deriv (actualComparisonF n hn p) z) z := by
  have H := (actualComparisonF_derivative hn p hz (smallForwardPhysical_domain p hp.le hz h0 h1)).differentiableAt.hasDerivAt
  apply H.congr_of_eventuallyEq
  filter_upwards [actual_upperHalfPlane_open.mem_nhds hz] with v hv
  exact if_pos (show 0<v.im from hv)

theorem smallForwardReflectedF_upper_gap_diff {n : ℕ} (hn : 0<n) (p : StrictExponent)
    (hp : (p:ℝ)<2) (j : Fin (n+1)) {t : ℝ} (ht : t∈smallForwardGapInterval j) :
    HasDerivWithinAt (smallForwardReflectedF n hn p) (smallForwardBoundaryD n hn p t:ℂ)
      {z : ℂ | 0≤z.im} (t:ℂ) := by
  obtain ⟨r,hr,hnear⟩ := Metric.isOpen_iff.mp (isOpen_Ioo (a:=(j.val:ℝ)) (b:=(j.val+1:ℝ))) t ht
  let U := Metric.ball (t:ℂ) (r/2)∩upperHalfPlane
  have ho : IsOpen U := Metric.isOpen_ball.inter actual_upperHalfPlane_open
  have hv : Convex ℝ U := (convex_ball _ _).inter actual_upperHalfPlane_convex
  have hU : U⊆upperHalfPlane := inter_subset_right
  let F := smallForwardReflectedF n hn p
  have hgap (z : ℂ) (hz1 : z∈Metric.closedBall (t:ℂ) (r/2)) : z.re∈smallForwardGapInterval j := by
    apply hnear
    rw [Metric.mem_ball,Real.dist_eq]
    have hh := Metric.mem_closedBall.mp hz1
    rw [dist_eq_norm] at hh
    have H := Complex.abs_re_le_norm (z-(t:ℂ))
    rw [Complex.sub_re,Complex.ofReal_re] at H
    linarith
  have hd : DifferentiableOn ℝ F U := by
    intro z hz
    have hg := hgap z (Metric.ball_subset_closedBall hz.1)
    exact (smallForwardReflectedF_upper_derivative hn p hp (hU hz) ((show 0≤(j.val:ℝ) by positivity).trans hg.1.le) (hg.2.le.trans (by exact_mod_cast (Nat.succ_le_of_lt j.isLt)))).complexToReal_fderiv.differentiableAt.differentiableWithinAt
  have hc : ∀ z∈closure U,ContinuousWithinAt F U z := by
    intro z hz
    have hz1 : z∈Metric.closedBall (t:ℂ) (r/2) := Metric.isClosed_closedBall.closure_subset_iff.mpr
      (inter_subset_left.trans Metric.ball_subset_closedBall) hz
    have hz2 : 0≤z.im := (isClosed_le continuous_const Complex.continuous_im).closure_subset_iff.mpr
      (fun v hv => (show 0<v.im from hU hv).le) hz
    have hg := hgap z hz1
    rcases hz2.eq_or_lt with H|H
    · have he : (z.re:ℂ)=z := Complex.ext rfl (by simpa using H)
      have hL := (smallForwardF_boundary_limit hn p hp j hg).mono_left (nhdsWithin_mono _ hU)
      rw [he] at hL
      have hF : F z=(smallForwardBoundaryF n hn p z.re:ℂ) := by unfold F smallForwardReflectedF; rw [if_neg (not_lt.mpr H.ge),if_neg (by linarith)]
      change Tendsto F (𝓝[U] z) (𝓝 (F z))
      rw [hF]
      apply hL.congr'
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (if_pos (show 0<v.im from hU hv)).symm
    · exact (smallForwardReflectedF_upper_derivative hn p hp H ((show 0≤(j.val:ℝ) by positivity).trans hg.1.le) (hg.2.le.trans (by exact_mod_cast (Nat.succ_le_of_lt j.isLt)))).continuousAt.continuousWithinAt
  have hlim := (smallForwardF_boundary_deriv_limit hn p hp j ht).mono_left (nhdsWithin_mono _ hU)
  have hL := hlim.smul (tendsto_const_nhds (x:=(1 : ℂ→L[ℝ]ℂ)))
  have hL' : Tendsto (fun z => fderiv ℝ F z) (𝓝[U] (t:ℂ))
      (𝓝 (((smallForwardBoundaryD n hn p t:ℝ):ℂ) • (1 : ℂ→L[ℝ]ℂ))) := by
    apply hL.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hg := hgap z (Metric.ball_subset_closedBall hz.1)
    exact (smallForwardReflectedF_upper_derivative hn p hp (hU hz) ((show 0≤(j.val:ℝ) by positivity).trans hg.1.le) (hg.2.le.trans (by exact_mod_cast (Nat.succ_le_of_lt j.isLt)))).complexToReal_fderiv.fderiv.symm
  have hD := hasFDerivWithinAt_closure_of_tendsto_fderiv hd hv ho hc hL'
  have he : HasDerivWithinAt F (smallForwardBoundaryD n hn p t:ℂ) (closure U) (t:ℂ) := by
    rw [hasDerivWithinAt_iff_isLittleO]
    have H := (hasFDerivWithinAt_iff_isLittleO.mp hD)
    simpa [mul_comm] using H
  have hsub : Metric.ball (t:ℂ) (r/2)∩{z : ℂ|0≤z.im}⊆closure U := by
    intro z hz
    apply Metric.isOpen_ball.inter_closure
    refine ⟨hz.1,?_⟩
    rcases (show 0≤z.im from hz.2).eq_or_lt with h|h
    · have H : (z.re:ℂ)=z := Complex.ext rfl (by simpa using h)
      rw [←H]; exact actual_real_mem_closure_upper _
    · exact subset_closure h
  exact (hasDerivWithinAt_inter (Metric.ball_mem_nhds _ (by positivity : 0<r/2))).mp
    (he.mono (by simpa [inter_comm] using hsub))

theorem smallForwardReflectedF_conj (n : ℕ) (hn : 0<n) (p : StrictExponent) (z : ℂ) :
    smallForwardReflectedF n hn p (conj z)=conj (smallForwardReflectedF n hn p z) := by
  unfold smallForwardReflectedF
  rw [Complex.conj_im]
  rcases lt_trichotomy 0 z.im with H|H|H
  · rw [if_neg (by linarith),if_pos (by linarith),if_pos H]; simp
  · simp [H.symm,Complex.conj_re]
  · rw [if_pos (by linarith),if_neg (by linarith),if_pos H]; simp

theorem smallForwardReflectedF_gap_derivative {n : ℕ} (hn : 0<n) (p : StrictExponent)
    (hp : (p:ℝ)<2) (j : Fin (n+1)) {t : ℝ} (ht : t∈smallForwardGapInterval j) :
    HasDerivAt (smallForwardReflectedF n hn p) (smallForwardBoundaryD n hn p t:ℂ) (t:ℂ) := by
  let F := smallForwardReflectedF n hn p
  let c := (smallForwardBoundaryD n hn p t:ℂ)
  have h := smallForwardReflectedF_upper_gap_diff hn p hp j ht
  rw [hasDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff] at h
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,hbound⟩ := Metric.mem_nhdsWithin_iff.mp (h hε)
  apply Metric.mem_nhds_iff.mpr
  refine ⟨r,hr,?_⟩
  intro z hz
  change ‖F z-F t-(z-(t:ℂ))•c‖≤ε*‖z-(t:ℂ)‖
  rw [smul_eq_mul,mul_comm (z-(t:ℂ)) c]
  have H (w : ℂ) (hw : dist w (t:ℂ)<r) (hm : 0≤w.im) :
      ‖F w-F t-c*(w-(t:ℂ))‖≤ε*‖w-(t:ℂ)‖ := by have H := hbound ⟨hw,hm⟩; simpa [smul_eq_mul,mul_comm] using H
  rcases le_or_gt 0 z.im with hpos|hneg
  · exact H z hz hpos
  · have hc : dist (conj z) (t:ℂ)<r := by
      rw [dist_eq_norm,show conj z-(t:ℂ)=conj (z-(t:ℂ)) by simp,Complex.norm_conj,←dist_eq_norm]
      exact hz
    have H' := H (conj z) hc (by simpa [Complex.conj_im] using hneg.le)
    have he : ‖F (conj z)-F t-c*(conj z-(t:ℂ))‖=‖F z-F t-c*(z-(t:ℂ))‖ := by
      have htF : conj (F (t:ℂ))=F (t:ℂ) := by rw [←smallForwardReflectedF_conj,Complex.conj_ofReal]
      have hc' : conj c=c := Complex.conj_ofReal _
      have hE : F (conj z)-F t-c*(conj z-(t:ℂ))=conj (F z-F t-c*(z-(t:ℂ))) := by
        rw [map_sub,map_sub,map_mul,map_sub,Complex.conj_ofReal,Complex.conj_ofReal,htF,show F (conj z)=conj (F z) from smallForwardReflectedF_conj n hn p z]
      rw [hE,Complex.norm_conj]
    rw [he,show conj z-(t:ℂ)=conj (z-(t:ℂ)) by simp,Complex.norm_conj] at H'
    exact H'

end R552
