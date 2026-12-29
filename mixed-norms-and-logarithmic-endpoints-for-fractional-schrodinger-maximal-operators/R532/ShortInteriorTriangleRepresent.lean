module
public import R532.ShortInteriorTriangleKernel
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem shortInteriorTriangle_nonneg {u:ℝ}(hu:0<u)(η:ℝ):
    0≤(shortInteriorTriangle u η).re∧‖shortInteriorTriangle u η‖≤1:=by
  unfold shortInteriorTriangle
  rw [Complex.ofReal_re,Complex.norm_real,Real.norm_of_nonneg (le_max_left _ _)]
  exact ⟨le_max_left _ _,max_le (by norm_num) (by linarith [div_nonneg (abs_nonneg η) hu.le])⟩

theorem shortInteriorTriangle_integrable {u:ℝ}(hu:0<u):Integrable (shortInteriorTriangle u):=by
  have hC:Continuous (shortInteriorTriangle u):=by unfold shortInteriorTriangle;fun_prop
  apply hC.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (K:=Icc (-u) u) isCompact_Icc
  intro η hη
  by_contra h
  have H:u≤|η|:=by change ¬(-u≤η∧η≤u) at h;rw [←abs_le] at h;exact (lt_of_not_ge h).le
  have H':1≤|η|/u:=(one_le_div hu).2 H
  exact hη (by unfold shortInteriorTriangle;rw [max_eq_left (sub_nonpos.mpr H'),Complex.ofReal_zero])

/-- A genuine second-derivative representation by triangular cutoffs,
valid at every nonzero frequency (the origin is Lebesgue-null). -/
theorem shortInterior_triangle_representation (m:ℝ→ℝ)(d:ℝ)
    (hm:ContDiffOn ℝ 2 m (Ioi 0))
    (hI:IntegrableOn (fun u=>u*deriv (deriv m) u) (Ioi 0))
    (hInf:Tendsto m atTop (𝓝 d))(hdInf:Tendsto (fun u=>u*deriv m u) atTop (𝓝 0))
    {η:ℝ}(hη:η≠0):
    m |η|=d+∫u in Ioi 0,u*deriv (deriv m) u*(shortInteriorTriangle u η).re:=by
  let r:=|η|
  have hr:0<r:=abs_pos.mpr hη
  let F:=fun u=> (u-r)*deriv m u-m u
  have hDiff (u:ℝ)(hu:0<u):HasDerivAt m (deriv m u) u:=
    ((hm.differentiableOn (by norm_num) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  have hm':ContDiffOn ℝ 1 (deriv m) (Ioi 0):=hm.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hDiff' (u:ℝ)(hu:0<u):HasDerivAt (deriv m) (deriv (deriv m) u) u:=
    ((hm'.differentiableOn (by norm_num) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  have hD:∀u∈Ici r,HasDerivAt F ((u-r)*deriv (deriv m) u) u:=by
    intro u hu
    have hu':0<u:=hr.trans_le hu
    have H:=((((hasDerivAt_id u).sub_const r).mul (hDiff' u hu')).sub (hDiff u hu'))
    convert H using 1
    · ext z; simp [F]
    · simp
  have hInt:IntegrableOn (fun u=>(u-r)*deriv (deriv m) u) (Ioi r):=by
    have hA:IntegrableOn (fun u=>u*deriv (deriv m) u) (Ioi r):=hI.mono_set (Ioi_subset_Ioi hr.le)
    refine (show Integrable (fun u=>u*deriv (deriv m) u) (volume.restrict (Ioi r)) from hA).mono (by
      have hC:ContinuousOn (fun u=>(u-r)*deriv (deriv m) u) (Ioi r):=
        (continuous_id.sub continuous_const).continuousOn.mul (((hm'.deriv_of_isOpen (m:=0) isOpen_Ioi (by norm_num)).continuousOn).mono (Ioi_subset_Ioi hr.le))
      exact hC.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    rw [norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr hu.le),norm_mul,Real.norm_of_nonneg (hr.trans hu).le]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hd0:Tendsto (deriv m) atTop (𝓝 0):=by
    have hQ:=hdInf.mul tendsto_inv_atTop_zero
    have hE:∀ᶠ u:ℝ in atTop, u*deriv m u*u⁻¹=deriv m u:=(eventually_gt_atTop (0:ℝ)).mono (fun u hu=>by field_simp)
    simpa only [mul_zero] using hQ.congr' hE
  have hLim:Tendsto F atTop (𝓝 (-d)):=by
    have hH: (fun u:ℝ=>(u-r)*deriv m u-m u)=fun u=>u*deriv m u-r*deriv m u-m u:=by funext;ring
    unfold F
    rw [hH]
    simpa using (hdInf.sub (hd0.const_mul r)).sub hInf
  have hFTC:=integral_Ioi_of_hasDerivAt_of_tendsto' hD hInt hLim
  have hF0:F r= -m r:=by simp [F]
  rw [hF0] at hFTC
  have hE:(∫u in Ioi 0,u*deriv (deriv m) u*(shortInteriorTriangle u η).re)=∫u in Ioi r,(u-r)*deriv (deriv m) u:=by
    have hSub:(Ioi r:Set ℝ)⊆Ioi 0:=Ioi_subset_Ioi hr.le
    have hzero:∀u∈Ioi 0 \ Ioi r,u*deriv (deriv m) u*(shortInteriorTriangle u η).re=0:=by
      intro u hu
      have hu0:0<u:=hu.1
      have huR:u≤r:=le_of_not_gt hu.2
      unfold shortInteriorTriangle
      rw [Complex.ofReal_re,max_eq_left (sub_nonpos.mpr ((one_le_div hu0).2 huR)),mul_zero]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hSub hzero]
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
      have hu0:0<u:=hr.trans hu
      unfold shortInteriorTriangle
      rw [Complex.ofReal_re,max_eq_right (sub_nonneg.mpr ((div_le_one hu0).2 hu.le))]
      field_simp
  rw [hE,hFTC]
  ring

end
end R532
