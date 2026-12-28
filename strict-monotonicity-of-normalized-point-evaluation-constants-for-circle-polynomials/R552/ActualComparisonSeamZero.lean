module
public import R552.ActualComparisonUpper
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem actualComparisonL_seam_bottom {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ)) :
    Tendsto (fun y : ℝ=>uniformToothInverse (p:ℝ) p.2 (actualToothMap n p ((y:ℂ)*Complex.I))) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_iff_seq_tendsto]
  intro y hy
  obtain ⟨hyL,hyP⟩ := tendsto_nhdsWithin_iff.mp hy
  let Y (i : ℕ) := if 0<y i then y i else 1
  have hY (i : ℕ) : 0<Y i := by unfold Y; split <;> linarith
  have hYY : Y=ᶠ[atTop] y := by filter_upwards [hyP] with i hi; exact if_pos hi
  have hYL : Tendsto Y atTop (𝓝 0) := hyL.congr' hYY.symm
  let u (i : ℕ) := uniformToothInverse (p:ℝ) p.2 (actualToothMap n p ((Y i:ℂ)*Complex.I))
  have hu (i : ℕ) := actualComparisonL_seam_preimage hn p hp (hY i)
  have hEq (i : ℕ) : uniformToothMap (p:ℝ) (u i)=actualToothMap n p ((Y i:ℂ)*Complex.I) := by
    apply (uniformToothInverse_right p.2 _).2
    exact actualComparisonL_domain hn p hp.le (by simp [upperHalfPlane,Complex.mul_im,hY i]) (by simp [Complex.mul_re]) (by simp [Complex.mul_re,Real.pi_pos.le])
  have hT : Tendsto (fun i=>(actualToothMap n p ((Y i:ℂ)*Complex.I)).im) atTop atBot := by
    have H := actualToothMap_endpoint_im_atBot hn p (t:=0) (Or.inl (by simp [periodicExp]))
    have hh : Tendsto (fun i=>(Y i:ℂ)*Complex.I) atTop (𝓝[upperHalfPlane] (0:ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      have hmul : Continuous (fun y : ℝ=>(y:ℂ)*Complex.I) := Complex.continuous_ofReal.mul continuous_const
      have H := (hmul.tendsto 0).comp hYL
      have H' : Tendsto (fun i=>(Y i:ℂ)*Complex.I) atTop (𝓝 ((0:ℂ)*Complex.I)) := H
      exact ⟨by simpa only [Complex.ofReal_zero,zero_mul] using H',
        Eventually.of_forall fun i=>by simp [upperHalfPlane,Complex.mul_im,hY i]⟩
    exact H.comp hh
  have hT' : Tendsto (fun i=>(uniformToothMap (p:ℝ) (u i)).im) atTop atBot := hT.congr' (Eventually.of_forall fun i=>congrArg Complex.im (hEq i).symm)
  obtain ⟨B,C,hBC⟩ := actual_uniformHeight_upper_control p.2
  let D := max B ((|C|+1)/uniformSlope (p:ℝ))
  have hbound : ∀ᶠ i in atTop,(u i).im≤D := by
    filter_upwards [hT'.eventually_lt_atBot 0] with i hi
    by_contra! h
    have HB : B<(u i).im := (le_max_left _ _).trans_lt h
    have HD : (|C|+1)/uniformSlope (p:ℝ)<(u i).im := (le_max_right _ _).trans_lt h
    have H := (abs_le.mp (hBC _ HB).2).1
    have HH := (div_lt_iff₀ (uniformSlope_pos p.2)).mp HD
    linarith [le_abs_self C]
  have hUbound : ∀ᶠ i in atTop,u i∈Metric.closedBall 0 (Real.pi+D) := by
    filter_upwards [hbound] with i hi
    apply mem_closedBall_zero_iff.mpr
    have h := hu i
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by rw [abs_of_pos h.2.1,abs_of_pos (show 0<(u i).im from h.1)]; linarith [h.2.2])
  have hUL : Tendsto u atTop (𝓝 0) := by
    by_contra! hbad
    obtain ⟨V,hV,hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hbad
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hV
    have hfar : ∃ᶠ i in atTop,u i∉Metric.ball 0 ε := hfreq.mono (fun _ hi h=>hi (hsub h))
    have hC : IsCompact (Metric.closedBall (0:ℂ) (Real.pi+D)∩(Metric.ball 0 ε)ᶜ) :=
      (isCompact_closedBall _ _).inter_right Metric.isOpen_ball.isClosed_compl
    obtain ⟨s,hs,φ,hφ,hlim⟩ := hC.tendsto_subseq' (hfar.and_eventually hUbound |>.mono (fun i hi=>⟨hi.2,hi.1⟩))
    have hTφ := hT'.comp hφ.tendsto_atTop
    have hr0 : 0≤s.re := ge_of_tendsto ((Complex.continuous_re.tendsto s).comp hlim) (Eventually.of_forall fun i=>(hu (φ i)).2.1.le)
    have hr1 : s.re≤Real.pi := le_of_tendsto ((Complex.continuous_re.tendsto s).comp hlim) (Eventually.of_forall fun i=>(hu (φ i)).2.2.le)
    have hi : 0≤s.im := ge_of_tendsto ((Complex.continuous_im.tendsto s).comp hlim) (Eventually.of_forall fun i=>(show 0<(u (φ i)).im from (hu (φ i)).1).le)
    rcases hi.eq_or_lt with hi|hi
    · have hs0 : s≠0 := by intro h; rw [h] at hs; exact hs.2 (Metric.mem_ball_self hε)
      have hsre : 0<s.re := lt_of_le_of_ne hr0 (by intro h; exact hs0 (Complex.ext h.symm hi.symm))
      have he : (s.re:ℂ)=s := Complex.ext rfl (by simpa using hi)
      have ht : s.re∈Ioo (0:ℝ) (2*Real.pi) := ⟨hsre,by linarith [Real.pi_pos]⟩
      have hL : Tendsto (fun i=>u (φ i)) atTop (𝓝[upperHalfPlane] (s.re:ℂ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨he.symm ▸ hlim,Eventually.of_forall fun i=>(hu (φ i)).1⟩
      have hh := (actual_uniformMap_boundary_limit p.2 ht).comp hL
      exact (not_tendsto_nhds_of_tendsto_atBot hTφ _) (Complex.continuous_im.continuousAt.tendsto.comp hh)
    · have hh := (uniformToothMap_derivative p.2 hi).continuousAt.tendsto.comp hlim
      exact (not_tendsto_nhds_of_tendsto_atBot hTφ _) (Complex.continuous_im.continuousAt.tendsto.comp hh)
  apply hUL.congr'
  filter_upwards [hYY] with i hi
  simp [u,hi]

theorem actualComparisonXi_zero_limit {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ)) :
    Tendsto (actualComparisonXi n p) (𝓝[>] 0) (𝓝 0) := by
  have h := (Complex.continuous_re.tendsto 0).comp (actualComparisonL_seam_bottom hn p hp)
  have h' := h.div_const (2*Real.pi)
  simp only [Complex.zero_re,zero_div] at h'
  apply h'.congr'
  filter_upwards with y
  unfold actualComparisonXi actualComparisonL
  rw [Complex.div_ofReal_re]
  rfl

theorem actualComparisonXi_range {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ)) (y : ℝ) (hy : 0<y) :
    0<actualComparisonXi n p y ∧ actualComparisonXi n p y<actualComparisonC p := by
  have hmono := actualComparisonXi_strictMono hn p hp
  constructor
  · have hu := actualComparisonL_seam_preimage hn p hp hy
    unfold actualComparisonXi actualComparisonL
    rw [Complex.div_ofReal_re]
    exact div_pos hu.2.1 (by positivity)
  · have H := hmono (show y∈Ioi (0:ℝ) from hy) (show y+1∈Ioi (0:ℝ) from by change 0<y+1; linarith) (by linarith : y<y+1)
    have hEv : ∀ᶠ z : ℝ in atTop,actualComparisonXi n p (y+1)≤actualComparisonXi n p z := by
      filter_upwards [eventually_ge_atTop (y+1)] with z hz
      exact hmono.monotoneOn (show y+1∈Ioi (0:ℝ) from by change 0<y+1; linarith) (show z∈Ioi (0:ℝ) from by change 0<z; linarith) hz
    have H' : actualComparisonXi n p (y+1)≤actualComparisonC p := ge_of_tendsto (actualComparisonXi_upper_limit hn p hp) hEv
    exact H.trans_le H'

end R552
