module
public import R552.ActualComparisonSeam
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_uniformHeightRatio_bounded {p : ℝ} (hp : 1<p) :
    ∃ C : ℝ, ∀ w∈Metric.ball (0:ℂ) 1, uniformHeightRatio p w≤C := by
  by_contra! h
  choose w hw hbig using fun i : ℕ => h (i:ℝ)
  have hcompact : IsCompact (Metric.closedBall (0:ℂ) 1) := isCompact_closedBall _ _
  obtain ⟨s,hs,φ,hφ,hlim⟩ := hcompact.tendsto_subseq' (Frequently.of_forall (fun i=>Metric.ball_subset_closedBall (hw i)))
  have hT : Tendsto (fun i=>uniformHeightRatio p (w (φ i))) atTop atTop := by
    apply tendsto_atTop_mono (fun i=>(hbig (φ i)).le)
    exact tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hs' := mem_closedBall_zero_iff.mp hs
  have hu : Tendsto (fun i=>w (φ i)) atTop (𝓝[Metric.ball (0:ℂ) 1] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall fun i=>hw (φ i)⟩
  rcases hs'.eq_or_lt with he|he
  · by_cases hs1 : s=1
    · subst s
      exact (not_tendsto_nhds_of_tendsto_atTop hT _) ((actual_uniformHeightRatio_seam_limit hp).comp hu)
    · have hB : 0<(uniformBoundaryValue p s).re := by
        rw [actual_uniformBoundaryValue_re hp he]
        unfold uniformComplexWeight
        exact Real.rpow_pos_of_pos (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hs1))) (by norm_num)) _
      have hB0 : uniformBoundaryValue p s≠0 := by intro h; rw [h,Complex.zero_re] at hB; linarith
      have hN : Tendsto (fun w : ℂ=>‖1-w‖^p) (𝓝[Metric.ball 0 1] s) (𝓝 (‖1-s‖^p)) :=
        ((continuous_const.sub continuous_id).norm.rpow_const (fun _=>Or.inr (by linarith : 0≤p))).continuousAt.continuousWithinAt
      have hR := hN.div ((actual_uniformBoundaryValue_limit hp he).norm.const_mul (2^p))
        (mul_ne_zero (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).ne' (norm_ne_zero_iff.mpr hB0))
      change Tendsto (uniformHeightRatio p) _ _ at hR
      exact (not_tendsto_nhds_of_tendsto_atTop hT _) (hR.comp hu)
  · have hH := (uniformHerglotz_hasDerivAt (by linarith : 0<p) he).continuousAt
    have hH0 : uniformHerglotz p s≠0 := by intro h; have hpos := uniformHerglotz_positive_re (by linarith : 0<p) he; rw [h,Complex.zero_re] at hpos; linarith
    have hc : ContinuousAt (uniformHeightRatio p) s := by
      unfold uniformHeightRatio
      exact ((continuous_const.sub continuous_id).norm.rpow_const (fun _=>Or.inr (by linarith : 0≤p))).continuousAt.div
        (hH.norm.const_mul _) (mul_ne_zero (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).ne' (norm_ne_zero_iff.mpr hH0))
    exact (not_tendsto_nhds_of_tendsto_atTop hT _) (hc.tendsto.comp hlim)

theorem uniformToothMap_global_height_upper {p : ℝ} (hp : 1<p) :
    ∃ C : ℝ, ∀ z∈upperHalfPlane, (uniformToothMap p z).im≤uniformSlope p*z.im+C := by
  obtain ⟨C,hC⟩ := actual_uniformHeightRatio_bounded hp
  have hCp : 0<C := (uniformHeightRatio_pos (by linarith : 0<p) (w:=0) (by norm_num)).trans_le (hC 0 (by simp))
  refine ⟨Real.log C,?_⟩
  intro z hz
  rw [actual_uniformMap_im hp hz]
  gcongr
  · exact uniformHeightRatio_pos (by linarith) (periodicExp_norm_lt hz)
  · exact hC _ (mem_ball_zero_iff.mpr (periodicExp_norm_lt hz))

theorem actualToothMap_im_at_upper {X : Type*} {l : Filter X} {u : X→ℂ} {n : ℕ}
    (p : StrictExponent) (hu : Tendsto (fun x=>(u x).im) l atTop) :
    Tendsto (fun x=>(actualToothMap n p (u x)).im) l atTop := by
  obtain ⟨Y,K,hK⟩ := actual_toothHeight_upper_control (n:=n) p
  have H : Tendsto (fun x=>toothSlope n p*(u x).im-K) l atTop := by
    apply tendsto_atTop.2; intro b
    filter_upwards [hu.eventually_ge_atTop ((b+K)/toothSlope n p)] with x hx
    have H := (div_le_iff₀ (toothSlope_pos n p)).mp hx
    linarith
  apply tendsto_atTop_mono' l _ H
  filter_upwards [hu.eventually_gt_atTop Y] with x hx
  have he := (abs_le.mp (hK _ hx).2).1
  linarith

theorem actualComparisonL_seam_top {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ)) :
    Tendsto (fun y : ℝ=>(uniformToothInverse (p:ℝ) p.2 (actualToothMap n p ((y:ℂ)*Complex.I))).im) atTop atTop := by
  let z (y : ℝ) := (y:ℂ)*Complex.I
  let u (y : ℝ) := uniformToothInverse (p:ℝ) p.2 (actualToothMap n p (z y))
  have hz : Tendsto (fun y=>(z y).im) atTop atTop := by
    have h : (fun y : ℝ=>(z y).im)=id := by
      funext y; simp [z,Complex.mul_im]
    rw [h]
    exact tendsto_id
  have hW := actualToothMap_im_at_upper (n:=n) p hz
  obtain ⟨C,hC⟩ := uniformToothMap_global_height_upper p.2
  have H : Tendsto (fun y=>( (actualToothMap n p (z y)).im-C)/uniformSlope (p:ℝ)) atTop atTop := by
    apply tendsto_atTop.2; intro b
    filter_upwards [hW.eventually_ge_atTop (b*uniformSlope (p:ℝ)+C)] with y hy
    exact (le_div_iff₀ (uniformSlope_pos p.2)).mpr (by linarith)
  apply tendsto_atTop_mono' atTop _ H
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  have hh := actualComparisonL_seam_preimage hn p hp hy
  have hd := actualComparisonL_domain hn p hp.le (z:=z y) (by simp [z,upperHalfPlane,Complex.mul_im,hy])
    (by simp [z,Complex.mul_re]) (by simp [z,Complex.mul_re,Real.pi_pos.le])
  have hEq := (uniformToothInverse_right p.2 hd).2
  have hbound := hC (u y) hh.1
  rw [hEq] at hbound
  exact (div_le_iff₀ (uniformSlope_pos p.2)).mpr (by linarith)

theorem actualComparisonXi_upper_limit {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ)) :
    Tendsto (actualComparisonXi n p) atTop (𝓝 (actualComparisonC p)) := by
  let u (y : ℝ) := uniformToothInverse (p:ℝ) p.2 (actualToothMap n p ((y:ℂ)*Complex.I))
  have H := uniformToothMap_upper_real_asymptotic p.2 (actualComparisonL_seam_top hn p hp)
  have hc : Tendsto (fun y=>-(uniformSlope (p:ℝ)*(u y).re)) atTop (𝓝 (uniformOffset (p:ℝ))) := by
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    have hz : (y:ℂ)*Complex.I∈upperHalfPlane := by simp [upperHalfPlane,Complex.mul_im,hy]
    have hd := actualComparisonL_domain hn p hp.le hz (by simp [Complex.mul_re]) (by simp [Complex.mul_re,Real.pi_pos.le])
    have hEq := (uniformToothInverse_right p.2 hd).2
    change (uniformToothMap (p:ℝ) (u y)).re-uniformSlope (p:ℝ)*(u y).re=_
    rw [hEq,actualToothMap_axis p hy,zero_sub]
  have hh := hc.neg.div_const (uniformSlope (p:ℝ)*(2*Real.pi))
  rw [show -uniformOffset (p:ℝ)/(uniformSlope (p:ℝ)*(2*Real.pi))=actualComparisonC p by
    unfold uniformOffset uniformSlope actualComparisonC
    field_simp [Real.pi_ne_zero,show (p:ℝ)≠0 by linarith]
    ring] at hh
  apply hh.congr'
  filter_upwards with y
  unfold actualComparisonXi actualComparisonL
  rw [Complex.div_ofReal_re]
  change - -(uniformSlope (p:ℝ)*(u y).re)/(uniformSlope (p:ℝ)*(2*Real.pi))=(u y).re/(2*Real.pi)
  rw [neg_neg]
  field_simp [(uniformSlope_pos p.2).ne',Real.pi_ne_zero]

end R552
