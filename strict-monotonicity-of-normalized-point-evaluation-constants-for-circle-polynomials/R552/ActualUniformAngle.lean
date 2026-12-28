module
public import R552.ActualUniformConformal
public import R552.ActualToothAngleLimits
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def uniformBoundaryRootRatio (p : ℝ) (w : ℂ) : ℂ := uniformBoundaryValue p w/(w-1)

def uniformBoundaryAngle (p t : ℝ) : ℝ := (uniformBoundaryValue p (periodicExp t)).arg

theorem actual_uniformGap_boundary_re_pos {p : ℝ} (hp : 1<p) {t : ℝ} (ht : t∈Ioo (0:ℝ) (2*Real.pi)) :
    0<(uniformBoundaryValue p (periodicExp t)).re := by
  rw [actual_uniformBoundaryValue_re hp (periodicExp_real_unit t)]
  unfold uniformComplexWeight
  exact Real.rpow_pos_of_pos (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (periodicExp_real_ne_one ht.1 ht.2)))) (by norm_num)) _

theorem actual_uniformRootRatio_limit_at_other_boundary {p : ℝ} (hp : 1<p) {w : ℂ}
    (hw : ‖w‖=1) (hws : w≠1) :
    Tendsto (uniformRootRatio p) (𝓝[Metric.ball 0 1] w) (𝓝 (uniformBoundaryRootRatio p w)) := by
  unfold uniformRootRatio uniformBoundaryRootRatio
  exact (actual_uniformBoundaryValue_limit hp hw).div
    ((continuous_id.sub continuous_const).continuousAt.continuousWithinAt) (sub_ne_zero.mpr hws)

theorem actual_uniformBoundaryRootRatio_limit {p : ℝ} (hp : 1<p) :
    Tendsto (uniformBoundaryRootRatio p) (𝓝[Metric.sphere 0 1 \ {1}] 1) (𝓝 (uniformRootRatioLimit p)) := by
  have h := Metric.tendsto_nhdsWithin_nhds.mp (actual_uniformRootRatio_full_limit hp)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hnear⟩ := h (ε/2) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro w hw hwnear
  have hw' : ‖w‖=1 := mem_sphere_zero_iff_norm.mp hw.1
  have hws : w≠1 := hw.2
  haveI : NeBot (𝓝[Metric.ball 0 1] w) := unit_ball_nhdsWithin_neBot hw'
  have hlim := (actual_uniformRootRatio_limit_at_other_boundary hp hw' hws).dist (tendsto_const_nhds (x:=uniformRootRatioLimit p))
  have hevent : ∀ᶠ z in 𝓝[Metric.ball 0 1] w, dist z 1<δ :=
    mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hwnear)
  have H := le_of_tendsto hlim (by
    filter_upwards [hevent,self_mem_nhdsWithin] with z hz hz'
    exact (hnear hz' hz).le)
  exact lt_of_le_of_lt H (by linarith)

theorem actual_uniformBoundaryRoot_slope_limit {p : ℝ} (hp : 1<p) {u : ℝ}
    (hs : periodicExp (u:ℂ)=1) :
    Tendsto (fun t : ℝ => uniformBoundaryValue p (periodicExp t)/((t:ℂ)-(u:ℂ))) (𝓝[≠] u)
      (𝓝 (-Complex.I*(uniformBoundaryDerivative p 1:ℂ))) := by
  let s := periodicExp (u:ℂ)
  have hs0 : s≠0 := Complex.exp_ne_zero _
  have hR := (actual_uniformBoundaryRootRatio_limit hp).comp (by simpa only [hs] using actual_periodicExp_to_sphere_punctured u)
  have h := (hasDerivAt_iff_tendsto_slope.mp (angularExp_hasDerivAt u))
  have h' : Tendsto (fun t : ℝ => (periodicExp (t:ℂ)-s)/((t:ℂ)-(u:ℂ))) (𝓝[≠] u) (𝓝 (Complex.I*s)) := by
    apply h.congr'
    filter_upwards with t
    dsimp [s,periodicExp]
    unfold slope
    rw [vsub_eq_sub,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_sub]
    ring
  have H := hR.mul h'
  have he : uniformRootRatioLimit p*(Complex.I*s)=-Complex.I*(uniformBoundaryDerivative p 1:ℂ) := by
    unfold uniformRootRatioLimit
    rw [show s=1 from hs]; ring
  rw [he] at H
  apply H.congr'
  have hx : ∀ᶠ t : ℝ in 𝓝[≠] u, |t-u|<2*Real.pi := by
    apply mem_nhdsWithin_of_mem_nhds
    exact Metric.isOpen_ball.mem_nhds (by simp [Real.dist_eq,Real.pi_pos])
  filter_upwards [hx,self_mem_nhdsWithin] with t ht ht'
  have hts : periodicExp (t:ℂ)-s≠0 := sub_ne_zero.mpr (periodicExp_real_ne_of_ne_close ht' ht)
  change uniformBoundaryRootRatio p (periodicExp t)*((periodicExp (t:ℂ)-s)/((t:ℂ)-(u:ℂ)))=_
  unfold uniformBoundaryRootRatio
  rw [show s=1 from hs] at hts ⊢
  field_simp [hts]

theorem actual_uniformBoundaryAngle_continuousOn {p : ℝ} (hp : 1<p) :
    ContinuousOn (uniformBoundaryAngle p) (Ioo (0:ℝ) (2*Real.pi)) := by
  intro t ht
  unfold uniformBoundaryAngle
  have hE : ContinuousAt (fun u : ℝ => periodicExp (u:ℂ)) t := (angularExp_hasDerivAt t).continuousAt
  have hb := (actual_uniformBoundaryValue_continuous hp (periodicExp t)
    (mem_sphere_zero_iff_norm.mpr (periodicExp_real_unit t))).comp (f:=fun u : ℝ => periodicExp (u:ℂ)) (hE.continuousWithinAt (s:=Ioo (0:ℝ) (2*Real.pi)))
    (by intro u hu; exact mem_sphere_zero_iff_norm.mpr (periodicExp_real_unit u))
  exact (Complex.continuousAt_arg (Or.inl (actual_uniformGap_boundary_re_pos hp ht))).comp_continuousWithinAt (f:=fun t : ℝ => uniformBoundaryValue p (periodicExp t)) hb

theorem actual_uniformBoundaryAngle_right {p : ℝ} (hp : 1<p) {u : ℝ}
    (hs : periodicExp (u:ℂ)=1) :
    Tendsto (uniformBoundaryAngle p) (𝓝[>] u) (𝓝 (-Real.pi/2)) := by
  let d := uniformBoundaryDerivative p 1
  have hd : 0<d := actual_uniformBoundaryDerivative_positive hp
  have h := (actual_uniformBoundaryRoot_slope_limit hp hs).mono_left
    (nhdsWithin_mono _ (show Ioi u ⊆ {u}ᶜ from fun t ht => ne_of_gt ht))
  have hslt : -Complex.I*(d:ℂ)∈Complex.slitPlane := Or.inr (by
    simp [Complex.mul_im,hd.ne'])
  have H := (Complex.continuousAt_arg hslt).tendsto.comp h
  have he : (-Complex.I*(d:ℂ)).arg = -Real.pi/2 := by
    rw [Complex.arg_mul_ofReal _ hd,Complex.arg_neg_I]; ring
  rw [he] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hpos : 0<t-u := sub_pos.mpr ht
  change (uniformBoundaryValue p (periodicExp t)/((t:ℂ)-(u:ℂ))).arg=_
  rw [←Complex.ofReal_sub,Complex.arg_div_ofReal _ hpos]
  rfl

theorem actual_uniformBoundaryAngle_left {p : ℝ} (hp : 1<p) {u : ℝ}
    (hs : periodicExp (u:ℂ)=1) :
    Tendsto (uniformBoundaryAngle p) (𝓝[<] u) (𝓝 (Real.pi/2)) := by
  let d := uniformBoundaryDerivative p 1
  have hd : 0<d := actual_uniformBoundaryDerivative_positive hp
  have h := ((actual_uniformBoundaryRoot_slope_limit hp hs).mono_left
    (nhdsWithin_mono _ (show Iio u ⊆ {u}ᶜ from fun t ht => ne_of_lt ht))).neg
  have h' : Tendsto (fun t : ℝ => uniformBoundaryValue p (periodicExp t)/((u:ℂ)-(t:ℂ))) (𝓝[<] u)
      (𝓝 (Complex.I*(d:ℂ))) := by
    simp only [neg_mul,neg_neg] at h
    apply h.congr'
    filter_upwards with t
    rw [←neg_sub,div_neg,neg_neg]
  have hslt : Complex.I*(d:ℂ)∈Complex.slitPlane := Or.inr (by
    simp [Complex.mul_im,hd.ne'])
  have H := (Complex.continuousAt_arg hslt).tendsto.comp h'
  rw [Complex.arg_mul_ofReal _ hd,Complex.arg_I] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hpos : 0<u-t := sub_pos.mpr ht
  change (uniformBoundaryValue p (periodicExp t)/((u:ℂ)-(t:ℂ))).arg=_
  rw [←Complex.ofReal_sub,Complex.arg_div_ofReal _ hpos]
  rfl

end R552
