module
public import R552.ActualToothArcTrace
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def toothBoundaryRootRatio (n : ℕ) (p : StrictExponent) (s w : ℂ) : ℂ := toothBoundaryValue n p w/(w-s)

theorem unit_ball_nhdsWithin_neBot {w : ℂ} (hw : ‖w‖=1) : NeBot (𝓝[Metric.ball 0 1] w) := by
  rw [←mem_closure_iff_nhdsWithin_neBot,closure_ball _ one_ne_zero]
  exact mem_closedBall_zero_iff.mpr hw.le

theorem actual_toothRootRatio_limit_at_other_boundary {n : ℕ} (p : StrictExponent) {s w : ℂ}
    (hw : ‖w‖=1) (hws : w≠s) :
    Tendsto (toothRootRatio n p s) (𝓝[Metric.ball 0 1] w) (𝓝 (toothBoundaryRootRatio n p s w)) := by
  unfold toothRootRatio toothBoundaryRootRatio
  exact (actual_toothBoundaryValue_limit p hw).div
    ((continuous_id.sub continuous_const).continuousAt.continuousWithinAt) (sub_ne_zero.mpr hws)

theorem actual_toothBoundaryRootRatio_limit {n : ℕ} (hn : 0<n) (p : StrictExponent) {s : ℂ}
    (hs : s=1 ∨ s∈(extremalPolynomial n p).roots) :
    Tendsto (toothBoundaryRootRatio n p s) (𝓝[Metric.sphere 0 1 \ {s}] s) (𝓝 (toothRootRatioLimit n p s)) := by
  have h := Metric.tendsto_nhdsWithin_nhds.mp (actual_toothRootRatio_full_limit hn p hs)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hnear⟩ := h (ε/2) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro w hw hwnear
  have hw' : ‖w‖=1 := mem_sphere_zero_iff_norm.mp hw.1
  have hws : w≠s := hw.2
  haveI : NeBot (𝓝[Metric.ball 0 1] w) := unit_ball_nhdsWithin_neBot hw'
  have hlim := (actual_toothRootRatio_limit_at_other_boundary (n:=n) p hw' hws).dist (tendsto_const_nhds (x:=toothRootRatioLimit n p s))
  have hevent : ∀ᶠ z in 𝓝[Metric.ball 0 1] w, dist z s<δ :=
    mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hwnear)
  have H := le_of_tendsto hlim (by
    filter_upwards [hevent,self_mem_nhdsWithin] with z hz hz'
    exact (hnear hz' hz).le)
  exact lt_of_le_of_lt H (by linarith)

theorem periodicExp_real_ne_of_ne_close {t u : ℝ} (hne : t≠u) (hclose : |t-u|<2*Real.pi) :
    periodicExp (t:ℂ)≠periodicExp (u:ℂ) := by
  intro h
  have he : periodicExp ((t-u:ℝ):ℂ)=1 := by
    unfold periodicExp at h ⊢
    rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub,h,div_self (Complex.exp_ne_zero _)]
  unfold periodicExp at he
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp he
  have H := congrArg Complex.im hk
  simp [Complex.mul_im,Complex.mul_re] at H
  have hk1 : |(k:ℝ)|<1 := by
    rw [H,abs_mul,abs_of_pos (show 0<2*Real.pi by positivity)] at hclose
    by_contra! hh
    have hπ : 0 < 2*Real.pi := by positivity
    nlinarith
  have hk0 : k=0 := by
    have hk' : |k|<(1:ℤ) := by exact_mod_cast hk1
    have hh := abs_lt.mp hk'
    omega
  rw [hk0,Int.cast_zero,zero_mul] at H
  exact hne (sub_eq_zero.mp H)

theorem actual_periodicExp_to_sphere_punctured (u : ℝ) :
    Tendsto (fun t : ℝ => periodicExp (t:ℂ)) (𝓝[≠] u)
      (𝓝[Metric.sphere 0 1 \ {periodicExp (u:ℂ)}] (periodicExp (u:ℂ))) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · exact (angularExp_hasDerivAt u).continuousAt.continuousWithinAt
  · have hnear : ∀ᶠ t : ℝ in 𝓝[≠] u, |t-u|<2*Real.pi := by
      apply mem_nhdsWithin_of_mem_nhds
      exact Metric.isOpen_ball.mem_nhds (by simp [Real.dist_eq,Real.pi_pos])
    filter_upwards [hnear,self_mem_nhdsWithin] with t ht ht'
    exact ⟨mem_sphere_zero_iff_norm.mpr (periodicExp_real_unit t),periodicExp_real_ne_of_ne_close ht' ht⟩

theorem actual_toothBoundaryRoot_slope_limit {n : ℕ} (hn : 0<n) (p : StrictExponent) {u : ℝ}
    (hs : periodicExp (u:ℂ)=1 ∨ periodicExp (u:ℂ)∈(extremalPolynomial n p).roots) :
    Tendsto (fun t : ℝ => toothBoundaryValue n p (periodicExp t)/((t:ℂ)-(u:ℂ))) (𝓝[≠] u)
      (𝓝 (-Complex.I*(toothBoundaryDerivative n p (periodicExp u):ℂ))) := by
  let s := periodicExp (u:ℂ)
  have hs0 : s≠0 := Complex.exp_ne_zero _
  have hR := (actual_toothBoundaryRootRatio_limit hn p hs).comp (actual_periodicExp_to_sphere_punctured u)
  have h := (hasDerivAt_iff_tendsto_slope.mp (angularExp_hasDerivAt u))
  have h' : Tendsto (fun t : ℝ => (periodicExp (t:ℂ)-s)/((t:ℂ)-(u:ℂ))) (𝓝[≠] u) (𝓝 (Complex.I*s)) := by
    apply h.congr'
    filter_upwards with t
    dsimp [s,periodicExp]
    unfold slope
    rw [vsub_eq_sub,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_sub]
    ring
  have H := hR.mul h'
  have he : toothRootRatioLimit n p s*(Complex.I*s)=-Complex.I*(toothBoundaryDerivative n p s:ℂ) := by
    unfold toothRootRatioLimit
    field_simp [hs0]
  rw [he] at H
  apply H.congr'
  have hx : ∀ᶠ t : ℝ in 𝓝[≠] u, |t-u|<2*Real.pi := by
    apply mem_nhdsWithin_of_mem_nhds
    exact Metric.isOpen_ball.mem_nhds (by simp [Real.dist_eq,Real.pi_pos])
  filter_upwards [hx,self_mem_nhdsWithin] with t ht ht'
  have hts : periodicExp (t:ℂ)-s≠0 := sub_ne_zero.mpr (periodicExp_real_ne_of_ne_close ht' ht)
  change toothBoundaryRootRatio n p s (periodicExp t)*((periodicExp (t:ℂ)-s)/((t:ℂ)-(u:ℂ)))=_
  unfold toothBoundaryRootRatio
  field_simp [hts]

end R552
