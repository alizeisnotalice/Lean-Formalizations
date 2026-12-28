module
public import R552.ActualToothBoundaryEscape
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actualToothMap_bounded_preimages {n : ℕ} (p : StrictExponent) (L : ℝ) :
    ∃ K : ℝ, ∀ z∈upperHalfPlane, ‖actualToothMap n p z‖≤L → ‖z‖≤K := by
  let b := toothSlope n p
  have hb : 0<b := toothSlope_pos n p
  let D := (3+(n:ℝ)*p)*Real.pi
  obtain ⟨Y,K,hK⟩ := actual_toothHeight_upper_control (n:=n) p
  refine ⟨(L+D)/b+max Y ((L+K)/b),?_⟩
  intro z hz hf
  have hy : 0<z.im := hz
  have hr : |z.re|≤(L+D)/b := by
    have H := actualToothMap_real_drift (n:=n) p z
    have H' : |b*z.re|≤L+D := by
      calc
        _=|(actualToothMap n p z).re-((actualToothMap n p z).re-b*z.re)| := by ring_nf
        _≤|(actualToothMap n p z).re|+|(actualToothMap n p z).re-b*z.re| := abs_sub _ _
        _≤_ := add_le_add ((Complex.abs_re_le_norm _).trans hf) H
    rw [abs_mul,abs_of_pos hb] at H'
    exact (le_div_iff₀ hb).mpr (by simpa [mul_comm] using H')
  have hi : z.im≤max Y ((L+K)/b) := by
    by_cases h : z.im≤Y
    · exact h.trans (le_max_left _ _)
    · have H := (hK z (lt_of_not_ge h)).2
      have hi' : z.im≤(L+K)/b := by
        apply (le_div_iff₀ hb).mpr
        have hp := Complex.im_le_norm (actualToothMap n p z)
        have H' := (abs_le.mp H).1
        linarith
      exact hi'.trans (le_max_right _ _)
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by rw [abs_of_pos hy]; exact add_le_add hr hi)

theorem actualToothMap_image_rel_closed {n : ℕ} (hn : 0<n) (p : StrictExponent) :
    closure (actualToothMap n p '' upperHalfPlane)∩actualToothDomain n p⊆actualToothMap n p '' upperHalfPlane := by
  intro w hw
  obtain ⟨y,hy,hl⟩ := mem_closure_iff_seq_limit.mp hw.1
  choose x hx he using hy
  have hW : Tendsto (fun i => actualToothMap n p (x i)) atTop (𝓝 w) := by
    simpa only [he] using hl
  have hW' : ∀ᶠ i in atTop, ‖actualToothMap n p (x i)‖≤‖w‖+1 := by
    have H := (hW.norm.eventually_lt_const (show ‖w‖<‖w‖+1 by linarith))
    exact H.mono (fun i hi => hi.le)
  obtain ⟨K,hK⟩ := actualToothMap_bounded_preimages (n:=n) p (‖w‖+1)
  have hbound : ∀ᶠ i in atTop,x i∈Metric.closedBall 0 K :=
    hW'.mono fun i hi => mem_closedBall_zero_iff.mpr (hK (x i) (hx i) hi)
  obtain ⟨z,hz,φ,hφ,hlim⟩ := (isCompact_closedBall (0:ℂ) K).tendsto_subseq' hbound.frequently
  have hWφ : Tendsto (fun i => actualToothMap n p (x (φ i))) atTop (𝓝 w) :=
    hW.comp hφ.tendsto_atTop
  have hpos : 0≤z.im := ge_of_tendsto ((Complex.continuous_im.tendsto z).comp hlim)
    (Eventually.of_forall (fun i => (show 0<(x (φ i)).im from hx _).le))
  rcases hpos.eq_or_lt with h|h
  · exact False.elim (actualToothMap_no_finite_boundary_limit hn p (x:=fun i=>x (φ i))
      (fun i => hx _) h.symm hlim hWφ hw.2)
  · refine ⟨z,h,?_⟩
    exact tendsto_nhds_unique ((actualToothMap_derivative hn p h).continuousAt.tendsto.comp hlim) hWφ

theorem actual_toothMap_image_eq {n : ℕ} (hn : 0<n) (p : StrictExponent) :
    actualToothMap n p '' upperHalfPlane=actualToothDomain n p := by
  apply Set.Subset.antisymm (actualToothMap_image_subset_domain hn p)
  apply (actual_toothDomain_pathConnected n p).isConnected.isPreconnected.subset_of_closure_inter_subset
    (actualToothMap_open_image hn p Subset.rfl actual_upperHalfPlane_open)
  · obtain ⟨w,hw,hwpos⟩ := actualToothMap_image_has_high_point (n:=n) p
    exact ⟨w,actual_toothDomain_above p hwpos,hw⟩
  · exact actualToothMap_image_rel_closed hn p
end R552
