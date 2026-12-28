module
public import R552.ActualComparisonChannel
public import R552.ActualToothArcMonotone
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actualUniformChannel_at_zero {p : StrictExponent} (j : ℕ) :
    Tendsto (fun η => (actualUniformChannel p j η).im) (𝓝[>] 0) atBot := by
  let t := (j:ℝ)*(2*Real.pi)
  have hroot : periodicExp (t:ℂ)=1 := by
    have H := periodicExp_int_period (0:ℂ) (j:ℤ)
    rw [Int.cast_natCast,zero_add] at H
    simpa [t,periodicExp] using H
  have h := actual_uniformMap_endpoint_im_atBot p.2 hroot
  apply h.comp
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hc : Continuous (fun η : ℝ=>(t:ℂ)+(2*Real.pi*η:ℝ)*Complex.I) :=
      continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
    have H := hc.continuousAt (x:=0) |>.continuousWithinAt (s:=Ioi 0)
    change Tendsto (fun η : ℝ=>(t:ℂ)+(2*Real.pi*η:ℝ)*Complex.I) _ (𝓝 ((t:ℂ)+(2*Real.pi*(0:ℝ):ℝ)*Complex.I)) at H
    simpa [t] using H
  · filter_upwards [self_mem_nhdsWithin] with η hη
    change 0<((t:ℂ)+(2*Real.pi*η:ℝ)*Complex.I).im
    simp [Complex.add_im,Complex.mul_im,Real.pi_pos,show 0<η from hη]

theorem actualUniformChannel_atTop {p : StrictExponent} (j : ℕ) :
    Tendsto (fun η=>(actualUniformChannel p j η).im) atTop atTop := by
  obtain ⟨Y,K,hK⟩ := actual_uniformHeight_upper_control p.2
  apply tendsto_atTop.2
  intro b
  let T := max Y ((b+K)/uniformSlope (p:ℝ))
  filter_upwards [eventually_ge_atTop ((T+1)/(2*Real.pi))] with η hη
  have hη' := (div_le_iff₀ (by positivity : 0<2*Real.pi)).mp hη
  let u : ℂ := ((j:ℝ)*(2*Real.pi):ℝ)+(2*Real.pi*η:ℝ)*Complex.I
  have hu : u.im=2*Real.pi*η := by simp [u,Complex.add_im,Complex.mul_im]
  have hY : Y<u.im := by rw [hu]; unfold T at hη'; linarith [le_max_left Y ((b+K)/uniformSlope (p:ℝ))]
  have H := (abs_le.mp (hK u hY).2).1
  have hh : (b+K)/uniformSlope (p:ℝ)≤u.im := by rw [hu]; unfold T at hη'; linarith [le_max_right Y ((b+K)/uniformSlope (p:ℝ))]
  have HH := (div_le_iff₀ (uniformSlope_pos p.2)).mp hh
  change b≤(uniformToothMap (p:ℝ) u).im
  linarith

theorem actualComparisonChannel_atTop {n : ℕ} (hn : 0<n) (p : StrictExponent) {j : ℕ} (hj : 1≤j) (hj' : j≤n) :
    Tendsto (fun η=>(actualComparisonChannel n hn p j η).im) atTop atTop := by
  -- If the image has height tending +∞, the inverse height must do so:
  -- bounded inverse heights cannot attain arbitrarily high output.
  have hT := actualUniformChannel_atTop (p:=p) j
  -- Actual upper bound on map for bounded heights by compactness in a period.
  have hbnd : ∀ B>0, ∃ K : ℝ, ∀ w∈upperHalfPlane, 0≤w.re → w.re≤2*Real.pi → w.im≤B →
      (actualToothMap n p w).im≤K := by
    intro B hB
    by_contra! h
    choose w hw h0 h1 hy hbig using fun i : ℕ=>h (i:ℝ)
    have hbd (i : ℕ) : w i∈Metric.closedBall 0 (2*Real.pi+B) := by
      apply mem_closedBall_zero_iff.mpr
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by rw [abs_of_nonneg (h0 i),abs_of_pos (show 0<(w i).im from hw i)]; linarith [h1 i,hy i])
    obtain ⟨s,hs,φ,hφ,hlim⟩ := (isCompact_closedBall (0:ℂ) (2*Real.pi+B)).tendsto_subseq' (Frequently.of_forall hbd)
    have hTφ : Tendsto (fun i=>(actualToothMap n p (w (φ i))).im) atTop atTop :=
      tendsto_atTop_mono (fun i=>(hbig (φ i)).le) (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
    have hs0 : 0≤s.re := ge_of_tendsto ((Complex.continuous_re.tendsto s).comp hlim) (Eventually.of_forall fun i=>h0 (φ i))
    have hs1 : s.re≤2*Real.pi := le_of_tendsto ((Complex.continuous_re.tendsto s).comp hlim) (Eventually.of_forall fun i=>h1 (φ i))
    have hsi : 0≤s.im := ge_of_tendsto ((Complex.continuous_im.tendsto s).comp hlim) (Eventually.of_forall fun i=>(show 0<(w (φ i)).im from hw _).le)
    rcases hsi.eq_or_lt with H|H
    · have he : (s.re:ℂ)=s := Complex.ext rfl (by simpa using H)
      have hL : Tendsto (fun i=>w (φ i)) atTop (𝓝[upperHalfPlane] (s.re:ℂ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨he.symm ▸ hlim,Eventually.of_forall fun i=>hw (φ i)⟩
      by_cases hroot : periodicExp (s.re:ℂ)=1 ∨ periodicExp (s.re:ℂ)∈(extremalPolynomial n p).roots
      · have hBot := (actualToothMap_endpoint_im_atBot hn p hroot).comp hL
        exact hBot.not_tendsto disjoint_atBot_atTop hTφ
      · have h0' : 0<s.re := lt_of_le_of_ne hs0 (by intro h; apply hroot; left; rw [←h]; simp [periodicExp])
        have h1' : s.re<2*Real.pi := lt_of_le_of_ne hs1 (by intro h; apply hroot; left; rw [h]; simpa [periodicExp] using periodicExp_period (0:ℂ))
        have hg : toothGap n p s.re := ⟨h0',h1',fun H=>hroot (Or.inr ((Polynomial.mem_roots (extremalPolynomial_ne_zero n p)).mpr H))⟩
        have hh := (actualToothMap_boundary_limit p hg).comp hL
        exact (not_tendsto_nhds_of_tendsto_atTop hTφ _) (Complex.continuous_im.continuousAt.tendsto.comp hh)
    · have hh := (actualToothMap_derivative hn p H).continuousAt.tendsto.comp hlim
      exact (not_tendsto_nhds_of_tendsto_atTop hTφ _) (Complex.continuous_im.continuousAt.tendsto.comp hh)
  apply tendsto_atTop.2
  intro b
  obtain ⟨K,hK⟩ := hbnd (max 1 b) (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  filter_upwards [hT.eventually_gt_atTop K,eventually_gt_atTop (0:ℝ)] with η hη hpη
  by_contra! H
  have hU := actualComparisonChannel_upper hn p hj hj' hpη
  have hR := actualComparisonChannel_realRange hn p hj hj' hpη
  have hD := actualComparisonChannel_domain p hj hj' hpη
  have HB := hK _ hU hR.1.le hR.2.le (H.le.trans (le_max_right _ _))
  unfold actualComparisonChannel at HB
  rw [(actualToothInverse_right hn p hD).2] at HB
  linarith

end R552
