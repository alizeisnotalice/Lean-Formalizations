module
public import R552.ActualComparisonAsymptotic
public import R552.ActualComparisonChannelLimit
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

/-- Actual normalized upper constant, obtained from the true logarithmic map.
The sign is chosen so Φ(z).im = b·Im z − D + o(1). -/
def actualToothD (n : ℕ) (p : StrictExponent) : ℝ := -(actualToothCorrection n p 0).im

theorem actual_correction_uniform_height {F : ℂ→ℂ} (hF : ContinuousAt F 0) {eps : ℝ} (he : 0<eps) :
    ∃ Y>0,∀ z : ℂ,Y≤z.im → ‖F (periodicExp z)-F 0‖<eps := by
  obtain ⟨delta,hd,hD⟩ := Metric.continuousAt_iff.mp hF eps he
  let Y := max 1 (-Real.log delta+1)
  have hY : 0<Y := (by norm_num : 0<(1:ℝ)).trans_le (le_max_left _ _)
  refine ⟨Y,hY,?_⟩
  intro z hz
  have hR : -z.im<Real.log delta := by unfold Y at hz; linarith [le_max_right (1:ℝ) (-Real.log delta+1)]
  have hw : ‖periodicExp z‖<delta := by
    rw [actual_periodicExp_norm,←Real.exp_log hd]
    exact Real.exp_lt_exp.mpr hR
  have H := hD (show dist (periodicExp z) 0<delta by simpa [dist_eq_norm] using hw)
  simpa only [dist_eq_norm] using H

theorem actualToothMap_height_uniform {n : ℕ} (p : StrictExponent) {eps : ℝ} (he : 0<eps) :
    ∃ Y>0,∀ z : ℂ,Y≤z.im → |(actualToothMap n p z).im-toothSlope n p*z.im+actualToothD n p|<eps := by
  obtain ⟨Y,hY,H⟩ := actual_correction_uniform_height (actualToothCorrection_continuousAt_zero (n:=n) p) he
  refine ⟨Y,hY,?_⟩
  intro z hz
  have H' := (Complex.abs_im_le_norm (actualToothCorrection n p (periodicExp z)-actualToothCorrection n p 0)).trans_lt (H z hz)
  rw [actualToothMap_eq_correction]
  unfold actualToothD
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.sub_im] at H' ⊢
  convert H' using 1 <;> ring

theorem uniformToothMap_height_uniform {q : ℝ} (hq : 1<q) {eps : ℝ} (he : 0<eps) :
    ∃ Y>0,∀ z : ℂ,Y≤z.im → |(uniformToothMap q z).im-uniformSlope q*z.im+uniformD q|<eps := by
  obtain ⟨Y,hY,H⟩ := actual_correction_uniform_height (uniformToothCorrection_continuousAt_zero hq) he
  refine ⟨Y,hY,?_⟩
  intro z hz
  have H' := (Complex.abs_im_le_norm (uniformToothCorrection q (periodicExp z)-uniformToothCorrection q 0)).trans_lt (H z hz)
  rw [uniformToothCorrection_zero hq] at H'
  rw [uniformToothMap_eq_correction]
  simp only [Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,Complex.I_re,zero_mul,one_mul,mul_zero,add_zero,zero_add,zero_sub] at H' ⊢
  convert H' using 1 <;> ring

theorem actualToothMap_height_bounded {n : ℕ} (hn : 0<n) (p : StrictExponent) (B : ℝ) (hB : 0<B) :
  ∃ K : ℝ, ∀ w∈upperHalfPlane, 0≤w.re → w.re≤2*Real.pi → w.im≤B →
      (actualToothMap n p w).im≤K := by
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

theorem uniformToothMap_height_bounded {q : ℝ} (hq : 1<q) (A B : ℝ) :
  ∃ K : ℝ, ∀ w∈upperHalfPlane, |w.re|≤A → w.im≤B → (uniformToothMap q w).im≤K := by
    by_contra! h
    choose w hw h0 hy hbig using fun i : ℕ=>h (i:ℝ)
    have hbd (i : ℕ) : w i∈Metric.closedBall 0 (A+B) := by
      apply mem_closedBall_zero_iff.mpr
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by rw [abs_of_pos (show 0<(w i).im from hw i)]; linarith [h0 i,hy i])
    obtain ⟨z,hz,φ,hφ,hlim⟩ := (isCompact_closedBall (0:ℂ) (A+B)).tendsto_subseq' (Frequently.of_forall hbd)
    have hTφ : Tendsto (fun i=>(uniformToothMap q (w (φ i))).im) atTop atTop :=
      tendsto_atTop_mono (fun i=>(hbig (φ i)).le) (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
    have hsi : 0≤z.im := ge_of_tendsto ((Complex.continuous_im.tendsto z).comp hlim) (Eventually.of_forall fun i=>(show 0<(w (φ i)).im from hw _).le)
    rcases hsi.eq_or_lt with H|H
    · have hP : 0<2*Real.pi := by positivity
      let t := toIcoMod hP 0 z.re
      let k := toIcoDiv hP 0 z.re
      have ht : t∈Ico 0 (2*Real.pi) := by simpa [t] using toIcoMod_mem_Ico hP 0 z.re
      have he : t+(k:ℝ)*(2*Real.pi)=z.re := by
        simpa [t,k,zsmul_eq_mul] using toIcoMod_add_toIcoDiv_zsmul hP 0 z.re
      let X (i : ℕ) := w (φ i)-((k:ℝ)*(2*Real.pi):ℝ)
      have hX (i : ℕ) : X i∈upperHalfPlane := by
        change 0<(w (φ i)-((k:ℝ)*(2*Real.pi):ℝ)).im
        have hi : 0<(w (φ i)).im := hw _
        simpa [Complex.sub_im] using hi
      have hXL : Tendsto X atTop (𝓝 (t:ℂ)) := by
        have HH := hlim.sub_const (((k:ℝ)*(2*Real.pi):ℝ):ℂ)
        have hZ : z-(((k:ℝ)*(2*Real.pi):ℝ):ℂ)=(t:ℂ) := by
          apply Complex.ext
          · simp [Complex.sub_re]; linarith
          · simp [Complex.sub_im,H.symm]
        rw [hZ] at HH; exact HH
      have hXL' : Tendsto X atTop (𝓝[upperHalfPlane] (t:ℂ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hXL,Eventually.of_forall hX⟩
      have hW : Tendsto (fun i=>(uniformToothMap q (X i)).im) atTop atTop := by
        apply hTφ.congr'
        filter_upwards with i
        have H := actual_uniformMap_int_period q (X i) k
        dsimp [X] at H
        rw [sub_add_cancel] at H
        have HH := congrArg Complex.im H
        simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using HH
      by_cases hroot : periodicExp (t:ℂ)=1
      · have hb := (actual_uniformMap_endpoint_im_atBot hq hroot).comp hXL'
        exact hb.not_tendsto disjoint_atBot_atTop hW
      · have ht0 : 0<t := by
          by_contra! h
          have he : t=0 := le_antisymm h ht.1
          exact hroot (by rw [he]; simp [periodicExp])
        have hLim := (actual_uniformMap_boundary_limit hq ⟨ht0,ht.2⟩).comp hXL'
        exact (not_tendsto_nhds_of_tendsto_atTop hW _) (Complex.continuous_im.continuousAt.tendsto.comp hLim)
    · have hh := (uniformToothMap_derivative hq H).continuousAt.tendsto.comp hlim
      exact (not_tendsto_nhds_of_tendsto_atTop hTφ _) (Complex.continuous_im.continuousAt.tendsto.comp hh)

end R552
