module

public import R411.HilbertMaxL2
public import R411.MainTheorems

/-! ## R411.HilbertPVAllL2 -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000

lemma actualHilbertMaxTrunc_finite_ae {n : ℕ} (v : DVec n) (hv : v≠0) (u : ActualL2 n) :
    ∀ᵐ x : DVec n ∂volume, actualHilbertMaxTrunc v u x<⊤ := by
  have hM := actualHilbertMaxTrunc_aemeasurable v hv (Lp.stronglyMeasurable u).measurable (Lp.memLp u)
  have hF := (actualHilbertMaxTrunc_square_bound v hv u).trans_lt
    (ENNReal.mul_lt_top (by norm_num) (by rw [← eLpNorm_two_square_eq, ← raw_two_eq (Lp.aestronglyMeasurable u)]; exact ENNReal.pow_lt_top (Lp.eLpNorm_lt_top u)))
  filter_upwards [ae_lt_top' (hM.pow_const 2) hF.ne] with x hx
  by_contra h
  rw [not_lt,top_le_iff] at h
  simp [h] at hx

lemma actualHilbertMaxTrunc_real_eLpNorm_bound {n : ℕ} (v : DVec n) (hv : v≠0) (u : ActualL2 n) :
    eLpNorm (fun x=>(actualHilbertMaxTrunc v u x).toReal) 2 volume ≤405*eLpNorm u 2 volume := by
  have HE : (eLpNorm (fun x=>(actualHilbertMaxTrunc v u x).toReal) 2 volume)^2 =
      ∫⁻ x,(actualHilbertMaxTrunc v u x)^2 := by
    have hm : AEStronglyMeasurable (fun x : DVec n => (actualHilbertMaxTrunc v u x).toReal) volume :=
      (ENNReal.measurable_toReal.comp_aemeasurable (actualHilbertMaxTrunc_aemeasurable v hv (Lp.stronglyMeasurable u).measurable (Lp.memLp u))).aestronglyMeasurable
    rw [raw_two_eq hm,eLpNorm']
    norm_num [ENNReal.rpow_ofNat]
    rw [← ENNReal.rpow_ofNat,← ENNReal.rpow_mul]
    norm_num
    apply lintegral_congr_ae
    filter_upwards [actualHilbertMaxTrunc_finite_ae v hv u] with x hx
    rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hx.ne]
  have H : (eLpNorm (fun x=>(actualHilbertMaxTrunc v u x).toReal) 2 volume)^2 ≤
      (405*eLpNorm u 2 volume)^2 := by
    rw [HE,mul_pow,raw_two_eq (Lp.aestronglyMeasurable u),eLpNorm_two_square_eq]
    exact (actualHilbertMaxTrunc_square_bound v hv u).trans (mul_le_mul_left (by norm_num) _)
  have Hhalf (a : ℝ≥0∞) : (a^2)^(1/2:ℝ)=a := by
    rw [← ENNReal.rpow_natCast a 2,← ENNReal.rpow_mul]
    norm_num
  simpa only [Hhalf] using! ENNReal.rpow_le_rpow H (show 0≤(1/2:ℝ) by norm_num)

lemma actualHilbertMaxTrunc_real_memLp {n : ℕ} (v : DVec n) (hv : v≠0) (u : ActualL2 n) :
    MemLp (fun x=>(actualHilbertMaxTrunc v u x).toReal) 2 volume :=
  (memLp_iff_eLpNorm_of_pos (by norm_num : (0:ℝ≥0∞) < 2)).mpr <|

   (actualHilbertMaxTrunc_real_eLpNorm_bound v hv u).trans_lt
      (ENNReal.mul_lt_top (by norm_num) (Lp.eLpNorm_lt_top u))

def HmaxRealLp {n : ℕ} (v : DVec n) (hv : v≠0) (u : ActualL2 n) :
    Lp ℝ 2 (volume : Measure (DVec n)) :=
  (actualHilbertMaxTrunc_real_memLp v hv u).toLp (fun x=>(actualHilbertMaxTrunc v u x).toReal)

lemma HmaxRealLp_norm {n : ℕ} (v : DVec n) (hv : v≠0) (u : ActualL2 n) :
    ‖HmaxRealLp v hv u‖≤405*‖u‖ := by
  rw [HmaxRealLp,Lp.norm_toLp,Lp.norm_def]
  have H := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (Lp.eLpNorm_lt_top u).ne)
    (actualHilbertMaxTrunc_real_eLpNorm_bound v hv u)
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat] using! H

lemma actualHilbertTrunc_sub_fiber {n : ℕ} (v : DVec n) (r : ℝ) (hr : 0<r)
    {f g : DInput n} (x : DVec n)
    (hf : MemLp (fun t : ℝ=>f (x-t•v)) 2 volume)
    (hg : MemLp (fun t : ℝ=>g (x-t•v)) 2 volume) :
    actualHilbertTrunc v r (fun y=>f y-g y) x =
      actualHilbertTrunc v r f x-actualHilbertTrunc v r g x := by
  simp_rw [actualHilbertTrunc_eq_conv,actualLineConv,mul_sub]
  exact integral_sub ((sharpTailKernel_memLp r hr).integrable_mul hf)
    ((sharpTailKernel_memLp r hr).integrable_mul hg)

lemma actualHilbertTrunc_all_congr_ae {n : ℕ} (v : DVec n) {f g : DInput n}
    (hf : Measurable f) (hg : Measurable g) (he : f=ᵐ[volume]g) :
    ∀ᵐ x : DVec n ∂volume, ∀ r : ℝ, actualHilbertTrunc v r f x=actualHilbertTrunc v r g x := by
  filter_upwards [ae_line_congr v hf hg he] with x hx
  intro r
  simp_rw [actualHilbertTrunc_eq_conv,actualLineConv]
  apply integral_congr_ae
  filter_upwards [hx] with t ht
  rw [ht]

lemma actualHilbertTrunc_sub_Lp_ae {n : ℕ} (v : DVec n) (hv : v≠0)
    (u w : ActualL2 n) :
    ∀ᵐ x : DVec n ∂volume, ∀ r : ℝ, 0<r →
    actualHilbertTrunc v r ((u-w:ActualL2 n) : DVec n→ℂ) x=actualHilbertTrunc v r u x-actualHilbertTrunc v r w x := by
  have hu : Measurable (u : DVec n→ℂ) := (Lp.stronglyMeasurable u).measurable
  have hw : Measurable (w : DVec n→ℂ) := (Lp.stronglyMeasurable w).measurable
  have H := actualHilbertTrunc_all_congr_ae v (Lp.stronglyMeasurable (u-w)).measurable
    (hu.sub hw) (Lp.coeFn_sub u w)
  filter_upwards [H,lineFiber_memLp_ae v hv hu (Lp.memLp u),lineFiber_memLp_ae v hv hw (Lp.memLp w)]
    with x hx hu' hw'
  intro r hr
  rw [hx r]
  exact actualHilbertTrunc_sub_fiber v r hr x hu' hw'

lemma actualHilbertPV_pointwise_from_approx {n : ℕ} (v : DVec n) (hv : v≠0)
    (u : ActualL2 n) (G : ℕ→𝓢(DVec n,ℂ)) (x : DVec n)
    (hAx : Tendsto (fun j=>(actualHilbertMaxTrunc v (((u-schwartzEmbed n (G j)):ActualL2 n) : DVec n→ℂ) x).toReal) atTop (nhds 0))
    (hBx : Tendsto (fun j=>actualFourierMultiplier (actualHilbertSymbol v) (schwartzEmbed n (G j)) x) atTop
      (nhds (actualFourierMultiplier (actualHilbertSymbol v) u x)))
    (hDx : ∀ j, actualHilbertMaxTrunc v (((u-schwartzEmbed n (G j)):ActualL2 n) : DVec n→ℂ) x<⊤)
    (hEx : ∀ j r, 0<r → actualHilbertTrunc v r (((u-schwartzEmbed n (G j)):ActualL2 n) : DVec n→ℂ) x=
      actualHilbertTrunc v r u x-actualHilbertTrunc v r (schwartzEmbed n (G j)) x)
    (hFx : ∀ j r, actualHilbertTrunc v r (schwartzEmbed n (G j)) x=actualHilbertTrunc v r (G j) x)
    (hIx : ∀ j, actualHilbertPV v (G j) x=actualFourierMultiplier (actualHilbertSymbol v) (schwartzEmbed n (G j)) x) :
    HasActualHilbertPV v u x (actualFourierMultiplier (actualHilbertSymbol v) u x) := by
  let H := actualFourierMultiplier (actualHilbertSymbol v)
  let g (j : ℕ) := schwartzEmbed n (G j)
  rw [HasActualHilbertPV,Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have h1 := (Metric.tendsto_atTop.mp hAx) (ε/3) (by positivity)
  have h2 := (Metric.tendsto_atTop.mp hBx) (ε/3) (by positivity)
  obtain ⟨N,hN⟩ := h1
  obtain ⟨M,hM⟩ := h2
  let j := max N M
  have H0 := hN (max N M) (le_max_left _ _)
  have H1 := hM (max N M) (le_max_right _ _)
  change dist (actualHilbertMaxTrunc v ((u-g j:ActualL2 n) : DVec n→ℂ) x).toReal 0 < ε/3 at H0
  change dist (H (g j) x) (H u x)< ε/3 at H1
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg] at H0
  have hsmall : ∀ r : ℝ, 0<r→ dist (actualHilbertTrunc v r u x) (actualHilbertTrunc v r (G j) x)<ε/3 := by
    intro r hr
    have HB := le_iSup (fun R : {R : ℝ //0<R}=>‖actualHilbertTrunc v R.val ((u-g j:ActualL2 n) : DVec n→ℂ) x‖ₑ) ⟨r,hr⟩
    change ‖actualHilbertTrunc v r ((u-g j:ActualL2 n) : DVec n→ℂ) x‖ₑ≤actualHilbertMaxTrunc v ((u-g j:ActualL2 n) : DVec n→ℂ) x at HB
    have Hreal := ENNReal.toReal_mono (hDx j).ne HB
    rw [hEx j r hr, hFx j r,← ofReal_norm,ENNReal.toReal_ofReal (norm_nonneg _)] at Hreal
    rw [dist_eq_norm]
    exact Hreal.trans_lt H0
  have hPV := schwartz_actualHilbertPV_exists v hv (G j) x
  rw [← schwartz_actualHilbertPV_eq v hv (G j) x,hIx j] at hPV
  obtain ⟨δ,hδ,hδb⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hPV) (ε/3) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro r hr hd
  have HT := hsmall r hr
  have HU := hδb hr hd
  have HV := dist_triangle (actualHilbertTrunc v r u x) (actualHilbertTrunc v r (G j) x) (H u x)
  have HW := dist_triangle (actualHilbertTrunc v r (G j) x) (H (g j) x) (H u x)
  linarith

set_option maxHeartbeats 900000 in
/-- Common subsequence for the actual maximal error and Fourier-multiplier approximation. -/
lemma joint_schwartz_approximation_ae {n : ℕ} (v : DVec n) (hv : v≠0)
    (u : ActualL2 n) :
    ∃ G : ℕ→𝓢(DVec n,ℂ), ∀ᵐ x : DVec n ∂volume,
      Tendsto (fun j=>(actualHilbertMaxTrunc v ((u-schwartzEmbed n (G j):ActualL2 n):DVec n→ℂ) x).toReal) atTop (nhds 0) ∧
      Tendsto (fun j=>actualFourierMultiplier (actualHilbertSymbol v) (schwartzEmbed n (G j)) x) atTop
        (nhds (actualFourierMultiplier (actualHilbertSymbol v) u x)) := by
  let H : ActualL2 n→ActualL2 n := actualFourierMultiplier (actualHilbertSymbol v)
  obtain ⟨G,hG⟩ : ∃ G : ℕ→𝓢(DVec n,ℂ), ∀ j, dist u (schwartzEmbed n (G j))<abelDelta j := by
    have h : ∀ j : ℕ, ∃ f : 𝓢(DVec n,ℂ), dist u (schwartzEmbed n f)<abelDelta j := by
      intro j
      exact (Metric.denseRange_iff.mp (actualSchwartz_dense (n:=n))) u (abelDelta j) (abelDelta_pos j)
    choose G hG using h
    exact ⟨G,hG⟩
  let g (j : ℕ) : ActualL2 n := schwartzEmbed n (G j)
  let a (j : ℕ) : Lp ℝ 2 (volume : Measure (DVec n)) := HmaxRealLp v hv (u-g j)
  have hg : Tendsto g atTop (nhds u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun j=>norm_nonneg _) (fun j=>by
      have H := (hG j).le
      rw [dist_eq_norm,norm_sub_rev] at H
      exact H) abelDelta_tendsto
  have ha : Tendsto a atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    apply squeeze_zero (fun j=>norm_nonneg _) (fun j=> show ‖a j‖≤405*abelDelta j from
      (HmaxRealLp_norm v hv (u-g j)).trans (mul_le_mul_of_nonneg_left (by
        have H := (hG j).le
        rw [dist_eq_norm] at H
        exact H) (by norm_num)))
    simpa only [mul_zero] using! abelDelta_tendsto.const_mul 405
  have hHC : Tendsto H (nhds u) (nhds (H u)) :=
    (actualFourierMultiplier_continuous (actualHilbertSymbol v)).tendsto u
  have hH : Tendsto (fun j=>H (g j)) atTop (nhds (H u)) := hHC.comp hg
  obtain ⟨ns,hns,hA⟩ := (tendstoInMeasure_of_tendsto_Lp ha).exists_seq_tendsto_ae
  have hH' : Tendsto (fun j=>H (g (ns j))) atTop (nhds (H u)) := hH.comp hns.tendsto_atTop
  obtain ⟨ms,hms,hB⟩ := (tendstoInMeasure_of_tendsto_Lp hH').exists_seq_tendsto_ae
  have hA' : ∀ᵐ x : DVec n ∂volume, Tendsto (fun j=>a (ns (ms j)) x) atTop (nhds 0) := by
    filter_upwards [hA,Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=(volume:Measure (DVec n)))] with x hx hz
    have H := hx.comp hms.tendsto_atTop
    simpa only [Function.comp_apply,hz] using! H
  have hC : ∀ᵐ x : DVec n ∂volume, ∀ j : ℕ,
      a j x=(actualHilbertMaxTrunc v ((u-g j:ActualL2 n) : DVec n→ℂ) x).toReal :=
    ae_all_iff.mpr (fun j=>(actualHilbertMaxTrunc_real_memLp v hv (u-g j)).coeFn_toLp)
  refine ⟨fun j=>G (ns (ms j)),?_⟩
  filter_upwards [hA',hB,hC] with x hx hy hz
  exact ⟨hx.congr (fun j=>hz (ns (ms j))),hy⟩

/-- True sharp all-real-radius principal-value convergence on every L²
input, with limit the actual completed sign Fourier multiplier. The proof
uses the proven all-radius maximal bound and genuine Schwartz density. -/
theorem actualHilbertPV_exists_all_L2 {n : ℕ} (v : DVec n) (hv : v≠0)
    (u : ActualL2 n) :
    ∀ᵐ x : DVec n ∂volume,
      HasActualHilbertPV v u x (actualFourierMultiplier (actualHilbertSymbol v) u x) := by
  obtain ⟨G,hG⟩ := joint_schwartz_approximation_ae v hv u
  let H : ActualL2 n→ActualL2 n := actualFourierMultiplier (actualHilbertSymbol v)
  let g (j : ℕ) : ActualL2 n := schwartzEmbed n (G j)
  have hD : ∀ᵐ x : DVec n ∂volume, ∀ j : ℕ, actualHilbertMaxTrunc v ((u-g j:ActualL2 n) : DVec n→ℂ) x<⊤ :=
    ae_all_iff.mpr (fun j=>actualHilbertMaxTrunc_finite_ae v hv (u-g j))
  have hE : ∀ᵐ x : DVec n ∂volume, ∀ j : ℕ, ∀ r : ℝ, 0<r →
    actualHilbertTrunc v r ((u-g j:ActualL2 n) : DVec n→ℂ) x=actualHilbertTrunc v r u x-actualHilbertTrunc v r (g j) x :=
    ae_all_iff.mpr (fun j=>actualHilbertTrunc_sub_Lp_ae v hv u (g j))
  have hF : ∀ᵐ x : DVec n ∂volume, ∀ j : ℕ, ∀ r : ℝ,
    actualHilbertTrunc v r (g j) x=actualHilbertTrunc v r (G j) x :=
    ae_all_iff.mpr (fun j => actualHilbertTrunc_all_congr_ae v (Lp.stronglyMeasurable (g j)).measurable
      (G j).continuous.measurable ((G j).coeFn_toLp (p := 2) (by norm_num) volume))
  have hI : ∀ᵐ x : DVec n ∂volume, ∀ j : ℕ, actualHilbertPV v (G j) x=H (g j) x :=
    ae_all_iff.mpr (fun j => actualHilbertPV_eq_sign_multiplier_schwartz v hv (G j))
  filter_upwards [hG,hD,hE,hF,hI] with x hx hDx hEx hFx hIx
  exact actualHilbertPV_pointwise_from_approx v hv u G x hx.1 hx.2 hDx hEx hFx hIx

/-- For every actual L² input the original PV value equals the completed
sign multiplier, including the original all-real radii limit semantics. -/
theorem actualHilbertPV_eq_sign_multiplier_all_L2 {n : ℕ} (v : DVec n) (hv : v≠0) (u : ActualL2 n) :
    actualHilbertPV v u=ᵐ[volume](actualFourierMultiplier (actualHilbertSymbol v) u : DVec n→ℂ) := by
  filter_upwards [actualHilbertPV_exists_all_L2 v hv u] with x hx
  unfold actualHilbertPV
  let z := actualFourierMultiplier (actualHilbertSymbol v) u x
  have H : ∃ h, HasActualHilbertPV v u x h := ⟨z,hx⟩
  rw [dif_pos H]
  exact tendsto_nhds_unique (Classical.choose_spec H) hx

theorem actualHilbertPV_exists_measurable_L2 {n : ℕ} (v : DVec n) (hv : v≠0)
    {f : DInput n} (hf : Measurable f) (hL : MemLp f 2 volume) :
    ∀ᵐ x : DVec n ∂volume,
      HasActualHilbertPV v f x (actualFourierMultiplier (actualHilbertSymbol v) (hL.toLp f) x) := by
  let u := hL.toLp f
  filter_upwards [actualHilbertTrunc_all_congr_ae v (Lp.stronglyMeasurable u).measurable hf hL.coeFn_toLp,
    actualHilbertPV_exists_all_L2 v hv u] with x hx hPV
  unfold HasActualHilbertPV at *
  exact hPV.congr (fun r=>hx r)

theorem actualHilbertPV_eq_sign_multiplier_measurable_L2 {n : ℕ} (v : DVec n) (hv : v≠0)
    {f : DInput n} (hf : Measurable f) (hL : MemLp f 2 volume) :
    actualHilbertPV v f=ᵐ[volume](actualFourierMultiplier (actualHilbertSymbol v) (hL.toLp f) : DVec n→ℂ) := by
  filter_upwards [actualHilbertPV_exists_measurable_L2 v hv hf hL] with x hx
  unfold actualHilbertPV
  let z := actualFourierMultiplier (actualHilbertSymbol v) (hL.toLp f) x
  have H : ∃ h, HasActualHilbertPV v f x h := ⟨z,hx⟩
  rw [dif_pos H]
  exact tendsto_nhds_unique (Classical.choose_spec H) hx

theorem actualHilbertPV_measurable_L2_bound {n : ℕ} (v : DVec n) (hv : v≠0)
    {f : DInput n} (hf : Measurable f) (hL : MemLp f 2 volume) :
    ∃ hPV : MemLp (actualHilbertPV v f) 2 volume,
      ‖hPV.toLp (actualHilbertPV v f)‖≤‖hL.toLp f‖ := by
  let H := actualFourierMultiplier (actualHilbertSymbol v) (hL.toLp f)
  have he := actualHilbertPV_eq_sign_multiplier_measurable_L2 v hv hf hL
  let hPV : MemLp (actualHilbertPV v f) 2 volume := (Lp.memLp H).ae_eq he.symm
  refine ⟨hPV,?_⟩
  have HE : hPV.toLp (actualHilbertPV v f)=H := by
    apply Lp.ext
    exact hPV.coeFn_toLp.trans he
  rw [HE]
  exact (actualFourierMultiplier_norm_le (actualHilbertSymbol v) (hL.toLp f)).trans_eq (one_mul _)

theorem actualHilbertMaxTrunc_measurable_L2_square_bound {n : ℕ} (v : DVec n) (hv : v≠0)
    {f : DInput n} (hf : Measurable f) (hL : MemLp f 2 volume) :
    (∫⁻ x,(actualHilbertMaxTrunc v f x)^2)≤163840*(∫⁻ x,‖f x‖ₑ^2) := by
  let u := hL.toLp f
  have HE : actualHilbertMaxTrunc v u=ᵐ[volume]actualHilbertMaxTrunc v f := by
    filter_upwards [actualHilbertTrunc_all_congr_ae v (Lp.stronglyMeasurable u).measurable hf hL.coeFn_toLp] with x hx
    unfold actualHilbertMaxTrunc
    simp_rw [hx]
  have H1 : (∫⁻ x,(actualHilbertMaxTrunc v f x)^2)=∫⁻ x,(actualHilbertMaxTrunc v u x)^2 := by
    apply lintegral_congr_ae
    filter_upwards [HE] with x hx
    rw [hx]
  have H2 : (∫⁻ x,‖f x‖ₑ^2)=∫⁻ x,‖u x‖ₑ^2 := by
    apply lintegral_congr_ae
    filter_upwards [hL.coeFn_toLp] with x hx
    rw [hx]
  rw [H1,H2]
  exact actualHilbertMaxTrunc_square_bound v hv u

end
end R411

end

/-! ## R411.ActualLevelReceiver -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2000000

lemma actualFourierProjection_inter {n : ℕ} (s t : Set (DVec n))
    (hs : MeasurableSet s) (ht : MeasurableSet t) (u : ActualL2 n) :
    actualFourierProjection s hs (actualFourierProjection t ht u)=actualFourierProjection (s∩t) (hs.inter ht) u := by
  apply (actualFourierL2 n).injective
  apply Lp.ext
  filter_upwards [actualFourierProjection_freq_ae s hs (actualFourierProjection t ht u),
    actualFourierProjection_freq_ae t ht u,actualFourierProjection_freq_ae (s∩t) (hs.inter ht) u] with ξ h1 h2 h3
  rw [h1,h3]
  by_cases hS : ξ∈s <;> by_cases hT : ξ∈t <;> simp [Set.indicator_apply,hS,hT,h2]

lemma actualFourierProjection_univ {n : ℕ} (u : ActualL2 n) :
    actualFourierProjection univ MeasurableSet.univ u=u := by
  apply (actualFourierL2 n).injective
  apply Lp.ext
  filter_upwards [actualFourierProjection_freq_ae univ MeasurableSet.univ u] with ξ hx
  simpa using! hx

lemma actualProjection_sub_inter {n : ℕ} (s t : Set (DVec n))
    (hs : MeasurableSet s) (ht : MeasurableSet t) (u : ActualL2 n) :
    actualFourierProjection s hs u-actualFourierProjection (t∩s) (ht.inter hs) u=
      actualFourierProjection (s\t) (hs.diff ht) u := by
  apply (actualFourierL2 n).injective
  rw [map_sub]
  apply Lp.ext
  filter_upwards [actualFourierProjection_freq_ae s hs u,
    actualFourierProjection_freq_ae (t∩s) (ht.inter hs) u,
    actualFourierProjection_freq_ae (s\t) (hs.diff ht) u,
    Lp.coeFn_sub (actualFourierL2 n (actualFourierProjection s hs u))
      (actualFourierL2 n (actualFourierProjection (t∩s) (ht.inter hs) u))] with ξ h1 h2 h3 h4
  rw [h4,Pi.sub_apply,h1,h2,h3]
  by_cases hS : ξ∈s <;> by_cases hT : ξ∈t <;> simp [Set.indicator_apply,hS,hT]

lemma actualFourierProjection_energy {n : ℕ} (s : Set (DVec n)) (hs : MeasurableSet s)
    (u : ActualL2 n) :
    ENNReal.ofReal (‖actualFourierProjection s hs u‖^2)=
      spectralMass volume (fun ξ=>actualFourierL2 n u ξ) s := by
  rw [← (actualFourierL2 n).norm_map,actualL2_norm_sq_energy]
  rw [← spectralMass_indicator volume _ hs]
  apply lintegral_congr_ae
  filter_upwards [actualFourierProjection_freq_ae s hs u] with ξ h
  rw [h]

/-- Genuine edge energy for arbitrary ancestor masks on all levels; only
the current parent level's overlap is charged. The prefix support is not
required to be nested with any future child mask. -/
theorem actual_prefix_edge_energy {n : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    (P S : I→Set (DVec n)) (hP : ∀ i,MeasurableSet (P i)) (hS : ∀ i,MeasurableSet (S i))
    (hSP : ∀ i,S i⊆P i) (Q : J→Set (DVec n)) (hQ : ∀ j,MeasurableSet (Q j))
    (par : J→I) (L b : ℕ)
    (hcross : ∀ ξ,(Finset.univ.filter fun i=>ξ∈P i).card≤L)
    (hbranch : ∀ i,(Finset.univ.filter fun j=>par j=i).card≤b)
    (u : ActualL2 n) :
    (∑ j : J, ‖actualFourierProjection (S (par j)\Q j) ((hS _).diff (hQ j)) u‖^2)
      ≤ (b*L:ℕ)*‖u‖^2 := by
  classical
  let f := fun ξ=>actualFourierL2 n u ξ
  let M (i : I) := spectralMass volume f (P i)
  have hE (j : J) : ENNReal.ofReal (‖actualFourierProjection (S (par j)\Q j) ((hS _).diff (hQ j)) u‖^2)
      ≤ M (par j) := by
    rw [actualFourierProjection_energy]
    exact lintegral_mono_set (Set.diff_subset.trans (hSP (par j)))
  have hF : (∑ j : J, M (par j)) = ∑ i : I, ((Finset.univ.filter fun j=>par j=i).card:ℝ≥0∞)*M i := by
    rw [← Finset.sum_fiberwise Finset.univ par (fun j=>M (par j))]
    apply Finset.sum_congr rfl
    intro i hi
    calc
      _ = ∑ j ∈ Finset.univ with par j=i,M i := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [(Finset.mem_filter.mp hj).2]
      _ = _ := by simp [nsmul_eq_mul]
  have hmass : (∑ i : I,M i)≤ (L:ℝ≥0∞)*(∫⁻ ξ,‖f ξ‖ₑ^2) :=
    spectralMass_sum_le volume (Lp.memLp (actualFourierL2 n u)).aestronglyMeasurable.aemeasurable P hP L hcross
  have HH : (∑ j : J, ENNReal.ofReal (‖actualFourierProjection (S (par j)\Q j) ((hS _).diff (hQ j)) u‖^2))
      ≤ ((b*L:ℕ):ℝ≥0∞)*ENNReal.ofReal (‖u‖^2) := by
    rw [← (actualFourierL2 n).norm_map u,actualL2_norm_sq_energy]
    calc
      _ ≤ ∑ j : J,M (par j) := Finset.sum_le_sum (fun j _=>hE j)
      _ = _ := hF
      _ ≤ ∑ i : I,(b:ℝ≥0∞)*M i := Finset.sum_le_sum (fun i _=>mul_le_mul_left (by exact_mod_cast hbranch i) _)
      _ = (b:ℝ≥0∞)*∑ i : I,M i := (Finset.mul_sum _ _ _).symm
      _ ≤ (b:ℝ≥0∞)*((L:ℝ≥0∞)*∫⁻ ξ,‖f ξ‖ₑ^2) := mul_le_mul_right hmass _
      _ = _ := by rw [← mul_assoc,Nat.cast_mul]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _=> sq_nonneg _),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at HH
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp HH

end
end R411

end

/-! ## R411.LevelSquareEnvelope -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1500000

abbrev ActualRealL2 (n : ℕ) := Lp ℝ 2 (volume:Measure (DVec n))

lemma Lp_finset_sum_apply_ae {n : ℕ} {E ι : Type*} [NormedAddCommGroup E]
    (S : Finset ι) (g : ι→Lp E 2 (volume:Measure (DVec n))) :
    (⇑(∑ i ∈ S,g i) : DVec n→E)=ᵐ[volume] fun x=>∑ i ∈ S,g i x := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero E 2 volume
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (g i) (∑ j∈S,g j),ih] with x h1 h2
    rw [h1,Pi.add_apply,h2,Finset.sum_insert hi]

lemma actualRealL2_norm_sq_integral {n : ℕ} (u : ActualRealL2 n) :
    ‖u‖^2=∫ x,‖u x‖^2 := by
  have H := real_inner_self_eq_norm_sq u
  rw [L2.inner_def] at H
  simp_rw [real_inner_self_eq_norm_sq] at H
  exact H.symm

def levelSquareEnvelope {n : ℕ} {I : Type*} [Fintype I]
    (g : I→ActualL2 n) (x : DVec n) : ℝ := Real.sqrt (∑ i : I,‖g i x‖^2)

lemma levelSquareEnvelope_nonneg {n : ℕ} {I : Type*} [Fintype I] (g : I→ActualL2 n) (x : DVec n) :
    0≤levelSquareEnvelope g x := Real.sqrt_nonneg _

lemma levelSquareEnvelope_memLp {n : ℕ} {I : Type*} [Fintype I] (g : I→ActualL2 n) :
    MemLp (levelSquareEnvelope g) 2 volume := by
  have hM : Measurable (levelSquareEnvelope g) :=
    Real.continuous_sqrt.measurable.comp (Finset.univ.measurable_sum (fun i _=>(Lp.stronglyMeasurable (g i)).measurable.norm.pow_const 2))
  rw [memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable]
  have H : (fun x=>‖levelSquareEnvelope g x‖^2)=fun x=>∑ i : I,‖g i x‖^2 := by
    funext x
    rw [Real.norm_eq_abs,sq_abs,levelSquareEnvelope,Real.sq_sqrt (Finset.sum_nonneg (fun _ _=> sq_nonneg _))]
  rw [H]
  exact integrable_finsetSum _ (fun i _=>(memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (g i))).mp (Lp.memLp (g i)))

def levelSquareEnvelopeLp {n : ℕ} {I : Type*} [Fintype I] (g : I→ActualL2 n) : ActualRealL2 n :=
  (levelSquareEnvelope_memLp g).toLp (levelSquareEnvelope g)

lemma levelSquareEnvelopeLp_ae {n : ℕ} {I : Type*} [Fintype I] (g : I→ActualL2 n) :
    (levelSquareEnvelopeLp g : DVec n→ℝ)=ᵐ[volume]levelSquareEnvelope g :=
  (levelSquareEnvelope_memLp g).coeFn_toLp

lemma levelSquareEnvelopeLp_norm_sq {n : ℕ} {I : Type*} [Fintype I] (g : I→ActualL2 n) :
    ‖levelSquareEnvelopeLp g‖^2=∑ i : I,‖g i‖^2 := by
  rw [actualRealL2_norm_sq_integral]
  calc
    _ = ∫ x : DVec n,∑ i : I,‖g i x‖^2 := by
      apply integral_congr_ae
      filter_upwards [levelSquareEnvelopeLp_ae g] with x hx
      rw [hx,Real.norm_eq_abs,sq_abs,levelSquareEnvelope,Real.sq_sqrt (Finset.sum_nonneg (fun _ _=> sq_nonneg _))]
    _ = _ := by
      rw [integral_finsetSum _ (fun i _=>(memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (g i))).mp (Lp.memLp (g i)))]
      apply Finset.sum_congr rfl
      intro i hi
      exact (actualL2_norm_sq_integral (g i)).symm

lemma levelSquareEnvelope_majorizes {n : ℕ} {I : Type*} [Fintype I]
    (g : I→ActualL2 n) (i : I) (x : DVec n) : ‖g i x‖≤levelSquareEnvelope g x := by
  unfold levelSquareEnvelope
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f:=fun j=>‖g j x‖^2) (fun j _=> sq_nonneg _) (Finset.mem_univ i))

/-- A genuine L² maximal-family envelope: majorize every actual path by
the sum of per-level square envelopes, integrate using the L² triangle
inequality, not pointwise scalar norm assumptions. -/
theorem actual_level_max_bound {n : ℕ} {V : Type*} [Fintype V]
    {I : ℕ→Type*} [∀ j,Fintype (I j)] (D : ℕ)
    (T : V→ActualL2 n) (g : ∀ j,I j→ActualL2 n)
    (pick : V→∀ j,I j)
    (hpath : ∀ v,T v=∑ j∈Finset.range D,g j (pick v j))
    (B : ℕ→ℝ) (hB : ∀ j,0≤B j)
    (hE : ∀ j<D, (∑ i : I j,‖g j i‖^2)≤(B j)^2) :
    (∫⁻ x : DVec n,(⨆ v : V,‖T v x‖ₑ)^2)≤ENNReal.ofReal ((∑ j∈Finset.range D,B j)^2) := by
  let F (j : ℕ) := levelSquareEnvelopeLp (g j)
  let A : ActualRealL2 n := ∑ j∈Finset.range D,F j
  have h1 (j : ℕ) (hj : j<D) : ‖F j‖≤B j := by
    have H := hE j hj
    rw [← levelSquareEnvelopeLp_norm_sq] at H
    have H' := hB j
    nlinarith [norm_nonneg (F j)]
  have h2 : ‖A‖≤∑ j∈Finset.range D,B j :=
    (norm_sum_le (Finset.range D) F).trans (Finset.sum_le_sum (fun j hj=>h1 j (Finset.mem_range.mp hj)))
  have ha : ∀ᵐ x : DVec n ∂volume, A x=∑ j∈Finset.range D,levelSquareEnvelope (g j) x := by
    filter_upwards [Lp_finset_sum_apply_ae (Finset.range D) F,ae_all_iff.mpr (fun j=>levelSquareEnvelopeLp_ae (g j))] with x hx hy
    change A x=∑ j∈Finset.range D,F j x at hx
    rw [hx]
    apply Finset.sum_congr rfl
    intro j hj
    exact hy j
  have hT : ∀ᵐ x : DVec n ∂volume, ∀ v, T v x=∑ j∈Finset.range D,g j (pick v j) x := by
    apply ae_all_iff.mpr
    intro v
    rw [hpath v]
    exact Lp_finset_sum_apply_ae (Finset.range D) (fun j=>g j (pick v j))
  have hpoint : ∀ᵐ x : DVec n ∂volume, (⨆ v : V,‖T v x‖ₑ)≤‖A x‖ₑ := by
    filter_upwards [ha,hT] with x hx ht
    apply iSup_le
    intro v
    have H : ‖T v x‖≤‖A x‖ := by
      rw [ht v,hx,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg (fun j _=>levelSquareEnvelope_nonneg (g j) x))]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>levelSquareEnvelope_majorizes (g j) (pick v j) x))
    simpa only [← ofReal_norm] using! ENNReal.ofReal_le_ofReal H
  have hA : (∫⁻ x : DVec n,‖A x‖ₑ^2)=ENNReal.ofReal (‖A‖^2) := by
    rw [Lp.norm_def,← ENNReal.toReal_pow,ENNReal.ofReal_toReal (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top A))]
    rw [raw_two_eq (Lp.aestronglyMeasurable A),eLpNorm']
    norm_num [ENNReal.rpow_ofNat]
    rw [← ENNReal.rpow_ofNat,← ENNReal.rpow_mul]
    norm_num
  calc
    _ ≤ ∫⁻ x : DVec n,‖A x‖ₑ^2 := lintegral_mono_ae (hpoint.mono (fun x hx=>by gcongr))
    _ = _ := hA
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)

end
end R411

end

/-! ## R411.HilbertHierarchy -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2500000

/-- Prefix intersection is computed in the original common Fourier frame;
the level masks themselves need not be nested. -/
def hierarchyPrefix {n : ℕ} {I : ℕ→Type*}
    (P : ∀ j,I j→Set (DVec n)) (par : ∀ j,I (j+1)→I j) : ∀ j,I j→Set (DVec n)
  | 0, _ => univ
  | j+1, i =>P (j+1) i∩hierarchyPrefix P par j (par j i)

lemma hierarchyPrefix_measurable {n : ℕ} {I : ℕ→Type*}
    (P : ∀ j,I j→Set (DVec n)) (par : ∀ j,I (j+1)→I j)
    (hP : ∀ j i,MeasurableSet (P j i)) (j : ℕ) (i : I j) :
    MeasurableSet (hierarchyPrefix P par j i) := by
  induction j with
  | zero => exact MeasurableSet.univ
  | succ j ih => exact (hP (j+1) i).inter (ih (par j i))

lemma hierarchyPrefix_subset {n : ℕ} {I : ℕ→Type*}
    (P : ∀ j,I j→Set (DVec n)) (par : ∀ j,I (j+1)→I j)
    (hroot : ∀ i,P 0 i=univ) (j : ℕ) (i : I j) : hierarchyPrefix P par j i⊆P j i := by
  cases j with
  | zero => rw [hroot]; exact subset_univ _
  | succ j=>exact Set.inter_subset_left

def hierarchyInput {n : ℕ} {I : ℕ→Type*}
    (P : ∀ j,I j→Set (DVec n)) (par : ∀ j,I (j+1)→I j)
    (hP : ∀ j i,MeasurableSet (P j i)) (u : ActualL2 n) (j : ℕ) (i : I j) : ActualL2 n :=
  actualFourierProjection (hierarchyPrefix P par j i) (hierarchyPrefix_measurable P par hP j i) u

def hierarchyEdge {n : ℕ} {I : ℕ→Type*}
    (P : ∀ j,I j→Set (DVec n)) (par : ∀ j,I (j+1)→I j)
    (hP : ∀ j i,MeasurableSet (P j i)) (u : ActualL2 n) (j : ℕ) (i : I (j+1)) : ActualL2 n :=
  actualFourierProjection (hierarchyPrefix P par j (par j i)\P (j+1) i)
    ((hierarchyPrefix_measurable P par hP j _).diff (hP (j+1) i)) u

lemma hierarchyInput_succ {n : ℕ} {I : ℕ→Type*}
    (P : ∀ j,I j→Set (DVec n)) (par : ∀ j,I (j+1)→I j)
    (hP : ∀ j i,MeasurableSet (P j i)) (u : ActualL2 n) (j : ℕ) (i : I (j+1)) :
    hierarchyInput P par hP u (j+1) i =
      actualFourierProjection (P (j+1) i) (hP (j+1) i) (hierarchyInput P par hP u j (par j i)) := by
  unfold hierarchyInput
  rw [actualFourierProjection_inter]
  rfl

lemma hierarchyEdge_eq_sub {n : ℕ} {I : ℕ→Type*}
    (P : ∀ j,I j→Set (DVec n)) (par : ∀ j,I (j+1)→I j)
    (hP : ∀ j i,MeasurableSet (P j i)) (u : ActualL2 n) (j : ℕ) (i : I (j+1)) :
    hierarchyEdge P par hP u j i =
      hierarchyInput P par hP u j (par j i)-hierarchyInput P par hP u (j+1) i := by
  unfold hierarchyEdge hierarchyInput
  exact (actualProjection_sub_inter (hierarchyPrefix P par j (par j i)) (P (j+1) i) (hierarchyPrefix_measurable P par hP j _) (hP (j+1) i) u).symm

lemma hierarchy_pathInput {n : ℕ} {I : ℕ→Type*}
    (P : ∀ j,I j→Set (DVec n)) (par : ∀ j,I (j+1)→I j)
    (hP : ∀ j i,MeasurableSet (P j i)) (u : ActualL2 n)
    (path : ∀ j,I j) (hpath : ∀ j,par j (path (j+1))=path j) (j : ℕ) :
    pathInput (fun k=>actualFourierProjection (P k (path k)) (hP k (path k))) u j =
      hierarchyInput P par hP u j (path j) := by
  induction j with
  | zero => exact (actualFourierProjection_univ u).symm
  | succ j ih =>
    rw [pathInput,ih,hierarchyInput_succ,hpath j]

lemma hierarchy_pathResidual {n : ℕ} {I : ℕ→Type*}
    (P : ∀ j,I j→Set (DVec n)) (par : ∀ j,I (j+1)→I j)
    (hP : ∀ j i,MeasurableSet (P j i)) (u : ActualL2 n)
    (path : ∀ j,I j) (hpath : ∀ j,par j (path (j+1))=path j) (j : ℕ) :
    pathResidual (fun k=>actualFourierProjection (P k (path k)) (hP k (path k))) u j =
      hierarchyEdge P par hP u j (path (j+1)) := by
  unfold pathResidual
  rw [hierarchy_pathInput P par hP u path hpath j,
    hierarchyEdge_eq_sub,hierarchyInput_succ,hpath j]

/-- Physical directional Hilbert family receiver from a real hierarchy of
level masks, coherent paths and a representative at each edge. The sole
geometric locality assumption is actual frequency sign equality away from
each child mask. No assumed maximal-family estimate enters. -/
theorem actual_hilbert_hierarchy_L2 {n : ℕ} {V : Type*} [Fintype V]
    {I : ℕ→Type*} [∀ j,Fintype (I j)] (D : ℕ) (hD : 1≤D)
    (v : V→DVec n) (w : ∀ j,I j→DVec n)
    (P : ∀ j,I j→Set (DVec n)) (par : ∀ j,I (j+1)→I j)
    (hP : ∀ j i,MeasurableSet (P j i)) (hroot : ∀ i,P 0 i=univ)
    (path : V→∀ j,I j) (hpath : ∀ a j,par j (path a (j+1))=path a j)
    (hleaf : ∀ a,P D (path a D)=∅)
    (hloc : ∀ a j, j<D → ∀ᵐ ξ ∂(volume:Measure (DVec n)), ξ∉P (j+1) (path a (j+1)) →
      (actualHilbertSymbol (v a)).m ξ=(actualHilbertSymbol (w (j+1) (path a (j+1)))).m ξ)
    (L : ℕ→ℕ) (b : ℕ)
    (hcross : ∀ j<D,∀ ξ,(Finset.univ.filter fun i : I j=>ξ∈P j i).card≤L j)
    (hbranch : ∀ j<D,∀ i : I j,(Finset.univ.filter fun k : I (j+1)=>par j k=i).card≤b)
    (u : ActualL2 n) :
    (∫⁻ x : DVec n,(⨆ a : V,‖actualFourierMultiplier (actualHilbertSymbol (v a)) u x‖ₑ)^2)≤
      ENNReal.ofReal ((∑ j∈Finset.range D,Real.sqrt ((b*L j:ℕ):ℝ)*‖u‖)^2) := by
  let g (j : ℕ) (i : I (j+1)) := actualFourierMultiplier (actualHilbertSymbol (w (j+1) i))
      (hierarchyEdge P par hP u j i)
  let T (a : V) := actualFourierMultiplier (actualHilbertSymbol (v a)) u
  let pick (a : V) (j : ℕ) := path a (j+1)
  let B (j : ℕ) := Real.sqrt ((b*L j:ℕ):ℝ)*‖u‖
  have hPath (a : V) : T a=∑ j∈Finset.range D,g j (pick a j) := by
    let Q (j : ℕ) := P j (path a j)
    let m (j : ℕ) := if j≤D then actualHilbertSymbol (w j (path a j)) else actualHilbertSymbol (v a)
    have hQ : ∀ j,MeasurableSet (Q j) := fun j=>hP j _
    have hloc' (j : ℕ) : ∀ᵐ ξ ∂(volume:Measure (DVec n)), ξ∉Q (j+1) →
      (actualHilbertSymbol (v a)).m ξ=(m (j+1)).m ξ := by
      by_cases hj : j<D
      · simpa only [m,if_pos (by omega : j+1≤D)] using! hloc a j hj
      · simp [m,show ¬j+1≤D by omega]
    have H := actual_physical_telescope (actualHilbertSymbol (v a)) Q hQ m hloc' u hD (hleaf a)
    change actualFourierMultiplier (actualHilbertSymbol (v a)) u=_
    rw [H]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [m,if_pos (by have := Finset.mem_range.mp hj; omega : j+1≤D)]
    change actualFourierMultiplier (actualHilbertSymbol (w (j+1) (path a (j+1))))
      (pathResidual (fun k=>actualFourierProjection (P k (path a k)) (hP k (path a k))) u j)=_
    rw [hierarchy_pathResidual P par hP u (path a) (hpath a) j]
  have hE (j : ℕ) (hj : j<D) : (∑ i : I (j+1),‖g j i‖^2)≤(B j)^2 := by
    calc
      _ ≤ ∑ i : I (j+1),‖hierarchyEdge P par hP u j i‖^2 := by
        apply Finset.sum_le_sum
        intro i hi
        have H := actualFourierMultiplier_norm_le (actualHilbertSymbol (w (j+1) i)) (hierarchyEdge P par hP u j i)
        change ‖g j i‖≤1*‖hierarchyEdge P par hP u j i‖ at H
        rw [one_mul] at H
        gcongr
      _ ≤ ((b*L j:ℕ):ℝ)*‖u‖^2 :=
        actual_prefix_edge_energy (P j) (hierarchyPrefix P par j) (hP j)
          (hierarchyPrefix_measurable P par hP j) (hierarchyPrefix_subset P par hroot j)
          (P (j+1)) (hP (j+1)) (par j) (L j) b (hcross j hj) (hbranch j hj) u
      _ = _ := by unfold B; rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact actual_level_max_bound (I:=fun j=>I (j+1)) D T g pick hPath B (fun j=>by unfold B; positivity) hE

end
end R411

end

/-! ## R411.ChartHilbertReceiver -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Actual square-root crossing budget collapse for the Hilbert receiver:
one level charge, never one growing factor on each recursive branch. -/
theorem hierarchy_crossing_sum_bound {d b : ℕ} (hd : 2≤d) (hb : 2≤b)
    {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ (q : ℝ) (J : ℕ) (L : ℕ→ℕ), 1≤q → (b:ℝ)^J≤q →
      (∀ j≤J, (L j:ℝ)≤1+C*(((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q))) →
      (∑ j∈Finset.range (J+1),Real.sqrt ((b*L j:ℕ):ℝ)) ≤ K*q^(an (d+1)) := by
  have hb' : 2≤(b:ℝ) := by exact_mod_cast hb
  obtain ⟨K,hK,hG⟩ := geometric_sum_collapse hd hb'
  let K' := Real.sqrt (b:ℝ)*Real.sqrt (1+C)*K
  refine ⟨K',by unfold K'; positivity,?_⟩
  intro q J L hq hJ hL
  have hγ := (tree_exponents_order hd).1
  let W (j : ℕ) := ((b:ℝ)^j)^(α d/2)+((b:ℝ)^j)^(β d/2)*Real.sqrt (Real.log (2+q))
  have hStep (j : ℕ) (hj : j∈Finset.range (J+1)) : Real.sqrt ((b*L j:ℕ):ℝ)≤
      (Real.sqrt (b:ℝ)*Real.sqrt (1+C))*(W j*(2*q/(b:ℝ)^j)^(γ d/2)) := by
    have hj' : j≤J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have ht : 1≤(b:ℝ)^j := one_le_pow₀ (by linarith)
    have hℓ : (L j:ℝ)-1 ≤ C*(((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q)) := by linarith [hL j hj']
    have H := sqrt_one_add_crossing_le hC ht hq hℓ hd
    have H' : Real.sqrt (L j:ℝ)≤Real.sqrt (1+C)*W j := by
      convert H using 1
      ring_nf
    have hm : 1≤2*q/(b:ℝ)^j := by
      rw [one_le_div (by positivity)]
      have Hj := pow_le_pow_right₀ (show 1≤(b:ℝ) by linarith) hj'
      linarith
    have hpow : 1≤(2*q/(b:ℝ)^j)^(γ d/2) := Real.one_le_rpow hm (by linarith)
    have hW : 0≤W j := by unfold W; positivity
    calc
      _ = Real.sqrt (b:ℝ)*Real.sqrt (L j:ℝ) := by rw [Nat.cast_mul,Real.sqrt_mul (by positivity)]
      _ ≤ (Real.sqrt (b:ℝ)*Real.sqrt (1+C))*W j := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left H' (Real.sqrt_nonneg _)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact le_mul_of_one_le_right hW hpow
  calc
    _ ≤ ∑ j∈Finset.range (J+1),(Real.sqrt (b:ℝ)*Real.sqrt (1+C))*(W j*(2*q/(b:ℝ)^j)^(γ d/2)) :=
      Finset.sum_le_sum hStep
    _ = (Real.sqrt (b:ℝ)*Real.sqrt (1+C))*∑ j∈Finset.range (J+1),W j*(2*q/(b:ℝ)^j)^(γ d/2) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (Real.sqrt (b:ℝ)*Real.sqrt (1+C))*(K*q^(α d/2)) :=
      mul_le_mul_of_nonneg_left (hG q J hq hJ) (by positivity)
    _ = _ := by unfold K'; rw [α_half_eq_an_succ (by omega)]; ring

/-- Actual chart sign locality on the full interior crossing mask, with the
two true null hyperplanes removed rather than assumed absent. -/
lemma chart_cross_sign_ae {d : ℕ} {C : Set (DVec d)} {y z : DVec d}
    (hy : y∈closure (interior C)) (hz : z∈closure (interior C)) :
    ∀ᵐ ξ ∂(volume:Measure (DVec (d+1))), ξ∉actualCrossMask C →
      (actualHilbertSymbol (actualChartDirection y)).m ξ=(actualHilbertSymbol (actualChartDirection z)).m ξ := by
  filter_upwards [actual_inner_ne_zero_ae (actualChartDirection_nonzero y),
    actual_inner_ne_zero_ae (actualChartDirection_nonzero z)] with ξ h1 h2 hc
  have H := actualSignSymbol_eq_off_cross hy hz hc
    (by simpa only [actualChartEval_eq_inner] using! h1)
    (by simpa only [actualChartEval_eq_inner] using! h2)
  simpa [actualSignSymbol,actualHilbertSymbol,actualChartEval_eq_inner] using! H

/-- Genuine physical PV family inequality on a supplied real convex-cell
hierarchy. All analytic steps of the sharp Hilbert argument are proved;
the external geometric existence/count is explicitly an input. Empty masks
are reserved for singleton leaves (or carried singleton levels), so they
permit no spurious representative mismatch. -/
theorem actual_hilbert_chart_from_crossing_hierarchy {d : ℕ} {V : Type*} [Fintype V]
    {I : ℕ→Type*} [∀ j,Fintype (I j)] (D : ℕ) (hD : 1≤D)
    (y : V→DVec d) (z : ∀ j,I j→DVec d)
    (C : ∀ j,I j→Set (DVec d)) (leaf : ∀ j,I j→Bool)
    (par : ∀ j,I (j+1)→I j) (path : V→∀ j,I j)
    (hpath : ∀ a j,par j (path a (j+1))=path a j)
    (hEnd : ∀ a,leaf D (path a D)=true)
    (hsingle : ∀ a j, leaf (j+1) (path a (j+1))=true →y a=z (j+1) (path a (j+1)))
    (hInterior : ∀ a j, leaf (j+1) (path a (j+1))=false →
      y a∈closure (interior (C (j+1) (path a (j+1)))) ∧
      z (j+1) (path a (j+1))∈closure (interior (C (j+1) (path a (j+1)))))
    (L : ℕ→ℕ) (b : ℕ)
    (hcross : ∀ j<D,∀ ξ,(Finset.univ.filter fun i : I j=>
      ξ∈(if j=0 then univ else if leaf j i then ∅ else actualCrossMask (C j i))).card≤L j)
    (hbranch : ∀ j<D,∀ i : I j,(Finset.univ.filter fun k : I (j+1)=>par j k=i).card≤b)
    {f : DInput (d+1)} (hf : Measurable f) (hL : MemLp f 2 volume) :
    (∫⁻ x : DVec (d+1),(⨆ a : V,‖actualHilbertPV (actualChartDirection (y a)) f x‖ₑ)^2)≤
      ENNReal.ofReal ((∑ j∈Finset.range D,Real.sqrt ((b*L j:ℕ):ℝ)*‖hL.toLp f‖)^2) := by
  let P (j : ℕ) (i : I j) := if j=0 then univ else if leaf j i then ∅ else actualCrossMask (C j i)
  have hP (j : ℕ) (i : I j) : MeasurableSet (P j i) := by
    unfold P
    split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty
    · exact (actualCrossMask_open (C j i)).measurableSet
  have hroot : ∀ i,P 0 i=univ := by intro i; simp [P]
  have hleaf : ∀ a,P D (path a D)=∅ := by intro a; simp [P,show D≠0 by omega,hEnd a]
  have hloc (a : V) (j : ℕ) (_ : j<D) : ∀ᵐ ξ ∂(volume:Measure (DVec (d+1))), ξ∉P (j+1) (path a (j+1)) →
      (actualHilbertSymbol (actualChartDirection (y a))).m ξ=
      (actualHilbertSymbol (actualChartDirection (z (j+1) (path a (j+1))))).m ξ := by
    cases H : leaf (j+1) (path a (j+1))
    · have h := hInterior a j H
      simpa only [P,Nat.succ_ne_zero,if_false,H,Bool.false_eq_true] using! chart_cross_sign_ae h.1 h.2
    · simp [hsingle a j H]
  let u := hL.toLp f
  have H := actual_hilbert_hierarchy_L2 D hD (fun a=>actualChartDirection (y a))
    (fun j i=>actualChartDirection (z j i)) P par hP hroot path hpath hleaf hloc L b hcross hbranch u
  refine (le_of_eq ?_).trans H
  apply lintegral_congr_ae
  have HAE : ∀ᵐ x : DVec (d+1) ∂volume, ∀ a : V, actualHilbertPV (actualChartDirection (y a)) f x=
    actualFourierMultiplier (actualHilbertSymbol (actualChartDirection (y a))) u x :=
    ae_all_iff.mpr (fun a=>actualHilbertPV_eq_sign_multiplier_measurable_L2 _ (actualChartDirection_nonzero _) hf hL)
  filter_upwards [HAE] with x hx
  simp_rw [hx]

/-- The exact sharp exponent for the actual chart Hilbert family, with
only the finite geometric hierarchy certificate and its stated count as
external assumptions. Constants are chosen before all data/inputs. -/
theorem actual_hilbert_chart_sharp_given_geometry {d b : ℕ} (hd : 2≤d) (hb : 2≤b)
    {Ccross : ℝ} (hC : 0<Ccross) :
    ∃ K : ℝ, 0<K ∧
    ∀ {V : Type*} [Fintype V] {I : ℕ→Type*} [∀ j,Fintype (I j)]
    (q : ℝ) (J : ℕ) (hq : 1≤q) (hJ : (b:ℝ)^J≤q)
    (y : V→DVec d) (z : ∀ j,I j→DVec d)
    (C : ∀ j,I j→Set (DVec d)) (leaf : ∀ j,I j→Bool)
    (par : ∀ j,I (j+1)→I j) (path : V→∀ j,I j),
    (∀ a j,par j (path a (j+1))=path a j) →
    (∀ a,leaf (J+1) (path a (J+1))=true) →
    (∀ a j,leaf (j+1) (path a (j+1))=true → y a=z (j+1) (path a (j+1))) →
    (∀ a j,leaf (j+1) (path a (j+1))=false →
      y a∈closure (interior (C (j+1) (path a (j+1)))) ∧
      z (j+1) (path a (j+1))∈closure (interior (C (j+1) (path a (j+1))))) →
    ∀ (L : ℕ→ℕ),
    (∀ j≤J,∀ ξ,(Finset.univ.filter fun i : I j=>
      ξ∈(if j=0 then univ else if leaf j i then ∅ else actualCrossMask (C j i))).card≤L j) →
    (∀ j≤J,∀ i : I j,(Finset.univ.filter fun k : I (j+1)=>par j k=i).card≤b) →
    (∀ j≤J,(L j:ℝ)≤1+Ccross*(((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q))) →
    ∀ {f : DInput (d+1)}, Measurable f → MemLp f 2 volume →
      actualOutputLp 2 (fun x=>⨆ a : V,‖actualHilbertPV (actualChartDirection (y a)) f x‖ₑ)≤
      ENNReal.ofReal (K*q^(an (d+1)))*actualInputLp 2 f := by
  obtain ⟨K,hK,hSum⟩ := hierarchy_crossing_sum_bound hd hb hC
  refine ⟨K,hK,?_⟩
  intro V instV I instI q J hq hJ y z C leaf par path hpath hEnd hsingle hInterior L hcross hbranch hL f hf hF
  have H := actual_hilbert_chart_from_crossing_hierarchy (J+1) (by omega) y z C leaf par path
    hpath hEnd hsingle hInterior L b (fun j hj ξ=>hcross j (by omega) ξ) (fun j hj i=>hbranch j (by omega) i) hf hF
  have HS := hSum q J L hq hJ hL
  have H' : (∫⁻ x : DVec (d+1),(⨆ a : V,‖actualHilbertPV (actualChartDirection (y a)) f x‖ₑ)^2)≤
      ENNReal.ofReal ((K*q^(an (d+1))*‖hF.toLp f‖)^2) := by
    refine H.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Finset.sum_mul]
    have H2 : (∑ j∈Finset.range (J+1),Real.sqrt ((b*L j:ℕ):ℝ))*‖hF.toLp f‖ ≤
        K*q^(an (d+1))*‖hF.toLp f‖ := mul_le_mul_of_nonneg_right HS (norm_nonneg _)
    gcongr
  have hAbs : actualInputLp 2 f=ENNReal.ofReal ‖hF.toLp f‖ := by
    rw [actualInputLp,actualOutputLp,Lp.norm_toLp,ENNReal.ofReal_toReal hF.eLpNorm_ne_top,
      raw_two_eq hF.aestronglyMeasurable,eLpNorm'] <;> norm_num [ENNReal.rpow_ofNat]
  have Hhalf := ENNReal.rpow_le_rpow H' (show 0≤(1/2:ℝ) by norm_num)
  have hSqrt (a : ℝ) (ha : 0≤a) : ENNReal.ofReal (a^2)^(1/2:ℝ)=ENNReal.ofReal a := by
    rw [ENNReal.ofReal_pow ha,← ENNReal.rpow_natCast (ENNReal.ofReal a) 2,← ENNReal.rpow_mul]
    norm_num
  rw [hSqrt _ (by positivity),ENNReal.ofReal_mul (by positivity)] at Hhalf
  rw [hAbs,actualOutputLp]
  norm_num [ENNReal.rpow_ofNat]
  simpa only [Lp.norm_toLp] using! Hhalf

end
end R411

end

/-! ## R411.LocalFamilyEnvelope -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1800000

def levelRealSquareEnvelope {n : ℕ} {I : Type*} [Fintype I]
    (g : I→ActualRealL2 n) (x : DVec n) : ℝ := Real.sqrt (∑ i : I,‖g i x‖^2)

lemma levelRealSquareEnvelope_nonneg {n : ℕ} {I : Type*} [Fintype I] (g : I→ActualRealL2 n) (x : DVec n) :
    0≤levelRealSquareEnvelope g x := Real.sqrt_nonneg _

lemma levelRealSquareEnvelope_memLp {n : ℕ} {I : Type*} [Fintype I] (g : I→ActualRealL2 n) :
    MemLp (levelRealSquareEnvelope g) 2 volume := by
  have hM : Measurable (levelRealSquareEnvelope g) :=
    Real.continuous_sqrt.measurable.comp (Finset.univ.measurable_sum (fun i _=>(Lp.stronglyMeasurable (g i)).measurable.norm.pow_const 2))
  rw [memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable]
  have H : (fun x=>‖levelRealSquareEnvelope g x‖^2)=fun x=>∑ i : I,‖g i x‖^2 := by
    funext x
    rw [Real.norm_eq_abs,sq_abs,levelRealSquareEnvelope,Real.sq_sqrt (Finset.sum_nonneg (fun _ _=> sq_nonneg _))]
  rw [H]
  exact integrable_finsetSum _ (fun i _=>(memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (g i))).mp (Lp.memLp (g i)))

def levelRealSquareEnvelopeLp {n : ℕ} {I : Type*} [Fintype I] (g : I→ActualRealL2 n) : ActualRealL2 n :=
  (levelRealSquareEnvelope_memLp g).toLp (levelRealSquareEnvelope g)

lemma levelRealSquareEnvelopeLp_ae {n : ℕ} {I : Type*} [Fintype I] (g : I→ActualRealL2 n) :
    (levelRealSquareEnvelopeLp g : DVec n→ℝ)=ᵐ[volume]levelRealSquareEnvelope g :=
  (levelRealSquareEnvelope_memLp g).coeFn_toLp

lemma levelRealSquareEnvelopeLp_norm_sq {n : ℕ} {I : Type*} [Fintype I] (g : I→ActualRealL2 n) :
    ‖levelRealSquareEnvelopeLp g‖^2=∑ i : I,‖g i‖^2 := by
  rw [actualRealL2_norm_sq_integral]
  calc
    _ = ∫ x : DVec n,∑ i : I,‖g i x‖^2 := by
      apply integral_congr_ae
      filter_upwards [levelRealSquareEnvelopeLp_ae g] with x hx
      rw [hx,Real.norm_eq_abs,sq_abs,levelRealSquareEnvelope,Real.sq_sqrt (Finset.sum_nonneg (fun _ _=> sq_nonneg _))]
    _ = _ := by
      rw [integral_finsetSum _ (fun i _=>(memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (g i))).mp (Lp.memLp (g i)))]
      apply Finset.sum_congr rfl
      intro i hi
      exact (actualRealL2_norm_sq_integral (g i)).symm

lemma levelRealSquareEnvelope_majorizes {n : ℕ} {I : Type*} [Fintype I]
    (g : I→ActualRealL2 n) (i : I) (x : DVec n) : ‖g i x‖≤levelRealSquareEnvelope g x := by
  unfold levelRealSquareEnvelope
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f:=fun j=>‖g j x‖^2) (fun j _=> sq_nonneg _) (Finset.mem_univ i))

/-- All loc families on all edges are controlled by actual L² real
majorants. The label/parameter set is countable, so one AE event suffices
for the entire family. The common parameter is kept in the exact path sum. -/
theorem actual_local_family_level_bound {n : ℕ} {Q : Type*} [Countable Q]
    {I : ℕ→Type*} [∀ j,Fintype (I j)] (D : ℕ)
    (T : Q→ActualL2 n) (loc : Q→ℕ→ActualL2 n)
    (g : ∀ j,I j→ActualRealL2 n) (pick : Q→∀ j,I j)
    (hpath : ∀ q,T q=∑ j∈Finset.range D,loc q j)
    (hdom : ∀ q j,∀ᵐ x : DVec n ∂volume,‖loc q j x‖≤g j (pick q j) x)
    (B : ℕ→ℝ) (hB : ∀ j,0≤B j)
    (hE : ∀ j<D, (∑ i : I j,‖g j i‖^2)≤(B j)^2) :
    (∫⁻ x : DVec n,(⨆ q : Q,‖T q x‖ₑ)^2)≤ENNReal.ofReal ((∑ j∈Finset.range D,B j)^2) := by
  let F (j : ℕ) := levelRealSquareEnvelopeLp (g j)
  let A : ActualRealL2 n := ∑ j∈Finset.range D,F j
  have h1 (j : ℕ) (hj : j<D) : ‖F j‖≤B j := by
    have H := hE j hj
    rw [← levelRealSquareEnvelopeLp_norm_sq] at H
    have H' := hB j
    nlinarith [norm_nonneg (F j)]
  have h2 : ‖A‖≤∑ j∈Finset.range D,B j :=
    (norm_sum_le (Finset.range D) F).trans (Finset.sum_le_sum (fun j hj=>h1 j (Finset.mem_range.mp hj)))
  have ha : ∀ᵐ x : DVec n ∂volume, A x=∑ j∈Finset.range D,levelRealSquareEnvelope (g j) x := by
    filter_upwards [Lp_finset_sum_apply_ae (Finset.range D) F,ae_all_iff.mpr (fun j=>levelRealSquareEnvelopeLp_ae (g j))] with x hx hy
    change A x=∑ j∈Finset.range D,F j x at hx
    rw [hx]
    apply Finset.sum_congr rfl
    intro j hj
    exact hy j
  have hT : ∀ᵐ x : DVec n ∂volume, ∀ q, T q x=∑ j∈Finset.range D,loc q j x := by
    apply ae_all_iff.mpr
    intro q
    rw [hpath q]
    exact Lp_finset_sum_apply_ae (Finset.range D) (loc q)
  have hM : ∀ᵐ x : DVec n ∂volume, ∀ q j,‖loc q j x‖≤g j (pick q j) x :=
    ae_all_iff.mpr (fun q=>ae_all_iff.mpr (hdom q))
  have hpoint : ∀ᵐ x : DVec n ∂volume, (⨆ q : Q,‖T q x‖ₑ)≤‖A x‖ₑ := by
    filter_upwards [ha,hT,hM] with x hx ht hm
    apply iSup_le
    intro q
    have H : ‖T q x‖≤‖A x‖ := by
      rw [ht q,hx,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg (fun j _=>levelRealSquareEnvelope_nonneg (g j) x))]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>(hm q j).trans
        ((le_abs_self _).trans (levelRealSquareEnvelope_majorizes (g j) (pick q j) x))))
    simpa only [← ofReal_norm] using! ENNReal.ofReal_le_ofReal H
  have hA : (∫⁻ x : DVec n,‖A x‖ₑ^2)=ENNReal.ofReal (‖A‖^2) := by
    rw [Lp.norm_def,← ENNReal.toReal_pow,ENNReal.ofReal_toReal (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top A))]
    rw [raw_two_eq (Lp.aestronglyMeasurable A),eLpNorm']
    norm_num [ENNReal.rpow_ofNat]
    rw [← ENNReal.rpow_ofNat,← ENNReal.rpow_mul]
    norm_num
  calc
    _ ≤ ∫⁻ x : DVec n,‖A x‖ₑ^2 := lintegral_mono_ae (hpoint.mono (fun x hx=>by gcongr))
    _ = _ := hA
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)

end
end R411

end

/-! ## R411.SymbolHierarchyReceiver -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Fully physical projection-telescope receiver for an arbitrary countable
label/parameter family and true local L² operator envelopes. This theorem
does not assert Chan's geometric existence or any external local analytic
maximal theorem. It verifies the common-parameter hierarchy argument. -/
theorem actual_symbol_hierarchy_L2 {n : ℕ} {Q : Type*} [Countable Q]
    {I : ℕ→Type*} [∀ j,Fintype (I j)] (D : ℕ) (hD : 1≤D)
    (m : Q→ActualSymbol n) (loc : Q→ℕ→ActualSymbol n)
    (P : ∀ j,I j→Set (DVec n)) (par : ∀ j,I (j+1)→I j)
    (hP : ∀ j i,MeasurableSet (P j i)) (hroot : ∀ i,P 0 i=univ)
    (path : Q→∀ j,I j) (hpath : ∀ q j,par j (path q (j+1))=path q j)
    (hleaf : ∀ q,P D (path q D)=∅)
    (hloc : ∀ q j, j<D → ∀ᵐ ξ ∂(volume:Measure (DVec n)), ξ∉P (j+1) (path q (j+1)) →
      (m q).m ξ=(loc q j).m ξ)
    (L : ℕ→ℕ) (b : ℕ)
    (hcross : ∀ j<D,∀ ξ,(Finset.univ.filter fun i : I j=>ξ∈P j i).card≤L j)
    (hbranch : ∀ j<D,∀ i : I j,(Finset.univ.filter fun k : I (j+1)=>par j k=i).card≤b)
    (env : ∀ j,I (j+1)→ActualL2 n→ActualRealL2 n)
    (K : ℕ→ℝ) (hK : ∀ j,0≤K j)
    (hNorm : ∀ j<D,∀ i : I (j+1),∀ h : ActualL2 n,‖env j i h‖≤K j*‖h‖)
    (hDom : ∀ q j,∀ h : ActualL2 n,∀ᵐ x : DVec n ∂volume,
      ‖actualFourierMultiplier (loc q j) h x‖≤env j (path q (j+1)) h x)
    (u : ActualL2 n) :
    (∫⁻ x : DVec n,(⨆ q : Q,‖actualFourierMultiplier (m q) u x‖ₑ)^2)≤
      ENNReal.ofReal ((∑ j∈Finset.range D,K j*Real.sqrt ((b*L j:ℕ):ℝ)*‖u‖)^2) := by
  let g (j : ℕ) (i : I (j+1)) := env j i (hierarchyEdge P par hP u j i)
  let T (q : Q) := actualFourierMultiplier (m q) u
  let out (q : Q) (j : ℕ) := actualFourierMultiplier (loc q j) (hierarchyEdge P par hP u j (path q (j+1)))
  let pick (q : Q) (j : ℕ) := path q (j+1)
  let B (j : ℕ) := K j*Real.sqrt ((b*L j:ℕ):ℝ)*‖u‖
  have hPath (q : Q) : T q=∑ j∈Finset.range D,out q j := by
    let Qm (j : ℕ) := P j (path q j)
    let lm (j : ℕ) := if j≤D then loc q (j-1) else m q
    have hQ : ∀ j,MeasurableSet (Qm j) := fun j=>hP j _
    have hloc' (j : ℕ) : ∀ᵐ ξ ∂(volume:Measure (DVec n)), ξ∉Qm (j+1) →
      (m q).m ξ=(lm (j+1)).m ξ := by
      by_cases hj : j<D
      · simpa only [lm,if_pos (by omega : j+1≤D),Nat.add_sub_cancel] using! hloc q j hj
      · simp [lm,show ¬j+1≤D by omega]
    have H := actual_physical_telescope (m q) Qm hQ lm hloc' u hD (hleaf q)
    change actualFourierMultiplier (m q) u=_
    rw [H]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [lm,if_pos (by have := Finset.mem_range.mp hj; omega : j+1≤D),Nat.add_sub_cancel]
    change actualFourierMultiplier (loc q j)
      (pathResidual (fun k=>actualFourierProjection (P k (path q k)) (hP k (path q k))) u j)=_
    rw [hierarchy_pathResidual P par hP u (path q) (hpath q) j]
  have hE (j : ℕ) (hj : j<D) : (∑ i : I (j+1),‖g j i‖^2)≤(B j)^2 := by
    calc
      _ ≤ ∑ i : I (j+1), (K j)^2*‖hierarchyEdge P par hP u j i‖^2 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← mul_pow]
        have H := hNorm j hj i (hierarchyEdge P par hP u j i)
        change ‖g j i‖≤K j*‖hierarchyEdge P par hP u j i‖ at H
        gcongr
      _ = (K j)^2*∑ i : I (j+1),‖hierarchyEdge P par hP u j i‖^2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (K j)^2*(((b*L j:ℕ):ℝ)*‖u‖^2) :=
        mul_le_mul_of_nonneg_left (actual_prefix_edge_energy (P j) (hierarchyPrefix P par j) (hP j)
          (hierarchyPrefix_measurable P par hP j) (hierarchyPrefix_subset P par hroot j)
          (P (j+1)) (hP (j+1)) (par j) (L j) b (hcross j hj) (hbranch j hj) u) (sq_nonneg _)
      _ = _ := by unfold B; simp_rw [mul_pow,Real.sq_sqrt (by positivity : (0:ℝ)≤((b*L j:ℕ):ℝ))]; ring
  exact actual_local_family_level_bound (I:=fun j=>I (j+1)) D T out g pick hPath
    (fun q j=>hDom q j (hierarchyEdge P par hP u j (path q (j+1)))) B
    (fun j=>by unfold B; exact mul_nonneg (mul_nonneg (hK j) (Real.sqrt_nonneg _)) (norm_nonneg _)) hE

/-- Weighted crossing sum including the actual per-level local maximal
cost. This is the precise positive, conjugate and Mikhlin exponent-collapse
receiver of the paper. -/
theorem hierarchy_weighted_crossing_sum_bound {d b bcap : ℕ} (hd : 2≤d) (hb : 2≤b) (hcap : 0<bcap)
    {Ccross : ℝ} (hC : 0<Ccross) :
    ∃ G : ℝ, 0<G ∧ ∀ (q : ℝ) (J : ℕ) (L : ℕ→ℕ) (K : ℕ→ℝ) (A : ℝ),
      1≤q → (b:ℝ)^J≤q → 0≤A →
      (∀ j≤J, (L j:ℝ)≤1+Ccross*(((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q))) →
      (∀ j≤J, 0≤K j) →
      (∀ j≤J,K j≤A*(2*q/(b:ℝ)^j)^(γ d/2)) →
      (∑ j∈Finset.range (J+1),K j*Real.sqrt ((bcap*L j:ℕ):ℝ))≤G*A*q^(an (d+1)) := by
  have hb' : 2≤(b:ℝ) := by exact_mod_cast hb
  obtain ⟨G,hG,hGsum⟩ := geometric_sum_collapse hd hb'
  let γ' := Real.sqrt (bcap:ℝ)*Real.sqrt (1+Ccross)
  refine ⟨γ'*G,by unfold γ'; positivity,?_⟩
  intro q J L K A hq hJ hA hL hK hKA
  let W (j : ℕ) := ((b:ℝ)^j)^(α d/2)+((b:ℝ)^j)^(β d/2)*Real.sqrt (Real.log (2+q))
  have H (j : ℕ) (hj : j∈Finset.range (J+1)) : K j*Real.sqrt ((bcap*L j:ℕ):ℝ) ≤
      (γ'*A)*(W j*(2*q/(b:ℝ)^j)^(γ d/2)) := by
    have hj' : j≤J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have ht : 1≤(b:ℝ)^j := one_le_pow₀ (by linarith)
    have hℓ : (L j:ℝ)-1≤Ccross*(((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q)) := by linarith [hL j hj']
    have Hs := sqrt_one_add_crossing_le hC ht hq hℓ hd
    have Hs' : Real.sqrt (L j:ℝ)≤Real.sqrt (1+Ccross)*W j := by
      convert Hs using 1
      ring_nf
    have Hb : Real.sqrt ((bcap*L j:ℕ):ℝ)≤γ'*W j := by
      rw [Nat.cast_mul,Real.sqrt_mul (by positivity)]
      unfold γ'
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left Hs' (Real.sqrt_nonneg _)
    calc
      _ ≤ (A*(2*q/(b:ℝ)^j)^(γ d/2))*(γ'*W j) :=
        mul_le_mul (hKA j hj') Hb (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ j∈Finset.range (J+1),(γ'*A)*(W j*(2*q/(b:ℝ)^j)^(γ d/2)) := Finset.sum_le_sum H
    _ = (γ'*A)*∑ j∈Finset.range (J+1),W j*(2*q/(b:ℝ)^j)^(γ d/2) := (Finset.mul_sum _ _ _).symm
    _ ≤ (γ'*A)*(G*q^(α d/2)) := mul_le_mul_of_nonneg_left (hGsum q J hq hJ) (by positivity)
    _ = _ := by rw [α_half_eq_an_succ (by omega)]; ring

/-- Full sharp analytic telescope with common parameter, from the actual
local multiplier families and actual masks. External geometric/local
analytic theorems still have to establish precisely the displayed input
conditions. No global target inequality is assumed here. -/
theorem actual_symbol_hierarchy_sharp_given_receivers {d b bcap : ℕ} (hd : 2≤d) (hb : 2≤b) (hcap : 0<bcap)
    {Ccross : ℝ} (hC : 0<Ccross) :
    ∃ G : ℝ, 0<G ∧
    ∀ {Q : Type*} [Countable Q] {I : ℕ→Type*} [∀ j,Fintype (I j)]
    (q : ℝ) (J : ℕ) (hq : 1≤q) (hJ : (b:ℝ)^J≤q)
    (m : Q→ActualSymbol (d+1)) (loc : Q→ℕ→ActualSymbol (d+1))
    (P : ∀ j,I j→Set (DVec (d+1))) (par : ∀ j,I (j+1)→I j)
    (hP : ∀ j i,MeasurableSet (P j i)),
    (∀ i,P 0 i=univ) →
    ∀ (path : Q→∀ j,I j),
    (∀ a j,par j (path a (j+1))=path a j) →
    (∀ a,P (J+1) (path a (J+1))=∅) →
    (∀ a j,j≤J → ∀ᵐ ξ ∂(volume:Measure (DVec (d+1))), ξ∉P (j+1) (path a (j+1)) →
      (m a).m ξ=(loc a j).m ξ) →
    ∀ (L : ℕ→ℕ),
    (∀ j≤J,∀ ξ,(Finset.univ.filter fun i : I j=>ξ∈P j i).card≤L j) →
    (∀ j≤J,∀ i : I j,(Finset.univ.filter fun k : I (j+1)=>par j k=i).card≤bcap) →
    (∀ j≤J,(L j:ℝ)≤1+Ccross*(((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q))) →
    ∀ (env : ∀ j,I (j+1)→ActualL2 (d+1)→ActualRealL2 (d+1))
    (K : ℕ→ℝ) (A : ℝ), 0≤A →
    (∀ j,0≤K j) →
    (∀ j≤J,K j≤A*(2*q/(b:ℝ)^j)^(γ d/2)) →
    (∀ j≤J,∀ i : I (j+1),∀ h : ActualL2 (d+1),‖env j i h‖≤K j*‖h‖) →
    (∀ a j,∀ h : ActualL2 (d+1),∀ᵐ x : DVec (d+1) ∂volume,
      ‖actualFourierMultiplier (loc a j) h x‖≤env j (path a (j+1)) h x) →
    ∀ u : ActualL2 (d+1),
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier (m a) u x‖ₑ)≤
      ENNReal.ofReal (G*A*q^(an (d+1)))*ENNReal.ofReal ‖u‖ := by
  obtain ⟨G,hG,hSum⟩ := hierarchy_weighted_crossing_sum_bound hd hb hcap hC
  refine ⟨G,hG,?_⟩
  intro Q instQ I instI q J hq hJ m loc P par hP hroot path hpath hleaf hloc L hcross hbranch hL env K A hA hK hKA hn hdom u
  have H := actual_symbol_hierarchy_L2 (J+1) (by omega) m loc P par hP hroot path hpath hleaf
    (fun a j hj=>hloc a j (by omega)) L bcap (fun j hj=>hcross j (by omega))
    (fun j hj=>hbranch j (by omega)) env K hK (fun j hj=>hn j (by omega)) hdom u
  have HS := hSum q J L K A hq hJ hA hL (fun j _=>hK j) hKA
  have H' : (∫⁻ x : DVec (d+1),(⨆ a : Q,‖actualFourierMultiplier (m a) u x‖ₑ)^2)≤
      ENNReal.ofReal ((G*A*q^(an (d+1))*‖u‖)^2) := by
    refine H.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Finset.sum_mul]
    have H2 := mul_le_mul_of_nonneg_right HS (norm_nonneg u)
    apply pow_le_pow_left₀ _ H2
    exact mul_nonneg (Finset.sum_nonneg fun j _=>mul_nonneg (hK j) (Real.sqrt_nonneg _)) (norm_nonneg _)
  have Hhalf := ENNReal.rpow_le_rpow H' (show 0≤(1/2:ℝ) by norm_num)
  have hSqrt (a : ℝ) (ha : 0≤a) : ENNReal.ofReal (a^2)^(1/2:ℝ)=ENNReal.ofReal a := by
    rw [ENNReal.ofReal_pow ha,← ENNReal.rpow_natCast (ENNReal.ofReal a) 2,← ENNReal.rpow_mul]
    norm_num
  rw [hSqrt _ (by positivity),ENNReal.ofReal_mul (by positivity)] at Hhalf
  rw [actualOutputLp]
  norm_num [ENNReal.rpow_ofNat]
  simpa only [Lp.eNorm_def,Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top u).ne] using! Hhalf

end
end R411

end

/-! ## R411.MikhlinActualOrthant -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2000000

def simplexForm {n : ℕ} (lam : Fin n→ℝ) : (Fin n→ℝ)→L[ℝ] ℝ :=
  ∑ i : Fin n, lam i • ContinuousLinearMap.proj i

lemma simplexForm_apply {n : ℕ} (lam η : Fin n→ℝ) : simplexForm lam η=∑ i,lam i*η i := by
  simp [simplexForm,smul_eq_mul]

lemma simplexForm_basis {n : ℕ} (lam : Fin n→ℝ) (i : Fin n) :
    simplexForm lam (Pi.single i 1)=lam i := by
  rw [simplexForm_apply]
  simp_rw [Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

def positiveOrthant (n : ℕ) : Set (Fin n→ℝ) := {η | ∀ i,0<η i}
def negativeOrthant (n : ℕ) : Set (Fin n→ℝ) := {η | ∀ i,η i<0}

lemma positiveOrthant_open (n : ℕ) : IsOpen (positiveOrthant n) := by
  rw [show positiveOrthant n=⋂ i : Fin n,{η | (0:ℝ)<η i} by ext η; simp [positiveOrthant]]
  exact isOpen_iInter_of_finite (fun i=>isOpen_lt continuous_const (continuous_apply i))
lemma negativeOrthant_open (n : ℕ) : IsOpen (negativeOrthant n) := by
  rw [show negativeOrthant n=⋂ i : Fin n,{η | η i<(0:ℝ)} by ext η; simp [negativeOrthant]]
  exact isOpen_iInter_of_finite (fun i=>isOpen_lt (continuous_apply i) continuous_const)

def actualSimplexLocal {n : ℕ} (lam : Fin n→ℝ) (m : ℝ→ℂ) (η : Fin n→ℝ) : ℂ :=
  if η∈positiveOrthant n ∪ negativeOrthant n then m (simplexForm lam η) else 0

lemma actualSimplexLocal_measurable {n : ℕ} (lam : Fin n→ℝ) {m : ℝ→ℂ} (hm : Measurable m) :
    Measurable (actualSimplexLocal lam m) :=
  (hm.comp (simplexForm lam).continuous.measurable).piecewise
    ((positiveOrthant_open n).measurableSet.union (negativeOrthant_open n).measurableSet) measurable_const

lemma simplexForm_ne_zero {n : ℕ} {lam η : Fin n→ℝ} (hlam : ∀ i,0≤lam i)
    (hlams : ∑ i,lam i=1) (hη : η∈positiveOrthant n ∪ negativeOrthant n) :
    simplexForm lam η≠0 := by
  rw [simplexForm_apply]
  exact simplex_sum_ne_zero hlam hlams hη

lemma simplexForm_pos {n : ℕ} {lam η : Fin n→ℝ} (hlam : ∀ i,0≤lam i)
    (hlams : ∑ i,lam i=1) (hη : η∈positiveOrthant n) : 0< simplexForm lam η := by
  have H := simplexForm_ne_zero hlam hlams (show η∈positiveOrthant n∪negativeOrthant n from Or.inl hη)
  rw [simplexForm_apply] at *
  exact lt_of_le_of_ne (Finset.sum_nonneg (fun i _=>mul_nonneg (hlam i) (hη i).le)) H.symm

lemma simplexForm_neg {n : ℕ} {lam η : Fin n→ℝ} (hlam : ∀ i,0≤lam i)
    (hlams : ∑ i,lam i=1) (hη : η∈negativeOrthant n) : simplexForm lam η<0 := by
  have H := simplexForm_ne_zero hlam hlams (show η∈positiveOrthant n∪negativeOrthant n from Or.inr hη)
  rw [simplexForm_apply] at *
  exact lt_of_le_of_ne (Finset.sum_nonpos (fun i _=>mul_nonpos_of_nonneg_of_nonpos (hlam i) (hη i).le)) H

lemma actualSimplexLocal_norm {n : ℕ} {lam : Fin n→ℝ} (hlam : ∀ i,0≤lam i)
    (hlams : ∑ i,lam i=1) {A : ℝ} {m : ℝ→ℂ} (hm : ActualMikhlinCondition n A m)
    (η : Fin n→ℝ) : ‖actualSimplexLocal lam m η‖≤A := by
  unfold actualSimplexLocal
  split_ifs with h
  · have H := hm.2.2.2 0 (Nat.zero_le _) _ (simplexForm_ne_zero hlam hlams h)
    simpa using! H
  · rw [norm_zero]
    have H := hm.2.2.2 0 (Nat.zero_le _) 1 (by norm_num)
    exact (by positivity : 0≤|(1:ℝ)|^0*‖iteratedDeriv 0 m 1‖).trans H

lemma iteratedSimplexForm_deriv {n k : ℕ} {lam η : Fin n→ℝ} {m : ℝ→ℂ}
    {s : Set ℝ} (hs : IsOpen s) (hm : ContDiffOn ℝ n m s)
    (hη : simplexForm lam η∈s) (hk : k≤n) (u : Fin k→(Fin n→ℝ)) :
    (iteratedFDeriv ℝ k (m ∘ simplexForm lam) η) u =
      (∏ i, simplexForm lam (u i)) • iteratedDeriv k m (simplexForm lam η) := by
  let g := simplexForm lam
  have hpre : IsOpen (g ⁻¹' s) := hs.preimage g.continuous
  have hK : (k:WithTop ℕ∞)≤(n:WithTop ℕ∞) := by exact_mod_cast hk
  have H := g.iteratedFDerivWithin_comp_right hm hs.uniqueDiffOn hpre.uniqueDiffOn hη hK
  rw [iteratedFDerivWithin_of_isOpen k hpre (show η∈g ⁻¹' s from hη),
    iteratedFDerivWithin_of_isOpen k hs hη] at H
  rw [H,ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]

lemma actualSimplexLocal_same_sign_FDeriv {n k : ℕ} {lam η : Fin n→ℝ} {m : ℝ→ℂ} {A : ℝ}
    (hlam : ∀ i,0≤lam i) (hlams : ∑ i,lam i=1) (hm : ActualMikhlinCondition n A m)
    (hη : η∈positiveOrthant n∪negativeOrthant n) (hk : k≤n)
    (u : Fin k→(Fin n→ℝ)) :
    (iteratedFDeriv ℝ k (actualSimplexLocal lam m) η) u =
      (∏ i, simplexForm lam (u i)) • iteratedDeriv k m (simplexForm lam η) := by
  let O := positiveOrthant n∪negativeOrthant n
  have hO : IsOpen O := (positiveOrthant_open n).union (negativeOrthant_open n)
  have he : EqOn (actualSimplexLocal lam m) (m ∘ simplexForm lam) O := by
    intro a ha
    exact if_pos ha
  have H := iteratedFDerivWithin_congr (𝕜:=ℝ) he hη k
  rw [iteratedFDerivWithin_of_isOpen k hO hη,iteratedFDerivWithin_of_isOpen k hO hη] at H
  rw [H]
  rcases hη with hη|hη
  · exact iteratedSimplexForm_deriv isOpen_Ioi hm.2.1 (simplexForm_pos hlam hlams hη) hk u
  · exact iteratedSimplexForm_deriv isOpen_Iio hm.2.2.1 (simplexForm_neg hlam hlams hη) hk u

lemma actualSimplexLocal_mixed_FDeriv {n k : ℕ} {lam η : Fin n→ℝ} {m : ℝ→ℂ}
    (hη : ∀ i,η i≠0) (hMixed : η∉positiveOrthant n∪negativeOrthant n)
    (u : Fin k→(Fin n→ℝ)) :
    (iteratedFDeriv ℝ k (actualSimplexLocal lam m) η) u=0 := by
  have hp : ¬∀ i,0<η i := fun h=>hMixed (Or.inl h)
  have hn : ¬∀ i,η i<0 := fun h=>hMixed (Or.inr h)
  push_neg at hp hn
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hn
  have hi' : η i<0 := lt_of_le_of_ne hi (hη i)
  have hj' : 0<η j := lt_of_le_of_ne hj (hη j).symm
  let O := {a : Fin n→ℝ | a i<0 ∧ 0<a j}
  have hO : IsOpen O := (isOpen_lt (continuous_apply i) continuous_const).inter (isOpen_lt continuous_const (continuous_apply j))
  have he : EqOn (actualSimplexLocal lam m) (fun _=>0) O := by
    intro a ha
    exact if_neg (fun h=>h.elim (fun h=>not_lt_of_ge (le_of_lt ha.1) (h i))
      (fun h=>not_lt_of_ge (le_of_lt ha.2) (h j)))
  have H := iteratedFDerivWithin_congr (𝕜:=ℝ) he (show η∈O from ⟨hi',hj'⟩) k
  rw [iteratedFDerivWithin_of_isOpen k hO (show η∈O from ⟨hi',hj'⟩),
    iteratedFDerivWithin_of_isOpen k hO (show η∈O from ⟨hi',hj'⟩)] at H
  rw [H]
  by_cases hk : k=0
  · subst k
    exact iteratedFDeriv_zero_apply u
  · rw [iteratedFDeriv_const_of_ne hk]
    rfl

/-- The actual mixed Fréchet derivative along any distinct coordinate list
is bounded by precisely the Marcinkiewicz product. This proves the
paper's local symbol derivative calculation, not merely its scalar
coefficient inequality, including mixed-sign and zero-weight cases. -/
theorem actualSimplexLocal_Marcinkiewicz_bound {n k : ℕ} {lam η : Fin n→ℝ} {m : ℝ→ℂ} {A : ℝ}
    (hlam : ∀ i,0≤lam i) (hlams : ∑ i,lam i=1) (hm : ActualMikhlinCondition n A m)
    (hη : ∀ i,η i≠0) (hk : k≤n) (idx : Fin k↪Fin n) :
    ‖(iteratedFDeriv ℝ k (actualSimplexLocal lam m) η) (fun i=>Pi.single (idx i) 1)‖ ≤
      A*∏ i : Fin k, |η (idx i)|⁻¹ := by
  by_cases h : η∈positiveOrthant n∪negativeOrthant n
  · rw [actualSimplexLocal_same_sign_FDeriv hlam hlams hm h hk,norm_smul,Real.norm_eq_abs]
    simp_rw [simplexForm_basis]
    let S : Finset (Fin n) := Finset.univ.map idx
    have hS : S.card=k := by simp [S]
    have H := hm.2.2.2 k hk _ (simplexForm_ne_zero hlam hlams h)
    rw [simplexForm_apply] at H
    have H' : |∑ i : Fin n,lam i*η i|^S.card*|‖iteratedDeriv k m (∑ i : Fin n,lam i*η i)‖| ≤ A := by
      rw [hS,abs_of_nonneg (norm_nonneg _)]
      exact H
    have HF := mikhlin_simplex_deriv_bound hlam hlams h S H'
    rw [abs_of_nonneg (norm_nonneg _),show S=Finset.univ.map idx from rfl,Finset.prod_map,Finset.prod_map] at HF
    rw [abs_of_nonneg (Finset.prod_nonneg fun i _=>hlam (idx i)),simplexForm_apply,mul_comm]
    exact HF
  · rw [actualSimplexLocal_mixed_FDeriv hη h,norm_zero]
    have hA : 0≤A := (norm_nonneg _).trans (actualSimplexLocal_norm hlam hlams hm η)
    exact mul_nonneg hA (Finset.prod_nonneg (fun _ _=>by positivity))

/-- Local orthant symbol pulled back to the actual common Fourier frame.
Coordinates are the actual pairings with the lifted simplex vertices. -/
def actualSimplexPullback {d : ℕ} (z : Fin (d+1)→DVec d) (lam : Fin (d+1)→ℝ)
    (hlam : ∀ i,0≤lam i) (hsum : ∑ i,lam i=1)
    (A : ℝ) (m : ℝ→ℂ) (hm : ActualMikhlinCondition (d+1) A m) : ActualSymbol (d+1) where
  m ξ := actualSimplexLocal lam m (fun i=>actualChartEval ξ (z i))
  C := A
  measurable := (actualSimplexLocal_measurable lam hm.1).comp (measurable_pi_iff.mpr fun i=>
    (actualChartEval_continuous_frequency (z i)).measurable)
  bound ξ := actualSimplexLocal_norm hlam hsum hm _

lemma chartEval_barycentric {d : ℕ} (ξ : DVec (d+1)) (z : Fin (d+1)→DVec d)
    (lam : Fin (d+1)→ℝ) (hsum : ∑ i,lam i=1) (y : DVec d)
    (hy : y=∑ i,lam i•z i) :
    actualChartEval ξ y=simplexForm lam (fun i=>actualChartEval ξ (z i)) := by
  have hcoord (j : Fin d) :
      (∑ i : Fin (d+1),lam i•z i) j=∑ i : Fin (d+1),lam i*z i j := by
    change (EuclideanSpace.proj j) (∑ i : Fin (d+1),lam i•z i)=_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul]
    rfl
  rw [simplexForm_apply,hy]
  simp_rw [actualChartEval,hcoord,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hsum,one_mul,
    Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma simplex_vertex_same_sign_off_cross {d : ℕ} {C : Set (DVec d)}
    (z : Fin (d+1)→DVec d) (hz : ∀ i,z i∈closure (interior C)) :
    ∀ᵐ ξ ∂(volume:Measure (DVec (d+1))), ξ∉actualCrossMask C →
      (fun i=>actualChartEval ξ (z i))∈positiveOrthant (d+1)∪negativeOrthant (d+1) := by
  have HA : ∀ᵐ ξ ∂(volume:Measure (DVec (d+1))), ∀ i : Fin (d+1),actualChartEval ξ (z i)≠0 := by
    apply ae_all_iff.mpr
    intro i
    simpa only [actualChartEval_eq_inner] using! actual_inner_ne_zero_ae (actualChartDirection_nonzero (z i))
  filter_upwards [HA] with ξ hx hc
  rcases lt_or_gt_of_ne (hx 0) with h|h
  · right
    intro i
    rcases lt_or_gt_of_ne (hx i) with hi|hi
    · exact hi
    · exact (hc (actualCrossMask_of_opposite_boundary (hz 0) (hz i) h hi)).elim
  · left
    intro i
    rcases lt_or_gt_of_ne (hx i) with hi|hi
    · exact (hc (actualCrossMask_of_opposite_boundary (hz i) (hz 0) hi h)).elim
    · exact hi

/-- Exact local symbol equality on the complement of the true geometric
crossing mask for arbitrary same-cell simplex barycentric coordinates.
No aspect ratio bound or change of the global mask is used. -/
theorem actualMikhlin_simplex_off_cross {d : ℕ} {C : Set (DVec d)}
    (z : Fin (d+1)→DVec d) (hz : ∀ i,z i∈closure (interior C))
    (lam : Fin (d+1)→ℝ) (hlam : ∀ i,0≤lam i) (hsum : ∑ i,lam i=1)
    (y : DVec d) (hy : y=∑ i,lam i•z i)
    (A : ℝ) (m : ℝ→ℂ) (hm : ActualMikhlinCondition (d+1) A m) :
    ∀ᵐ ξ ∂(volume:Measure (DVec (d+1))), ξ∉actualCrossMask C →
      (actualMikhlinSymbol A m hm (actualChartDirection y)).m ξ =
      (actualSimplexPullback z lam hlam hsum A m hm).m ξ := by
  filter_upwards [simplex_vertex_same_sign_off_cross z hz] with ξ hx hc
  have hSign := hx hc
  have H := chartEval_barycentric ξ z lam hsum y hy
  have h0 : actualChartEval ξ y≠0 := by rw [H]; exact simplexForm_ne_zero hlam hsum hSign
  change (if inner ℝ ξ (actualChartDirection y)=0 then 0 else m (inner ℝ ξ (actualChartDirection y))) =
      actualSimplexLocal lam m (fun i=>actualChartEval ξ (z i))
  rw [← actualChartEval_eq_inner,if_neg h0,actualSimplexLocal,if_pos hSign,H]

theorem actualMikhlin_simplex_projection_identity {d : ℕ} {C : Set (DVec d)}
    (z : Fin (d+1)→DVec d) (hz : ∀ i,z i∈closure (interior C))
    (lam : Fin (d+1)→ℝ) (hlam : ∀ i,0≤lam i) (hsum : ∑ i,lam i=1)
    (y : DVec d) (hy : y=∑ i,lam i•z i)
    (A : ℝ) (m : ℝ→ℂ) (hm : ActualMikhlinCondition (d+1) A m)
    (u : ActualL2 (d+1)) :
    actualFourierMultiplier (actualMikhlinSymbol A m hm (actualChartDirection y))
      (u-actualFourierProjection (actualCrossMask C) (actualCrossMask_open C).measurableSet u)=
    actualFourierMultiplier (actualSimplexPullback z lam hlam hsum A m hm)
      (u-actualFourierProjection (actualCrossMask C) (actualCrossMask_open C).measurableSet u) := by
  rw [← actualFourierProjection_complement]
  exact actualMultiplier_eq_on_complement _ _ _ (actualCrossMask_open C).measurableSet
    (actualMikhlin_simplex_off_cross z hz lam hlam hsum y hy A m hm) u

/-- The actual smoothness and distinct-coordinate derivative hypothesis
used for the local Marcinkiewicz theorem, with coordinate hyperplanes
excluded exactly as in the paper. -/
def ActualMarcinkiewiczCondition (n : ℕ) (A : ℝ) (m : (Fin n→ℝ)→ℂ) : Prop :=
  Measurable m ∧ (∀ η, ‖m η‖≤A) ∧
  (∀ η, (∀ i,η i≠0) → ContDiffAt ℝ n m η) ∧
  ∀ η, (∀ i,η i≠0) → ∀ k : ℕ, k≤n → ∀ idx : Fin k↪Fin n,
    ‖(iteratedFDeriv ℝ k m η) (fun i=>Pi.single (idx i) 1)‖ ≤ A*∏ i : Fin k,|η (idx i)|⁻¹

lemma actualSimplexLocal_contDiffAt {n : ℕ} {lam η : Fin n→ℝ} {m : ℝ→ℂ} {A : ℝ}
    (hlam : ∀ i,0≤lam i) (hlams : ∑ i,lam i=1) (hm : ActualMikhlinCondition n A m)
    (hη : ∀ i,η i≠0) : ContDiffAt ℝ n (actualSimplexLocal lam m) η := by
  by_cases hs : η∈positiveOrthant n∪negativeOrthant n
  · have hO := (positiveOrthant_open n).union (negativeOrthant_open n)
    have he : actualSimplexLocal lam m=ᶠ[nhds η] (m ∘ simplexForm lam) := by
      filter_upwards [hO.mem_nhds hs] with a ha
      exact if_pos ha
    have hmS : ContDiffAt ℝ n m (simplexForm lam η) := by
      rcases hs with h|h
      · exact hm.2.1.contDiffAt (Ioi_mem_nhds (simplexForm_pos hlam hlams h))
      · exact hm.2.2.1.contDiffAt (Iio_mem_nhds (simplexForm_neg hlam hlams h))
    exact (hmS.comp η (simplexForm lam).contDiff.contDiffAt).congr_of_eventuallyEq he
  · have hp : ¬∀ i,0<η i := fun h=>hs (Or.inl h)
    have hn : ¬∀ i,η i<0 := fun h=>hs (Or.inr h)
    push_neg at hp hn
    obtain ⟨i,hi⟩ := hp
    obtain ⟨j,hj⟩ := hn
    have hi' : η i<0 := lt_of_le_of_ne hi (hη i)
    have hj' : 0<η j := lt_of_le_of_ne hj (hη j).symm
    let O := {a : Fin n→ℝ | a i<0 ∧ 0<a j}
    have hO : IsOpen O := (isOpen_lt (continuous_apply i) continuous_const).inter (isOpen_lt continuous_const (continuous_apply j))
    have he : actualSimplexLocal lam m=ᶠ[nhds η] (fun _=>0) := by
      filter_upwards [hO.mem_nhds (show η∈O from ⟨hi',hj'⟩)] with a ha
      exact if_neg (fun h=>h.elim (fun h=>not_lt_of_ge (le_of_lt ha.1) (h i))
        (fun h=>not_lt_of_ge (le_of_lt ha.2) (h j)))
    exact contDiffAt_const.congr_of_eventuallyEq he

/-- Actual local symbol satisfies every smoothness and mixed-derivative
Marcinkiewicz hypothesis of the paper, not simply a bound for formal numbers. -/
theorem actualSimplexLocal_Marcinkiewicz {n : ℕ} {lam : Fin n→ℝ} {m : ℝ→ℂ} {A : ℝ}
    (hlam : ∀ i,0≤lam i) (hlams : ∑ i,lam i=1) (hm : ActualMikhlinCondition n A m) :
    ActualMarcinkiewiczCondition n A (actualSimplexLocal lam m) :=
  ⟨actualSimplexLocal_measurable lam hm.1, actualSimplexLocal_norm hlam hlams hm,
    fun _ hη=>actualSimplexLocal_contDiffAt hlam hlams hm hη,
    fun _ hη _ hk idx=>actualSimplexLocal_Marcinkiewicz_bound hlam hlams hm hη hk idx⟩

end
end R411

end

/-! ## R411.ActualLinearChange -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

abbrev ActualLinearChange (n : ℕ) := DVec n ≃L[ℝ] DVec n

lemma actualLinearChange_det_ne_zero {n : ℕ} (A : ActualLinearChange n) :
    LinearMap.det A.toLinearEquiv.toLinearMap≠0 := by
  let L := A.toLinearEquiv.toLinearMap
  let M := A.symm.toLinearEquiv.toLinearMap
  have H : L.comp M = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact A.apply_symm_apply x
  intro h
  have HD := congrArg LinearMap.det H
  rw [LinearMap.det_comp,LinearMap.det_id] at HD
  change LinearMap.det L=0 at h
  rw [h,zero_mul] at HD
  norm_num at HD

def actualJacobianFactor {n : ℕ} (A : ActualLinearChange n) : ℝ :=
  |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹|

lemma actualJacobianFactor_pos {n : ℕ} (A : ActualLinearChange n) :
    0<actualJacobianFactor A := abs_pos.mpr (inv_ne_zero (actualLinearChange_det_ne_zero A))

lemma actualLinearChange_map {n : ℕ} (A : ActualLinearChange n) :
    Measure.map A (volume:Measure (DVec n))=ENNReal.ofReal (actualJacobianFactor A) • volume :=
  Measure.map_linearMap_addHaar_eq_smul_addHaar volume (actualLinearChange_det_ne_zero A)

lemma actualLinearChange_qmp {n : ℕ} (A : ActualLinearChange n) :
    Measure.QuasiMeasurePreserving A (volume:Measure (DVec n)) volume :=
  ⟨A.continuous.measurable.aemeasurable,by rw [actualLinearChange_map]; exact Measure.smul_absolutelyContinuous⟩

lemma actualLinearChange_measurePreserving {n : ℕ} (A : ActualLinearChange n) :
    MeasurePreserving A (volume:Measure (DVec n)) (ENNReal.ofReal (actualJacobianFactor A) • volume) :=
  ⟨A.continuous.measurable,actualLinearChange_map A⟩

lemma actualPullback_memLp {n : ℕ} (A : ActualLinearChange n) (u : ActualL2 n) :
    MemLp (fun x=>u (A x)) 2 volume :=
  ((Lp.memLp u).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving (actualLinearChange_measurePreserving A)

def actualPullback {n : ℕ} (A : ActualLinearChange n) (u : ActualL2 n) : ActualL2 n :=
  (actualPullback_memLp A u).toLp (fun x=>u (A x))

lemma actualPullback_ae {n : ℕ} (A : ActualLinearChange n) (u : ActualL2 n) :
    (actualPullback A u : DVec n→ℂ)=ᵐ[volume] fun x=>u (A x) :=
  (actualPullback_memLp A u).coeFn_toLp

lemma actualPullback_norm_sq {n : ℕ} (A : ActualLinearChange n) (u : ActualL2 n) :
    ‖actualPullback A u‖^2=actualJacobianFactor A*‖u‖^2 := by
  have H : ENNReal.ofReal (‖actualPullback A u‖^2)=ENNReal.ofReal (actualJacobianFactor A*‖u‖^2) := by
    rw [actualL2_norm_sq_energy,ENNReal.ofReal_mul (actualJacobianFactor_pos A).le,actualL2_norm_sq_energy]
    have HE : (∫⁻ x,‖actualPullback A u x‖ₑ^2) = ∫⁻ x,‖u (A x)‖ₑ^2 := by
      apply lintegral_congr_ae
      filter_upwards [actualPullback_ae A u] with x hx
      rw [hx]
    rw [HE,← lintegral_map ((Lp.stronglyMeasurable u).measurable.enorm.pow_const 2) A.continuous.measurable,
      actualLinearChange_map,lintegral_smul_measure,smul_eq_mul]
  have H' := congrArg ENNReal.toReal H
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (mul_nonneg (actualJacobianFactor_pos A).le (sq_nonneg _))] using! H'

lemma actualPullback_norm {n : ℕ} (A : ActualLinearChange n) (u : ActualL2 n) :
    ‖actualPullback A u‖=Real.sqrt (actualJacobianFactor A)*‖u‖ := by
  have h := actualPullback_norm_sq A u
  have H : ‖actualPullback A u‖^2=(Real.sqrt (actualJacobianFactor A)*‖u‖)^2 := by
    rw [mul_pow,Real.sq_sqrt (actualJacobianFactor_pos A).le,h]
  have h1 := norm_nonneg (actualPullback A u)
  have h2 : 0≤Real.sqrt (actualJacobianFactor A)*‖u‖ := by positivity
  exact (sq_eq_sq₀ h1 h2).mp H

lemma actualPullback_sub {n : ℕ} (A : ActualLinearChange n) (u w : ActualL2 n) :
    actualPullback A (u-w)=actualPullback A u-actualPullback A w := by
  apply Lp.ext
  filter_upwards [actualPullback_ae A (u-w),actualPullback_ae A u,actualPullback_ae A w,
    Lp.coeFn_sub (actualPullback A u) (actualPullback A w),
    MeasureTheory.QuasiMeasurePreserving.ae_eq_comp (actualLinearChange_qmp A) (Lp.coeFn_sub u w)] with x h1 h2 h3 h4 h5
  rw [h1,h4,Pi.sub_apply,h2,h3]
  exact h5

lemma actualPullback_smul {n : ℕ} (A : ActualLinearChange n) (c : ℂ) (u : ActualL2 n) :
    actualPullback A (c•u)=c•actualPullback A u := by
  apply Lp.ext
  filter_upwards [actualPullback_ae A (c•u),actualPullback_ae A u,
    Lp.coeFn_smul c (actualPullback A u),
    MeasureTheory.QuasiMeasurePreserving.ae_eq_comp (actualLinearChange_qmp A) (Lp.coeFn_smul c u)] with x h1 h2 h3 h4
  rw [h1,h3,Pi.smul_apply,h2]
  exact h4

lemma actualPullback_continuous {n : ℕ} (A : ActualLinearChange n) :
    Continuous (actualPullback A) := by
  apply (show LipschitzWith (Real.toNNReal (Real.sqrt (actualJacobianFactor A))) (actualPullback A) from ?_).continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro u w
  rw [dist_eq_norm,dist_eq_norm,← actualPullback_sub,actualPullback_norm,Real.coe_toNNReal _ (Real.sqrt_nonneg _)]

lemma actualPullback_schwartz {n : ℕ} (A : ActualLinearChange n) (f : 𝓢(DVec n,ℂ)) :
    actualPullback A (schwartzEmbed n f)=schwartzEmbed n (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f) := by
  apply Lp.ext
  filter_upwards [actualPullback_ae A (schwartzEmbed n f),
    MeasureTheory.QuasiMeasurePreserving.ae_eq_comp (actualLinearChange_qmp A) (f.coeFn_toLp (p := 2) (by norm_num) volume),
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f).coeFn_toLp (p := 2) (by norm_num) volume] with x h1 h2 h3
  rw [h1]
  exact h2.trans h3.symm

lemma actualPullback_inverse {n : ℕ} (A : ActualLinearChange n) (u : ActualL2 n) :
    actualPullback A (actualPullback A.symm u)=u := by
  apply Lp.ext
  filter_upwards [actualPullback_ae A (actualPullback A.symm u),
    MeasureTheory.QuasiMeasurePreserving.ae_eq_comp (actualLinearChange_qmp A) (actualPullback_ae A.symm u)] with x h1 h2
  rw [h1]
  change actualPullback A.symm u (A x)=u (A.symm (A x)) at h2
  rw [h2,A.symm_apply_apply]

lemma actualAdjoint_left_inverse {n : ℕ} (A : ActualLinearChange n) :
    Function.LeftInverse (ContinuousLinearMap.adjoint (A.symm : DVec n→L[ℝ]DVec n))
      (ContinuousLinearMap.adjoint (A : DVec n→L[ℝ]DVec n)) := by
  have H : (A : DVec n→L[ℝ]DVec n).comp (A.symm : DVec n→L[ℝ]DVec n) =
      ContinuousLinearMap.id ℝ (DVec n) := by
    apply ContinuousLinearMap.ext
    intro x
    exact A.apply_symm_apply x
  have H' := congrArg ContinuousLinearMap.adjoint H
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id] at H'
  intro x
  exact congrArg (fun T : DVec n→L[ℝ]DVec n=>T x) H'

/-- The real adjoint is again a genuine continuous-linear equivalence,
with inverse the adjoint of the inverse. -/
def actualAdjointChange {n : ℕ} (A : ActualLinearChange n) : ActualLinearChange n where
  toLinearEquiv := {
    toLinearMap := (ContinuousLinearMap.adjoint (A : DVec n→L[ℝ]DVec n)).toLinearMap
    invFun := ContinuousLinearMap.adjoint (A.symm : DVec n→L[ℝ]DVec n)
    left_inv := actualAdjoint_left_inverse A
    right_inv := by simpa using! actualAdjoint_left_inverse A.symm }
  continuous_toFun := (ContinuousLinearMap.adjoint (A : DVec n→L[ℝ]DVec n)).continuous
  continuous_invFun := (ContinuousLinearMap.adjoint (A.symm : DVec n→L[ℝ]DVec n)).continuous

def actualDualChange {n : ℕ} (A : ActualLinearChange n) : ActualLinearChange n :=
  actualAdjointChange A.symm

lemma actualDualChange_pair {n : ℕ} (A : ActualLinearChange n) (y ξ : DVec n) :
    inner ℝ (A.symm y) ξ=inner ℝ y (actualDualChange A ξ) :=
  (ContinuousLinearMap.adjoint_inner_right (A.symm : DVec n→L[ℝ]DVec n) y ξ).symm

lemma actualDualChange_pair_apply {n : ℕ} (A : ActualLinearChange n) (x ξ : DVec n) :
    inner ℝ x ξ=inner ℝ (A x) (actualDualChange A ξ) := by
  have H := actualDualChange_pair A (A x) ξ
  rwa [A.symm_apply_apply] at H

/-- The actual Jacobian change of variables for the ordinary Fourier
integral, with the inverse transpose in the original Hilbert pairing. -/
theorem fourier_comp_actualLinearChange {n : ℕ} (A : ActualLinearChange n)
    (f : 𝓢(DVec n,ℂ)) (ξ : DVec n) :
    𝓕 (fun x=>f (A x)) ξ=(actualJacobianFactor A:ℂ)*𝓕 (⇑f) (actualDualChange A ξ) := by
  rw [Real.fourier_eq',Real.fourier_eq']
  simp only [smul_eq_mul]
  let g (y : DVec n) := Complex.exp ((-2*Real.pi*inner ℝ y (actualDualChange A ξ):ℝ)*Complex.I)*f y
  have Hg : Measurable g := by unfold g; fun_prop
  have HE : (fun x : DVec n=>Complex.exp ((-2*Real.pi*inner ℝ x ξ:ℝ)*Complex.I)*f (A x)) = fun x=>g (A x) := by
    funext x
    unfold g
    rw [actualDualChange_pair_apply A x ξ]
  rw [HE,← integral_map A.continuous.measurable.aemeasurable Hg.aestronglyMeasurable,
    actualLinearChange_map,integral_smul_measure,ENNReal.toReal_ofReal (actualJacobianFactor_pos A).le]
  rfl

lemma actualFourierL2_pullback_schwartz {n : ℕ} (A : ActualLinearChange n) (f : 𝓢(DVec n,ℂ)) :
    actualFourierL2 n (actualPullback A (schwartzEmbed n f)) =
      (actualJacobianFactor A:ℂ)•actualPullback (actualDualChange A) (actualFourierL2 n (schwartzEmbed n f)) := by
  rw [actualPullback_schwartz,actualFourierL2_on_schwartz,actualFourierL2_on_schwartz]
  let F := SchwartzMap.fourierTransformCLM ℂ f
  let G := SchwartzMap.fourierTransformCLM ℂ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f)
  change schwartzEmbed n G = (actualJacobianFactor A:ℂ)•actualPullback (actualDualChange A) (schwartzEmbed n F)
  apply Lp.ext
  filter_upwards [G.coeFn_toLp (p := 2) (by norm_num) volume,
    Lp.coeFn_smul (actualJacobianFactor A:ℂ) (actualPullback (actualDualChange A) (schwartzEmbed n F)),
    actualPullback_ae (actualDualChange A) (schwartzEmbed n F),
    MeasureTheory.QuasiMeasurePreserving.ae_eq_comp (actualLinearChange_qmp (actualDualChange A)) (F.coeFn_toLp (p := 2) (by norm_num) volume)] with ξ h1 h2 h3 h4
  change schwartzEmbed n G ξ=G ξ at h1
  rw [h1,h2,Pi.smul_apply,h3]
  change G ξ=(actualJacobianFactor A:ℂ)*schwartzEmbed n F (actualDualChange A ξ)
  change schwartzEmbed n F (actualDualChange A ξ)=F (actualDualChange A ξ) at h4
  rw [h4]
  change 𝓕 (fun x=>f (A x)) ξ=(actualJacobianFactor A:ℂ)*𝓕 (⇑f) (actualDualChange A ξ)
  exact fourier_comp_actualLinearChange A f ξ

/-- Completed Fourier L² change of variables proved by density and true
physical pullback continuity, for every actual L² input. -/
theorem actualFourierL2_pullback {n : ℕ} (A : ActualLinearChange n) (u : ActualL2 n) :
    actualFourierL2 n (actualPullback A u)=
      (actualJacobianFactor A:ℂ)•actualPullback (actualDualChange A) (actualFourierL2 n u) := by
  refine (actualSchwartz_dense (n:=n)).induction_on
    (p:=fun u=>actualFourierL2 n (actualPullback A u)=
      (actualJacobianFactor A:ℂ)•actualPullback (actualDualChange A) (actualFourierL2 n u)) u ?_ ?_
  · apply isClosed_eq ((actualFourierL2 n).continuous.comp (actualPullback_continuous A))
    have hcont : Continuous (fun b : ActualL2 n => actualPullback (actualDualChange A) (actualFourierL2 n b)) :=
      (actualPullback_continuous (actualDualChange A)).comp (actualFourierL2 n).continuous
    exact continuous_smul.comp ((continuous_const (y := (actualJacobianFactor A : ℂ))).prodMk hcont)
  · exact actualFourierL2_pullback_schwartz A

end
end R411

end

/-! ## R411.ActualSymbolConjugacy -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1800000

lemma actualDualChange_involutive {n : ℕ} (A : ActualLinearChange n) :
    actualDualChange (actualDualChange A)=A := by
  apply ContinuousLinearEquiv.ext
  funext x
  change ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint (A:DVec n→L[ℝ]DVec n)) x=A x
  rw [ContinuousLinearMap.adjoint_adjoint]
  rfl

def actualPulledSymbol {n : ℕ} (B : ActualLinearChange n) (m : ActualSymbol n) : ActualSymbol n where
  m ξ := m.m (B ξ)
  C := m.C
  measurable := m.measurable.comp B.continuous.measurable
  bound ξ := m.bound (B ξ)

lemma actualFourierL2_pullback_ae {n : ℕ} (A : ActualLinearChange n) (u : ActualL2 n) :
    (actualFourierL2 n (actualPullback A u) : DVec n→ℂ)=ᵐ[volume]
      fun ξ=>(actualJacobianFactor A:ℂ)*actualFourierL2 n u (actualDualChange A ξ) := by
  rw [actualFourierL2_pullback]
  filter_upwards [Lp.coeFn_smul (actualJacobianFactor A:ℂ) (actualPullback (actualDualChange A) (actualFourierL2 n u)),
    actualPullback_ae (actualDualChange A) (actualFourierL2 n u)] with ξ hx hy
  rw [hx,Pi.smul_apply,hy]
  rfl

/-- Genuine physical conjugacy of completed Fourier multipliers under
invertible real linear coordinates. No assumption of an isometry,
determinant-one map, or bounded condition number is used. -/
theorem actualFourierMultiplier_pullback {n : ℕ} (A : ActualLinearChange n)
    (m : ActualSymbol n) (u : ActualL2 n) :
    actualPullback A (actualFourierMultiplier m u)=
      actualFourierMultiplier (actualPulledSymbol (actualDualChange A) m) (actualPullback A u) := by
  apply (actualFourierL2 n).injective
  apply Lp.ext
  filter_upwards [actualFourierL2_pullback_ae A (actualFourierMultiplier m u),
    actualFourierL2_pullback_ae A u,
    MeasureTheory.QuasiMeasurePreserving.ae_eq_comp (actualLinearChange_qmp (actualDualChange A)) (actualFourierMultiplier_freq_ae m u),
    actualFourierMultiplier_freq_ae (actualPulledSymbol (actualDualChange A) m) (actualPullback A u)] with ξ h1 h2 h3 h4
  rw [h1,h4,h2]
  change actualFourierL2 n (actualFourierMultiplier m u) (actualDualChange A ξ)=
    m.m (actualDualChange A ξ)*actualFourierL2 n u (actualDualChange A ξ) at h3
  rw [h3]
  unfold actualPulledSymbol
  ring

/-- A common physical change of variables rescales the true maximal-family
square integral by one and the same Jacobian, for arbitrary countable
families of actual completed L² outputs. -/
theorem actualPullback_family_square_mass {n : ℕ} {Q : Type*} [Countable Q]
    (A : ActualLinearChange n) (F : Q→ActualL2 n) :
    (∫⁻ x : DVec n,(⨆ a : Q,‖actualPullback A (F a) x‖ₑ)^2) =
    ENNReal.ofReal (actualJacobianFactor A)*(∫⁻ x : DVec n,(⨆ a : Q,‖F a x‖ₑ)^2) := by
  let g (x : DVec n) := (⨆ a : Q,‖F a x‖ₑ)^2
  have hM : Measurable g := (Measurable.iSup (fun a=>(Lp.stronglyMeasurable (F a)).measurable.enorm)).pow_const 2
  have H : (∫⁻ x : DVec n,(⨆ a : Q,‖actualPullback A (F a) x‖ₑ)^2) = ∫⁻ x,g (A x) := by
    apply lintegral_congr_ae
    filter_upwards [ae_all_iff.mpr (fun a=>actualPullback_ae A (F a))] with x hx
    unfold g
    simp_rw [hx]
  rw [H,← lintegral_map hM A.continuous.measurable,actualLinearChange_map,lintegral_smul_measure,smul_eq_mul]

/-- Exact transfer of the actual maximal L² square inequality under any
invertible frequency coordinate change, with no geometric loss. The local
bound is an explicit input, to be supplied by the actual Honzík theorem
or other proved estimate. -/
theorem actual_symbol_family_coordinate_bound {n : ℕ} {Q : Type*} [Countable Q]
    (B : ActualLinearChange n) (m : Q→ActualSymbol n) (C : ℝ≥0∞)
    (h : ∀ u : ActualL2 n,
      (∫⁻ x : DVec n,(⨆ a : Q,‖actualFourierMultiplier (m a) u x‖ₑ)^2) ≤
        C*(∫⁻ x,‖u x‖ₑ^2)) (u : ActualL2 n) :
    (∫⁻ x : DVec n,(⨆ a : Q,‖actualFourierMultiplier (actualPulledSymbol B (m a)) u x‖ₑ)^2) ≤
      C*(∫⁻ x,‖u x‖ₑ^2) := by
  let A := actualDualChange B
  let w := actualPullback A.symm u
  have hu : actualPullback A w=u := actualPullback_inverse A u
  have hB : actualDualChange A=B := actualDualChange_involutive B
  have hEq (a : Q) : actualFourierMultiplier (actualPulledSymbol B (m a)) u =
      actualPullback A (actualFourierMultiplier (m a) w) := by
    rw [actualFourierMultiplier_pullback,hB,hu]
  simp_rw [hEq]
  rw [actualPullback_family_square_mass A (fun a=>actualFourierMultiplier (m a) w)]
  calc
    _ ≤ ENNReal.ofReal (actualJacobianFactor A)*(C*(∫⁻ x,‖w x‖ₑ^2)) :=
      mul_le_mul_right (h w) _
    _ = C*(ENNReal.ofReal (actualJacobianFactor A)*(∫⁻ x,‖w x‖ₑ^2)) := by ring
    _ = _ := by
      rw [← actualL2_norm_sq_energy,← actualL2_norm_sq_energy,← ENNReal.ofReal_mul (actualJacobianFactor_pos A).le,
        ← actualPullback_norm_sq,hu]

lemma actual_symbol_family_coordinate_bound_L2 {n : ℕ} {Q : Type*} [Countable Q]
    (B : ActualLinearChange n) (m : Q→ActualSymbol n) (C : ℝ) (hC : 0≤C)
    (h : ∀ u : ActualL2 n,
      actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier (m a) u x‖ₑ) ≤
      ENNReal.ofReal C*ENNReal.ofReal ‖u‖) (u : ActualL2 n) :
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier (actualPulledSymbol B (m a)) u x‖ₑ)≤
      ENNReal.ofReal C*ENNReal.ofReal ‖u‖ := by
  have h' (v : ActualL2 n) :
      (∫⁻ x : DVec n,(⨆ a : Q,‖actualFourierMultiplier (m a) v x‖ₑ)^2) ≤
        ENNReal.ofReal (C^2)*(∫⁻ x,‖v x‖ₑ^2) := by
    have H := h v
    rw [actualOutputLp] at H
    norm_num [ENNReal.rpow_ofNat] at H
    have H2 := ENNReal.rpow_le_rpow H (show (0:ℝ)≤2 by norm_num)
    rw [← ENNReal.rpow_mul,show (1:ℝ)/2*2=1 by norm_num,ENNReal.rpow_one,ENNReal.rpow_ofNat,
      mul_pow,← ENNReal.ofReal_pow hC,Lp.eNorm_def,raw_two_eq (Lp.aestronglyMeasurable v),eLpNorm_two_square_eq] at H2
    exact H2
  have H := actual_symbol_family_coordinate_bound B m _ h' u
  have Hhalf := ENNReal.rpow_le_rpow H (show 0≤(1/2:ℝ) by norm_num)
  rw [actualOutputLp]
  norm_num [ENNReal.rpow_ofNat]
  rw [← actualL2_norm_sq_energy,ENNReal.ofReal_pow hC,ENNReal.ofReal_pow (norm_nonneg u),← mul_pow,
    ← ENNReal.rpow_natCast _ 2,← ENNReal.rpow_mul] at Hhalf
  norm_num at Hhalf
  simpa only [Lp.eNorm_def,Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top u).ne,←ENNReal.ofReal_mul (Real.sqrt_nonneg _),mul_assoc] using! Hhalf

end
end R411

end

/-! ## R411.SimplexCoordinateReceiver -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2000000

lemma actualChartDirection_zero_apply {d : ℕ} (y : DVec d) :
    actualChartDirection y 0=1 := by simp [actualChartDirection]
lemma actualChartDirection_succ_apply {d : ℕ} (y : DVec d) (j : Fin d) :
    actualChartDirection y j.succ=y j := by simp [actualChartDirection]

/-- Affine independence of the actual d-simplex vertices implies linear
independence of their lifted d+1-dimensional chart directions. -/
theorem actualLiftedSimplex_independent {d : ℕ} (z : Fin (d+1)→DVec d)
    (hz : AffineIndependent ℝ z) : LinearIndependent ℝ (fun i=>actualChartDirection (z i)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have h0 := congrArg (EuclideanSpace.proj (0:Fin (d+1))) ha
  simp only [map_sum,map_smul,map_zero,smul_eq_mul] at h0
  change (∑ i,a i*actualChartDirection (z i) 0)=0 at h0
  simp only [actualChartDirection_zero_apply,mul_one] at h0
  have h1 : ∑ i,a i•z i=0 := by
    ext j
    have H := congrArg (EuclideanSpace.proj j.succ) ha
    simp only [map_sum,map_smul,map_zero,smul_eq_mul] at H
    change (∑ i,a i*actualChartDirection (z i) j.succ)=0 at H
    simp only [actualChartDirection_succ_apply] at H
    change (EuclideanSpace.proj j) (∑ i,a i•z i)=0
    rw [map_sum]
    simpa only [map_smul,smul_eq_mul] using! H
  intro i
  exact hz.eq_zero_of_sum_eq_zero h0 h1 i (Finset.mem_univ i)

def actualSimplexBasis {d : ℕ} (z : Fin (d+1)→DVec d) (hz : AffineIndependent ℝ z) :
    Module.Basis (Fin (d+1)) ℝ (DVec (d+1)) :=
  Module.Basis.mk (actualLiftedSimplex_independent z hz)
    ((actualLiftedSimplex_independent z hz).span_eq_top_of_card_eq_finrank
      (by simp [finrank_euclideanSpace_fin])).ge

lemma actualSimplexBasis_apply {d : ℕ} (z : Fin (d+1)→DVec d) (hz : AffineIndependent ℝ z)
    (i : Fin (d+1)) : actualSimplexBasis z hz i=actualChartDirection (z i) := by
  unfold actualSimplexBasis
  exact Module.Basis.mk_apply _ _ _

def actualSimplexMatrix {d : ℕ} (z : Fin (d+1)→DVec d) (hz : AffineIndependent ℝ z) :
    ActualLinearChange (d+1) :=
  (EuclideanSpace.equiv (Fin (d+1)) ℝ).trans
    ((actualSimplexBasis z hz).equivFun.symm.toContinuousLinearEquiv)

lemma actualSimplexMatrix_basis {d : ℕ} (z : Fin (d+1)→DVec d) (hz : AffineIndependent ℝ z)
    (i : Fin (d+1)) : actualSimplexMatrix z hz (EuclideanSpace.single i 1)=actualChartDirection (z i) := by
  change (actualSimplexBasis z hz).equivFun.symm (fun j=>EuclideanSpace.single i (1:ℝ) j)=_
  rw [show (fun j=>EuclideanSpace.single i (1:ℝ) j)=Pi.single i 1 by funext j; simp [PiLp.single_apply,Pi.single_apply],
    Basis.equivFun_symm_single,actualSimplexBasis_apply]

def actualSimplexCoordinates {d : ℕ} (z : Fin (d+1)→DVec d) (hz : AffineIndependent ℝ z) :
    ActualLinearChange (d+1) := actualAdjointChange (actualSimplexMatrix z hz)

/-- The actual invertible frequency map has exactly the lifted-vertex
pairings as coordinates, not just a formal invertibility assumption. -/
lemma actualSimplexCoordinates_apply {d : ℕ} (z : Fin (d+1)→DVec d) (hz : AffineIndependent ℝ z)
    (ξ : DVec (d+1)) (i : Fin (d+1)) :
    actualSimplexCoordinates z hz ξ i=actualChartEval ξ (z i) := by
  have H := ContinuousLinearMap.adjoint_inner_left (actualSimplexMatrix z hz : DVec (d+1)→L[ℝ]DVec (d+1))
    (EuclideanSpace.single i 1) ξ
  change inner ℝ (actualSimplexCoordinates z hz ξ) (EuclideanSpace.single i 1) =
    inner ℝ ξ (actualSimplexMatrix z hz (EuclideanSpace.single i 1)) at H
  rw [actualSimplexMatrix_basis,EuclideanSpace.inner_single_right,← actualChartEval_eq_inner] at H
  simpa using! H

def actualMarcinkiewiczSymbol {n : ℕ} (A : ℝ) (m : (Fin n→ℝ)→ℂ)
    (hm : ActualMarcinkiewiczCondition n A m) : ActualSymbol n where
  m ξ := m (fun i=>ξ i)
  C := A
  measurable := hm.1.comp (EuclideanSpace.equiv (Fin n) ℝ).continuous.measurable
  bound ξ := hm.2.1 _

/-- The specific external local theorem needed in the paper, expressed
on actual completed L² multipliers and the actual C^n/distinct-derivative
hypothesis. It remains an external input, not an axiom or claimed proof. -/
def ActualHonzikLocalBound (n : ℕ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ {Q : Type} [Fintype Q]
    (A : ℝ) (m : Q→(Fin n→ℝ)→ℂ) (hm : ∀ a,ActualMarcinkiewiczCondition n A (m a))
    (u : ActualL2 n),
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier (actualMarcinkiewiczSymbol A (m a) (hm a)) u x‖ₑ)≤
      ENNReal.ofReal (C*A*(Real.log (2+(Fintype.card Q:ℝ)))^((n:ℝ)/2))*ENNReal.ofReal ‖u‖

/-- Actual local Mikhlin family bound from precisely the external Honzík
local Marcinkiewicz theorem. The proof includes the true simplex
coordinate construction, determinant-normalized physical conjugacy,
and actual derivative hypotheses. Uniform in simplex shape. -/
theorem actualSimplexLocalFamily_from_Honzik {d : ℕ} (hHon : ActualHonzikLocalBound (d+1)) :
    ∃ C : ℝ,0<C ∧ ∀ {Q : Type} [Fintype Q]
    (z : Fin (d+1)→DVec d) (hz : AffineIndependent ℝ z)
    (lam : Q→Fin (d+1)→ℝ) (hlam : ∀ a i,0≤lam a i) (hsum : ∀ a,∑ i,lam a i=1)
    (A : ℝ) (hA : 0≤A) (m : Q→ℝ→ℂ) (hm : ∀ a,ActualMikhlinCondition (d+1) A (m a))
    (u : ActualL2 (d+1)),
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier
      (actualSimplexPullback z (lam a) (hlam a) (hsum a) A (m a) (hm a)) u x‖ₑ) ≤
      ENNReal.ofReal (C*A*(Real.log (2+(Fintype.card Q:ℝ)))^(((d+1:ℕ):ℝ)/2))*ENNReal.ofReal ‖u‖ := by
  obtain ⟨C,hC,hLocal⟩ := hHon
  refine ⟨C,hC,?_⟩
  intro Q inst z hz lam hlam hsum A hA m hm u
  let f (a : Q) := actualSimplexLocal (lam a) (m a)
  have hM (a : Q) : ActualMarcinkiewiczCondition (d+1) A (f a) :=
    actualSimplexLocal_Marcinkiewicz (hlam a) (hsum a) (hm a)
  let s (a : Q) := actualMarcinkiewiczSymbol A (f a) (hM a)
  let B := actualSimplexCoordinates z hz
  have H := actual_symbol_family_coordinate_bound_L2 B s
    (C*A*(Real.log (2+(Fintype.card Q:ℝ)))^(((d+1:ℕ):ℝ)/2)) (by
      have hL : 0≤Real.log (2+(Fintype.card Q:ℝ)) := Real.log_nonneg (by linarith [show 0≤(Fintype.card Q:ℝ) by positivity])
      exact mul_nonneg (mul_nonneg hC.le hA) (Real.rpow_nonneg hL _))
    (hLocal A f hM) u
  have hEq (a : Q) : actualFourierMultiplier (actualSimplexPullback z (lam a) (hlam a) (hsum a) A (m a) (hm a)) u =
      actualFourierMultiplier (actualPulledSymbol B (s a)) u := by
    apply actualFourierMultiplier_congr
    intro ξ
    change actualSimplexLocal (lam a) (m a) (fun i=>actualChartEval ξ (z i)) =
      actualSimplexLocal (lam a) (m a) (fun i=>B ξ i)
    unfold B
    simp_rw [actualSimplexCoordinates_apply]
  simp_rw [hEq]
  exact H

end
end R411

end

/-! ## R411.ActualFamilyEnvelope -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Countable actual family maximum as an extended measurable function. -/
def actualFamilyMax {n : ℕ} {Q : Type*} (F : Q→ActualL2 n) (x : DVec n) : ℝ≥0∞ :=
  ⨆ a : Q, ‖F a x‖ₑ

lemma actualFamilyMax_measurable {n : ℕ} {Q : Type*} [Countable Q] (F : Q→ActualL2 n) :
    Measurable (actualFamilyMax F) :=
  Measurable.iSup (fun a=>(Lp.stronglyMeasurable (F a)).measurable.enorm)

lemma actualOutputLp_two_square {n : ℕ} (g : DVec n→ℝ≥0∞) :
    (actualOutputLp 2 g)^2=∫⁻ x,g x^2 := by
  unfold actualOutputLp
  norm_num [ENNReal.rpow_ofNat]
  rw [← ENNReal.rpow_natCast _ 2,← ENNReal.rpow_mul]
  norm_num

lemma actualFamilyMax_finite_ae {n : ℕ} {Q : Type*} [Countable Q] (F : Q→ActualL2 n)
    (hF : actualOutputLp 2 (actualFamilyMax F)<⊤) :
    ∀ᵐ x : DVec n ∂volume, actualFamilyMax F x<⊤ := by
  have H : (∫⁻ x,(actualFamilyMax F x)^2)<⊤ := by
    rw [← actualOutputLp_two_square]
    exact ENNReal.pow_lt_top hF
  filter_upwards [ae_lt_top ((actualFamilyMax_measurable F).pow_const 2) H.ne] with x hx
  by_contra h
  rw [not_lt,top_le_iff] at h
  simp [h] at hx

lemma actualFamilyMax_real_norm {n : ℕ} {Q : Type*} [Countable Q] (F : Q→ActualL2 n)
    (hF : actualOutputLp 2 (actualFamilyMax F)<⊤) :
    eLpNorm (fun x=>(actualFamilyMax F x).toReal) 2 volume =
      actualOutputLp 2 (actualFamilyMax F) := by
  unfold actualOutputLp
  have hm : AEStronglyMeasurable (fun x : DVec n => (actualFamilyMax F x).toReal) volume :=
    (ENNReal.measurable_toReal.comp (actualFamilyMax_measurable F)).aestronglyMeasurable
  rw [raw_two_eq hm,eLpNorm']
  norm_num [ENNReal.rpow_ofNat]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [actualFamilyMax_finite_ae F hF] with x hx
  rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hx.ne]

lemma actualFamilyMax_real_memLp {n : ℕ} {Q : Type*} [Countable Q] (F : Q→ActualL2 n)
    (hF : actualOutputLp 2 (actualFamilyMax F)<⊤) :
    MemLp (fun x=>(actualFamilyMax F x).toReal) 2 volume := by
  apply (memLp_iff_eLpNorm_of_pos (by norm_num : (0:ℝ≥0∞) < 2)).mpr
  rw [actualFamilyMax_real_norm F hF]
  exact hF

def actualFamilyEnvelopeLp {n : ℕ} {Q : Type*} [Countable Q] (F : Q→ActualL2 n)
    (hF : actualOutputLp 2 (actualFamilyMax F)<⊤) : ActualRealL2 n :=
  (actualFamilyMax_real_memLp F hF).toLp (fun x=>(actualFamilyMax F x).toReal)

lemma actualFamilyEnvelopeLp_norm {n : ℕ} {Q : Type*} [Countable Q] (F : Q→ActualL2 n)
    (hF : actualOutputLp 2 (actualFamilyMax F)<⊤) :
    ‖actualFamilyEnvelopeLp F hF‖=(actualOutputLp 2 (actualFamilyMax F)).toReal := by
  rw [actualFamilyEnvelopeLp,Lp.norm_toLp,actualFamilyMax_real_norm F hF]

lemma actualFamilyEnvelopeLp_majorizes {n : ℕ} {Q : Type*} [Countable Q] (F : Q→ActualL2 n)
    (hF : actualOutputLp 2 (actualFamilyMax F)<⊤) (a : Q) :
    ∀ᵐ x : DVec n ∂volume, ‖F a x‖≤actualFamilyEnvelopeLp F hF x := by
  filter_upwards [(actualFamilyMax_real_memLp F hF).coeFn_toLp,actualFamilyMax_finite_ae F hF] with x h1 hx
  change actualFamilyEnvelopeLp F hF x=(actualFamilyMax F x).toReal at h1
  rw [h1]
  have H := ENNReal.toReal_mono hx.ne (le_iSup (fun a : Q=>‖F a x‖ₑ) a)
  simpa [actualFamilyMax,← ofReal_norm] using! H

/-- Actual real L² envelope from any proved maximal-family bound. This
discharges the local-envelope representation in the abstract telescope. -/
theorem actualFamilyEnvelope_of_bound {n : ℕ} {Q : Type*} [Countable Q]
    (m : Q→ActualSymbol n) (K : ℝ) (hK : 0≤K)
    (h : ∀ u : ActualL2 n, actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier (m a) u x‖ₑ)≤
      ENNReal.ofReal K*ENNReal.ofReal ‖u‖) :
    ∃ env : ActualL2 n→ActualRealL2 n,
      (∀ u,‖env u‖≤K*‖u‖) ∧
      ∀ a u,∀ᵐ x : DVec n ∂volume, ‖actualFourierMultiplier (m a) u x‖≤env u x := by
  let F (u : ActualL2 n) (a : Q) := actualFourierMultiplier (m a) u
  have hF (u : ActualL2 n) : actualOutputLp 2 (actualFamilyMax (F u))<⊤ :=
    (h u).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  refine ⟨fun u=>actualFamilyEnvelopeLp (F u) (hF u),?_,?_⟩
  · intro u
    rw [actualFamilyEnvelopeLp_norm]
    have H := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (h u)
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hK,ENNReal.toReal_ofReal (norm_nonneg u)] using! H
  · exact fun a u=>actualFamilyEnvelopeLp_majorizes (F u) (hF u) a

end
end R411

end

/-! ## R411.ActualFamilyUnion -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Exact finite union of actual local maximal-family bounds. Every label
belongs to one actual subfamily; squared sup is bounded by the sum of
subfamily squared sup. This handles empty subfamilies as zero. -/
theorem actualFamily_union_L2 {n : ℕ} {Q S : Type*} [Fintype Q] [Fintype S]
    (group : Q→S) (m : Q→ActualSymbol n) (K : ℝ) (hK : 0≤K)
    (h : ∀ s : S,∀ u : ActualL2 n,
      actualOutputLp 2 (fun x=>⨆ a : {a : Q //group a=s},
        ‖actualFourierMultiplier (m a.val) u x‖ₑ)≤ENNReal.ofReal K*ENNReal.ofReal ‖u‖)
    (u : ActualL2 n) :
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier (m a) u x‖ₑ)≤
      ENNReal.ofReal (Real.sqrt (Fintype.card S:ℝ)*K)*ENNReal.ofReal ‖u‖ := by
  let g (s : S) (x : DVec n) := ⨆ a : {a : Q //group a=s},‖actualFourierMultiplier (m a.val) u x‖ₑ
  let F (x : DVec n) := ⨆ a : Q,‖actualFourierMultiplier (m a) u x‖ₑ
  have hg (s : S) : Measurable (g s) := by
    change Measurable (actualFamilyMax (fun a : {a : Q // group a=s}=>actualFourierMultiplier (m a.val) u))
    exact actualFamilyMax_measurable _
  have H0 (x : DVec n) : (F x)^2≤∑ s : S,(g s x)^2 := by
    rcases isEmpty_or_nonempty Q with hQ|hQ
    · simp [F]
    · unfold F
      rw [ENNReal.iSup_pow]
      apply iSup_le
      intro a
      have H : ‖actualFourierMultiplier (m a) u x‖ₑ≤g (group a) x :=
        le_iSup (fun c : {c : Q //group c=group a}=>‖actualFourierMultiplier (m c.val) u x‖ₑ) ⟨a,rfl⟩
      have H' : ‖actualFourierMultiplier (m a) u x‖ₑ^2≤(g (group a) x)^2 := pow_le_pow_left H 2
      exact H'.trans
        (Finset.single_le_sum (f:=fun s=>(g s x)^2) (fun _ _=>zero_le) (Finset.mem_univ (group a)))
  have H (s : S) : (∫⁻ x,(g s x)^2)≤ENNReal.ofReal (K*‖u‖)^2 := by
    have H' : (actualOutputLp 2 (g s))^2≤(ENNReal.ofReal K*ENNReal.ofReal ‖u‖)^2 := pow_le_pow_left (h s u) 2
    rw [actualOutputLp_two_square,← ENNReal.ofReal_mul hK] at H'
    exact H'
  have HB : (∫⁻ x,(F x)^2)≤((Fintype.card S:ℕ):ℝ≥0∞)*(ENNReal.ofReal (K*‖u‖))^2 := by
    refine (lintegral_mono H0).trans ?_
    rw [lintegral_finsetSum _ (fun s _=>(hg s).pow_const 2)]
    exact (Finset.sum_le_sum (fun s _=>H s)).trans_eq (by simp [nsmul_eq_mul])
  have HE : ((Fintype.card S:ℕ):ℝ≥0∞)*(ENNReal.ofReal (K*‖u‖))^2 =
      ENNReal.ofReal ((Real.sqrt (Fintype.card S:ℝ)*K*‖u‖)^2) := by
    rw [show Real.sqrt (Fintype.card S:ℝ)*K*‖u‖=Real.sqrt (Fintype.card S:ℝ)*(K*‖u‖) by ring,
      mul_pow,Real.sq_sqrt (by positivity),ENNReal.ofReal_mul (show 0≤(Fintype.card S:ℝ) by positivity),
      ENNReal.ofReal_natCast,ENNReal.ofReal_pow (mul_nonneg hK (norm_nonneg u))]
  rw [HE] at HB
  have Hhalf := ENNReal.rpow_le_rpow HB (show 0≤(1/2:ℝ) by norm_num)
  have hSqrt (a : ℝ) (ha : 0≤a) : ENNReal.ofReal (a^2)^(1/2:ℝ)=ENNReal.ofReal a := by
    rw [ENNReal.ofReal_pow ha,← ENNReal.rpow_natCast (ENNReal.ofReal a) 2,← ENNReal.rpow_mul]
    norm_num
  rw [hSqrt _ (by positivity),ENNReal.ofReal_mul (by positivity)] at Hhalf
  change actualOutputLp 2 F≤_
  rw [actualOutputLp]
  norm_num [ENNReal.rpow_ofNat]
  simpa only [Lp.eNorm_def,Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top u).ne,←ENNReal.ofReal_mul (Real.sqrt_nonneg _),mul_assoc] using! Hhalf

/-- Bounded union of actual simplex-local Mikhlin families. The sole
analytic input is the true local Honzik maximal result on coordinate
Marcinkiewicz symbols; all simplex coordinate changes and finite union
norm estimates are already formalized. -/
theorem actualSimplexUnion_from_Honzik {d : ℕ} (hHon : ActualHonzikLocalBound (d+1)) :
    ∃ C : ℝ,0<C ∧ ∀ {Q S : Type} [Fintype Q] [Fintype S]
    (group : Q→S) (z : S→Fin (d+1)→DVec d) (hz : ∀ s,AffineIndependent ℝ (z s))
    (lam : Q→Fin (d+1)→ℝ) (hlam : ∀ a i,0≤lam a i) (hsum : ∀ a,∑ i,lam a i=1)
    (A : ℝ) (hA : 0≤A) (m : Q→ℝ→ℂ) (hm : ∀ a,ActualMikhlinCondition (d+1) A (m a))
    (M : ℝ) (hM : (Fintype.card Q:ℝ)≤M) (u : ActualL2 (d+1)),
    actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier
      (actualSimplexPullback (z (group a)) (lam a) (hlam a) (hsum a) A (m a) (hm a)) u x‖ₑ) ≤
      ENNReal.ofReal (Real.sqrt (Fintype.card S:ℝ)*C*A*(Real.log (2+M))^(((d+1:ℕ):ℝ)/2))*ENNReal.ofReal ‖u‖ := by
  obtain ⟨C,hC,hLocal⟩ := actualSimplexLocalFamily_from_Honzik hHon
  refine ⟨C,hC,?_⟩
  intro Q S instQ instS group z hz lam hlam hsum A hA m hm M hM u
  let symbols (a : Q) := actualSimplexPullback (z (group a)) (lam a) (hlam a) (hsum a) A (m a) (hm a)
  let K := C*A*(Real.log (2+M))^(((d+1:ℕ):ℝ)/2)
  have hM0 : 0≤M := (Nat.cast_nonneg _).trans hM
  have hLog : 0≤Real.log (2+M) := Real.log_nonneg (by linarith)
  have hK : 0≤K := mul_nonneg (mul_nonneg hC.le hA) (Real.rpow_nonneg hLog _)
  have HB (s : S) (v : ActualL2 (d+1)) :
      actualOutputLp 2 (fun x=>⨆ a : {a : Q //group a=s},‖actualFourierMultiplier (symbols a.val) v x‖ₑ)≤
        ENNReal.ofReal K*ENNReal.ofReal ‖v‖ := by
    have H := hLocal (z s) (hz s) (fun a : {a : Q //group a=s}=>lam a.val)
      (fun a=>hlam a.val) (fun a=>hsum a.val) A hA (fun a=>m a.val) (fun a=>hm a.val) v
    have hc0 : (Fintype.card {a : Q //group a=s}:ℝ)≤(Fintype.card Q:ℝ) := by
      exact_mod_cast Fintype.card_subtype_le (fun a : Q=>group a=s)
    have hc := hc0.trans hM
    have hlog' : Real.log (2+(Fintype.card {a : Q //group a=s}:ℝ))≤Real.log (2+M) :=
      Real.log_le_log (by positivity) (by linarith)
    have hp : (Real.log (2+(Fintype.card {a : Q //group a=s}:ℝ)))^(((d+1:ℕ):ℝ)/2)≤
        (Real.log (2+M))^(((d+1:ℕ):ℝ)/2) :=
      Real.rpow_le_rpow (Real.log_nonneg (by linarith [show 0≤(Fintype.card {a : Q //group a=s}:ℝ) by positivity])) hlog' (by positivity)
    have HE (a : {a : Q //group a=s}) :
      actualFourierMultiplier (symbols a.val) v =
        actualFourierMultiplier (actualSimplexPullback (z s) (lam a.val) (hlam a.val) (hsum a.val) A (m a.val) (hm a.val)) v := by
      apply actualFourierMultiplier_congr
      intro ξ
      unfold symbols
      simp [a.property]
    simp_rw [HE]
    exact H.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp (mul_nonneg hC.le hA))) _)
  have H := actualFamily_union_L2 group symbols K hK HB u
  convert H using 2
  unfold K
  ring

end
end R411

end
