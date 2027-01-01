module
public import Gap.Recovery.ActualPhaseP31WeakMultiplier
public import Gap.Recovery.WeakSingleTimeTrace
public import Gap.Angular.SobolevClipping
public import Gap.Angular.SobolevMultiplierLimit
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
/- Actual fixed weak resolvent multiplier for arbitrary H1 scalar tests.
The boundedness restriction on the test is removed by positive Fatou;
this is the genuine multiplier required by accumulated (M:23). -/
set_option maxHeartbeats 3000000 in
theorem actual_M23_unbounded_weak_multiplier {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}
    (p:RoundDensityBounds ρ)(pair:SmoothPair ρ A)
    {s δ M:ℝ}(hs:0<s)(hδ:0<δ)(hM:0≤M)
    (G:Lp ℝ 2 (weighted ρ))(hG:∀ᵐx∂weighted ρ,|G x|≤M)
    {u:Amb n→ℝ}{du:Amb n→Amb n}(hu:VolumeHOne u du):
    let F:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm G
    Integrable (fun x=>(roundH2Value F x)^2*u x^2) (weighted ρ) ∧
    Integrable (fun x=>‖roundH2Gradient F x‖^2*u x^2) (round n) ∧
    (∫x,(roundH2Value F x)^2*u x^2∂weighted ρ)+δ*s*(∫x,‖roundH2Gradient F x‖^2*u x^2∂round n)≤
    (∫x,G x^2*u x^2∂weighted ρ)+4*δ*s*M^2*(∫x,‖du x‖^2∂round n):=by
  let μ:=round n
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let F:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm G
  let f:=roundH2Value F
  let d:=roundH2Gradient F
  let w x:=ρ x*(f x)^2+δ*s*‖d x‖^2
  have hAC:=Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hw:AEStronglyMeasurable w μ:=(pair.1.continuous.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable f).pow 2)).add
    ((Lp.aestronglyMeasurable d).norm.pow 2 |>.const_mul (δ*s))
  have hw₀:0≤ᵐ[μ]w:=(round_support n).mono fun x hx=>add_nonneg (mul_nonneg (pair.2.2.2 x hx).1.le (sq_nonneg _))
    (mul_nonneg (mul_nonneg hδ.le hs.le) (sq_nonneg _))
  have hwI:Integrable w μ:=by
    obtain ⟨R,hR⟩:=norm_ae_bounded_round (round_support n) pair.1.continuous.continuousOn
    exact (((Lp.memLp f).integrable_norm_pow (p:=2) (by norm_num)).bdd_mul pair.1.continuous.aestronglyMeasurable hR |>.congr
      (ae_of_all _ fun x=>by dsimp only;rw [Real.norm_eq_abs,sq_abs,mul_comm])).add
      (((Lp.memLp d).integrable_norm_pow (p:=2) (by norm_num)).const_mul (δ*s))
  obtain ⟨U,hU,hMass,hGrad,hPoint⟩:=volumeHOne_ae_approximation hu
  have hu₂(j:ℕ):MemLp (U j) 2 μ:=memLp_roundSupport (round_support n) (hU j).continuous
  have hd₂(j:ℕ):MemLp (gradS (U j)) 2 μ:=memLp_roundSupport (round_support n) (contDiff_gradS (hU j)).continuous
  have hGm:AEStronglyMeasurable (⇑G) μ:=(Lp.aestronglyMeasurable G).mono_ac hAC
  have hGB:∀ᵐx∂μ,|G x|≤M:=hAC.ae_le hG
  have hGU(j:ℕ):MemLp (fun x=>G x*U j x) 2 μ:=memLp_round_bdd_smul hGm (hu₂ j) hGB
  have hGu:MemLp (fun x=>G x*u x) 2 μ:=memLp_round_bdd_smul hGm hu.1 hGB
  have hLP:=strongLTwo_smul_convergence (fun _:ℕ=>hGm) hGm hM (fun _=>hGB) hGB
    (ae_of_all _ fun _=>tendsto_const_nhds) hu₂ hu.1 (by simpa only [Real.norm_eq_abs,sq_abs] using hMass)
  have hGL:=sq_integral_tendsto_weighted p hGU hGu (by simpa only [smul_eq_mul] using hLP)
  have hGUτ(j:ℕ):MemLp (fun x=>G x*U j x) 2 τ:=(hGU j).of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hGuτ:MemLp (fun x=>G x*u x) 2 τ:=hGu.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hRhs:=tendsto_toLp_of_norm_sq_difference hGUτ hGuτ hGL
  have hRhs₁:Tendsto (fun j=>∫x,G x^2*U j x^2∂τ) atTop (𝓝 (∫x,G x^2*u x^2∂τ)):=by
    have he(j:ℕ):‖(hGUτ j).toLp _‖^2=∫x,G x^2*U j x^2∂τ:=by
      rw [norm_sq_toLp]
      apply integral_congr_ae
      exact ae_of_all _ fun x=>by dsimp only;rw [Real.norm_eq_abs,sq_abs,mul_pow]
    have he₀:‖hGuτ.toLp _‖^2=∫x,G x^2*u x^2∂τ:=by
      rw [norm_sq_toLp]
      apply integral_congr_ae
      exact ae_of_all _ fun x=>by dsimp only;rw [Real.norm_eq_abs,sq_abs,mul_pow]
    simpa only [he,he₀] using hRhs.norm.pow 2
  have hGradLim:=tendsto_toLp_of_norm_sq_difference hd₂ hu.2.1 hGrad
  have hRhs₂:Tendsto (fun j=>∫x,‖gradS (U j) x‖^2∂μ) atTop (𝓝 (∫x,‖du x‖^2∂μ)):=by
    simpa only [norm_sq_toLp] using hGradLim.norm.pow 2
  let C j:ℝ:=(∫x,G x^2*U j x^2∂τ)+4*δ*s*M^2*(∫x,‖gradS (U j) x‖^2∂μ)
  let C₀:ℝ:=(∫x,G x^2*u x^2∂τ)+4*δ*s*M^2*(∫x,‖du x‖^2∂μ)
  have hCL:Tendsto C atTop (𝓝 C₀):=hRhs₁.add (hRhs₂.const_mul _)
  have hC₀:0≤C₀:=add_nonneg (integral_nonneg fun _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (by positivity) (integral_nonneg fun _=>sq_nonneg _))
  have hBound (j:ℕ):Integrable (fun x=>w x*‖U j x‖^2) μ∧(∫x,w x*‖U j x‖^2∂μ)≤C j:=by
    obtain ⟨R,hR⟩:=norm_ae_bounded_round (round_support n) (hU j).continuous.continuousOn
    have hR₀:0≤max R 0:=le_max_right _ _
    have hUB:∀ᵐx∂μ,|U j x|≤max R 0:=hR.mono fun _ h=>h.trans (le_max_left _ _)
    have hH:VolumeHOne (U j) (gradS (U j)):=⟨hu₂ j,hd₂ j,fun _=>U j,fun _=>hU j,by simp,by simp⟩
    have hB:=physical_graph_resolvent_scalar_multiplier hn p pair hs hδ hM hR₀ G hG hH hUB
    have hI:Integrable (fun x=>w x*‖U j x‖^2) μ:=hwI.mul_bdd ((hU j).continuous.norm.pow 2).aestronglyMeasurable
      ((hUB).mono fun _ h=>by rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2)
    refine ⟨hI,?_⟩
    have hi₁:Integrable (fun x=>ρ x*f x^2*U j x^2) μ:=by
      apply hI.mono' ((pair.1.continuous.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable f).pow 2)).mul ((hU j).continuous.aestronglyMeasurable.pow 2))
      filter_upwards [round_support n] with x hx
      have hρ:= (pair.2.2.2 x hx).1.le
      simp only [Pi.mul_apply,Pi.pow_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hρ (sq_nonneg _)) (sq_nonneg _)),Real.norm_eq_abs,sq_abs]
      unfold w
      nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hδ.le hs.le) (sq_nonneg (‖d x‖))) (sq_nonneg (U j x))]
    have hi₂:Integrable (fun x=>δ*s*(‖d x‖^2*U j x^2)) μ:=by
      apply hI.mono' ((Lp.aestronglyMeasurable d).norm.pow 2 |>.mul ((hU j).continuous.aestronglyMeasurable.pow 2) |>.const_mul (δ*s))
      filter_upwards [round_support n] with x hx
      have hρ:0≤ρ x:=(pair.2.2.2 x hx).1.le
      simp only [Pi.mul_apply,Pi.pow_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hδ.le hs.le) (mul_nonneg (sq_nonneg _) (sq_nonneg _))),Real.norm_eq_abs,sq_abs]
      unfold w
      nlinarith only [mul_nonneg (mul_nonneg hρ (sq_nonneg (f x))) (sq_nonneg (U j x))]
    have he:(∫x,w x*‖U j x‖^2∂μ)= (∫x,f x^2*U j x^2∂τ)+δ*s*(∫x,‖d x‖^2*U j x^2∂μ):=by
      rw [weighted_integral_eq_mul pair,←integral_const_mul,←integral_add (hi₁.congr (ae_of_all _ fun x=>by ring)) hi₂]
      apply integral_congr_ae
      exact ae_of_all _ fun x=>by dsimp only;unfold w;rw [Real.norm_eq_abs,sq_abs];ring
    rw [he]
    exact hB
  obtain ⟨hI,hE⟩:=positive_trace_ae_limit hw hw₀ hu.1.aestronglyMeasurable
    (fun j=>(hU j).continuous.aestronglyMeasurable) hPoint hC₀ hCL (fun j=>(hBound j).1) (fun j=>(hBound j).2)
  have hi₁:Integrable (fun x=>ρ x*f x^2*u x^2) μ:=by
    apply hI.mono' ((pair.1.continuous.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable f).pow 2)).mul (hu.1.aestronglyMeasurable.pow 2))
    filter_upwards [round_support n] with x hx
    have hρ:= (pair.2.2.2 x hx).1.le
    simp only [Pi.mul_apply,Pi.pow_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hρ (sq_nonneg _)) (sq_nonneg _)),Real.norm_eq_abs,sq_abs]
    unfold w
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hδ.le hs.le) (sq_nonneg (‖d x‖))) (sq_nonneg (u x))]
  have hi₂:Integrable (fun x=>δ*s*(‖d x‖^2*u x^2)) μ:=by
    apply hI.mono' ((Lp.aestronglyMeasurable d).norm.pow 2 |>.mul (hu.1.aestronglyMeasurable.pow 2) |>.const_mul (δ*s))
    filter_upwards [round_support n] with x hx
    have hρ:= (pair.2.2.2 x hx).1.le
    simp only [Pi.mul_apply,Pi.pow_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hδ.le hs.le) (mul_nonneg (sq_nonneg _) (sq_nonneg _))),Real.norm_eq_abs,sq_abs]
    unfold w
    nlinarith only [mul_nonneg (mul_nonneg hρ (sq_nonneg (f x))) (sq_nonneg (u x))]
  have hi₂':Integrable (fun x=>‖d x‖^2*u x^2) μ:=by
    apply (hi₂.const_mul (δ*s)⁻¹).congr
    exact ae_of_all _ fun x=>by dsimp only;rw [←mul_assoc,inv_mul_cancel₀ (mul_pos hδ hs).ne',one_mul]
  have hi₁':Integrable (fun x=>f x^2*u x^2) τ:=by
    unfold τ weighted
    rw [integrable_withDensity_iff_integrable_smul' pair.1.continuous.measurable.ennreal_ofReal (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
    apply hi₁.congr
    filter_upwards [round_support n] with x hx
    rw [ENNReal.toReal_ofReal (pair.2.2.2 x hx).1.le,smul_eq_mul]
    ring
  have he:(∫x,w x*‖u x‖^2∂μ)= (∫x,f x^2*u x^2∂τ)+δ*s*(∫x,‖d x‖^2*u x^2∂μ):=by
    rw [weighted_integral_eq_mul pair,←integral_const_mul,←integral_add (hi₁.congr (ae_of_all _ fun x=>by ring)) hi₂]
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by dsimp only;unfold w;rw [Real.norm_eq_abs,sq_abs];ring
  rw [he] at hE
  exact ⟨hi₁',hi₂',hE⟩
end YauGap.Recovery
