module
public import R587.ActualFreeResolventScalar
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter
open scoped CStarAlgebra ComplexOrder Topology

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem freeResolventDeficit_hasDerivAt (τ:RealTracialState A){D:A}(hD:0≤D)
    {t:ℝ}(ht:0<t):
    HasDerivAt (freeResolventDeficit τ D)
      (-(∫ x:spectrum ℝ D,(x:ℝ)/(t+x)^2 ∂tracialSpectralMeasure τ D hD.isSelfAdjoint)) t:=by
  let μ:=tracialSpectralMeasure τ D hD.isSelfAdjoint
  let F:ℝ→spectrum ℝ D→ℝ:=fun s x=>(x:ℝ)/(s+x)
  let F':ℝ→spectrum ℝ D→ℝ:=fun s x=> -(x:ℝ)/(s+x)^2
  have hX:Continuous (fun x:spectrum ℝ D=>(x:ℝ)):=continuous_subtypeVal
  have hX₀:∀x:spectrum ℝ D,0≤(x:ℝ):=fun x=>spectrum_nonneg_of_nonneg hD x.property
  have hXb:∀x:spectrum ℝ D,(x:ℝ)≤‖D‖:=fun x=>
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem x.property)
  have hcont:∀s:ℝ,0 < s → Continuous (F s):=fun s hs=>
    hX.div (continuous_const.add hX) (fun x=>(by linarith [hX₀ x]:0<s+(x:ℝ)).ne')
  have hmeas:∀ᶠ s in 𝓝 t,AEStronglyMeasurable (F s) μ:=
    (show ∀ᶠ s:ℝ in 𝓝 t,0<s from Ioi_mem_nhds ht).mono (fun s hs=>(hcont s hs).aestronglyMeasurable)
  have hInt:Integrable (F t) μ:=(hcont t ht).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h'cont:Continuous (F' t):=
    hX.neg.div ((continuous_const.add hX).pow 2) (fun x=>pow_ne_zero 2 (by linarith [hX₀ x]))
  have hBound:∀ᵐ x ∂μ,∀s∈Ioi (t/2),‖F' s x‖≤‖D‖/(t/2)^2:=by
    refine Eventually.of_forall (fun x s hs=>?_)
    have hs':0<s:=by have :t/2<s:=hs;linarith
    have hsp:0<s+(x:ℝ):=by linarith [hX₀ x]
    unfold F'
    rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (hX₀ x),abs_of_nonneg (sq_nonneg _)]
    calc
      _≤‖D‖/(s+(x:ℝ))^2:=div_le_div_of_nonneg_right (hXb x) (by positivity)
      _≤_:=div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by have :t/2<s:=hs;linarith [hX₀ x]) 2)
  have hDiff:∀ᵐ x ∂μ,∀s∈Ioi (t/2),HasDerivAt (fun s=>F s x) (F' s x) s:=by
    refine Eventually.of_forall (fun x s hs=>?_)
    have hden:0<s+(x:ℝ):=by have :t/2<s:=hs;linarith [hX₀ x]
    have H:= (hasDerivAt_const s (x:ℝ)).div ((hasDerivAt_id s).add_const (x:ℝ)) hden.ne'
    have he:((fun x₁:ℝ=>(x:ℝ))/(fun x₁=>id x₁+(x:ℝ)))=(fun s=>F s x):=by
      funext v
      rfl
    rw [he] at H
    simpa only [F',id_eq,zero_mul,zero_sub,mul_one] using H
  have H:HasDerivAt (fun s=>∫ x,F s x ∂μ) (∫ x,F' t x ∂μ) t:=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds (by linarith : t/2<t))
      hmeas hInt h'cont.aestronglyMeasurable hBound (integrable_const _) hDiff).2
  have hEq:freeResolventDeficit τ D=ᶠ[𝓝 t] fun s=>∫ x,F s x ∂μ:=
    (show ∀ᶠ s:ℝ in 𝓝 t,0<s from Ioi_mem_nhds ht).mono (fun s hs=>freeResolventDeficit_integral τ hD hs)
  have hE:(∫ x,F' t x ∂μ)=-(∫ x:spectrum ℝ D,(x:ℝ)/(t+x)^2 ∂μ):=by
    simp only [F',neg_div,integral_neg]
  rw [←hE]
  exact H.congr_of_eventuallyEq hEq

/-- Differential form of the actual free resolvent increase after
inversion of the real scale parameter. -/
theorem free_resolvent_deficit_step (τ:RealTracialState A){P Q:StarSubalgebra ℂ A}
    (hP:IsClosed (P:Set A))(H:CenteredPairRelations τ P Q)
    {D B:A}(hDP:D∈P)(hBQ:B∈Q)(hD:0≤D)(hB:0≤B)(hBmean:τ B=1)
    {K t:ℝ}(hK:1≤K)(hBK:B≤K•1)(ht:0<t):
    let E:=freeSqrt D*B*freeSqrt D
    (τ ((B-1)^2)/K)*freeResolventDeficit τ D t*(-t*deriv (freeResolventDeficit τ D) t)≤
      freeResolventDeficit τ D t-freeResolventDeficit τ E t:=by
  dsimp only
  have HS:=free_resolvent_trace_step τ hP H hDP hBQ hD hB hBmean hK hBK (inv_nonneg.mpr ht.le)
  dsimp only at HS
  rw [←freeResolventDeficit_value τ hD ht,freeResolventDeficit_derivative_value τ hD ht] at HS
  rw [(freeResolventDeficit_hasDerivAt τ hD ht).deriv]
  unfold freeResolventDeficit at HS ⊢
  nlinarith only [HS]

end R587
