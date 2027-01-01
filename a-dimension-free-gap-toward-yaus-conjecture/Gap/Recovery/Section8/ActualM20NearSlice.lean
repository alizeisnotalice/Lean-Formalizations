module
public import Gap.Recovery.Section8.ActualM20WeakPrimitiveValue
public import Gap.Recovery.Section8.ActualM20WeakSliceDualTrace
public import Gap.Recovery.Section8.ActualM20ScalarHeatJoint
public import Gap.Core.Rough.Physical
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Rough Components
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}
set_option maxHeartbeats 2400000 in
theorem actual_M20_near_slice (B:Transport.Range Q c C T){r L:ℝ}(hr:r∈Ioc 0 1)(hL:0≤L)
    (B':Transport.Range Q (c*Real.exp (-L)) (C*Real.exp L) T)
    {Y:ℝ→Amb n→ℝ}(hY:Measurable (Function.uncurry Y))(hBand:centralSource Q c C T Y)(hFin:sourceCost Q T Y≠⊤)
    (N:ℝ→ℝ)(hDual:∀ᵐ t∂logTime T,0≤N t∧DualBound t (ρ*Y t) (N t)):
    ∀ᵐt∂logTime T,
     (∫⁻x,ENNReal.ofReal (((M20NearTimes Q c C L x).indicator
        (fun t=>integrateHeat (r*t) (weighted ρ) (Y t) x) t)^2)∂Q.law)≤
     ENNReal.ofReal (4*(s*massConstant (C*Real.exp L)*r^Comparison.gainExponent/(1-Real.exp (-1)))*(N t)^2):=by
  let μ:=round n
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  obtain ⟨g,hG⟩:=Rough.borel_exists B hY.aestronglyMeasurable hBand
  have hMass:=Q.weight_bounded B.hs.le
  have hAC:μ≪τ:=Measure.absolutelyContinuous_of_le_smul p.le_weighted
  filter_upwards [Comparison.ae_time T,hDual,hG.rep,hG.source B hFin] with t ht hD hRep hg
  have hSq:Integrable (fun x=>(ρ x*g t x)^2) μ:=(slice_square B.hs hg hMass.2.2).1
  have hM:MemLp (ρ*g t) 2 μ:=(memLp_two_iff_integrable_sq (pair.1.continuous.measurable.mul (hG.slices t)).aestronglyMeasurable).mpr hSq
  let f:=hM.toLp (ρ*g t)
  have hD':DualBound t f (N t):=by
    intro Z hZ
    have hE:(∫x,f x*Z x∂μ)=∫x,(ρ*Y t) x*Z x∂μ:=by
      apply integral_congr_ae
      filter_upwards [hM.coeFn_toLp,hAC.ae_le hRep] with x hx hy
      change f x*Z x=ρ x*Y t x*Z x
      rw [show f x=ρ x*g t x from hx,hy]
    rw [hE]
    exact hD.2 Z hZ
  let U:=roundH2Value (roundPrimitiveGraphMap hn (mul_pos hr.1 ht.1).le f)
  let E:=centralBand (c*Real.exp (-L)) (C*Real.exp L) s Q.scale t
  let F:=commonBandVolumeDensity Q E
  obtain ⟨hI,hB⟩:=actual_M20_weak_slice_dual_trace hn Q B' ht hr hD.1 f hD'
  have hU:U=ᵐ[μ]fun x=>integrateHeat (r*t) τ (Y t) x:=by
    refine (actual_M20_weak_primitive_value hn (mul_pos hr.1 ht.1) hM).trans ?_
    apply ae_of_all
    intro x
    unfold integrateHeat
    apply integral_congr_ae
    apply ae_of_all
    intro l
    dsimp only
    rw [weighted_integral_eq_mul pair]
    apply integral_congr_ae
    filter_upwards [hAC.ae_le hRep] with y hy
    change kernel n l x y*(ρ y*g t y)=ρ y*(kernel n l x y*Y t y)
    rw [hy];ring
  have hEmeas:MeasurableSet E:=band_measurable Q B.hs.le _ _ _
  have hE':∀x,‖x‖=Real.sqrt n→(t∈M20NearTimes Q c C L x↔x∈E):=fun x hx=>M20_near_band_iff B hL ht hx
  have hNear:(∫⁻x,ENNReal.ofReal (((M20NearTimes Q c C L x).indicator
        (fun t=>integrateHeat (r*t) τ (Y t) x) t)^2)∂Q.law)=
        ∫⁻x,ENNReal.ofReal (F x*(U x)^2)∂μ:=by
    have hMeas:Measurable (fun x=>ENNReal.ofReal (((M20NearTimes Q c C L x).indicator
        (fun t=>integrateHeat (r*t) τ (Y t) x) t)^2)):=((M20_near_heat_joint B r L hY).comp (measurable_const.prodMk measurable_id) |>.pow_const 2).ennreal_ofReal
    unfold CommonPhysicalSources.law
    rw [lintegral_withDensity_eq_lintegral_mul₀ hMass.2.1.aemeasurable.ennreal_ofReal hMeas.aemeasurable]
    change (∫⁻ x,ENNReal.ofReal (Q.weight x)*ENNReal.ofReal (((M20NearTimes Q c C L x).indicator (fun t=>integrateHeat (r*t) τ (Y t) x) t)^2)∂μ.withDensity (fun x=>ENNReal.ofReal (ρ x)))=_
    have he:=lintegral_withDensity_eq_lintegral_mul₀ (μ:=μ) pair.1.continuous.measurable.ennreal_ofReal.aemeasurable
      ((hMass.2.1.aemeasurable.ennreal_ofReal.mono_ac hAC).mul hMeas.aemeasurable)
    have he':(∫⁻x,ENNReal.ofReal (Q.weight x)*ENNReal.ofReal (((M20NearTimes Q c C L x).indicator (fun t=>integrateHeat (r*t) τ (Y t) x) t)^2)∂μ.withDensity (fun x=>ENNReal.ofReal (ρ x)))=
        ∫⁻x,ENNReal.ofReal (ρ x)*(ENNReal.ofReal (Q.weight x)*ENNReal.ofReal (((M20NearTimes Q c C L x).indicator (fun t=>integrateHeat (r*t) τ (Y t) x) t)^2))∂μ:=by
      simpa only [Pi.mul_apply] using he
    rw [he']
    apply lintegral_congr_ae
    filter_upwards [round_support n,hU] with x hx hUx
    have hρ:0≤ρ x:=(pair.2.2.2 x hx).1.le
    have hW:0≤Q.weight x:=hMass.1 x
    unfold F commonBandVolumeDensity
    by_cases hxE:x∈E
    · rw [indicator_of_mem hxE,indicator_of_mem ((hE' x hx).2 hxE),←hUx,←ENNReal.ofReal_mul hW,←ENNReal.ofReal_mul hρ]
      congr 1;ring
    · rw [indicator_of_notMem hxE,indicator_of_notMem (fun h=>hxE ((hE' x hx).1 h))]
      simp
  rw [hNear]
  have hNon:0≤ᵐ[μ](fun x=>F x*(U x)^2):=by
    filter_upwards [round_support n] with x hx
    unfold F commonBandVolumeDensity
    by_cases hxE:x∈E
    · rw [indicator_of_mem hxE]
      exact mul_nonneg (mul_nonneg (pair.2.2.2 x hx).1.le (hMass.1 x)) (sq_nonneg _)
    · rw [indicator_of_notMem hxE];simp
  rw [←ofReal_integral_eq_lintegral_ofReal hI hNon]
  exact ENNReal.ofReal_le_ofReal hB
end YauGap.Recovery
