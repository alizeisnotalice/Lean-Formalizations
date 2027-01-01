module
public import Gap.Recovery.Section8.ActualM20WeakPrimitiveValue
public import Gap.Recovery.Section8.ActualM20ScalarHeatJoint
public import Gap.Core.Rough.Physical
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Rough Components
open scoped ENNReal ContDiff Topology InnerProductSpace Interval
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}
set_option maxHeartbeats 1900000 in
theorem M20_scalar_physical_heat_eq (p:RoundDensityBounds ρ)(pair:SmoothPair ρ A) {g y:Amb n→ℝ}(he:g=ᵐ[weighted ρ]y)(l:ℝ)(x:Amb n):
    (∫ z,kernel n l x z • (ρ*g) z∂round n)=∫z,kernel n l x z•y z∂weighted ρ:=by
  rw [weighted_integral_eq_mul pair]
  apply integral_congr_ae
  filter_upwards [(Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le he] with z hz
  change kernel n l x z*(ρ z*g z)=ρ z*(kernel n l x z*y z)
  rw [hz];ring

theorem actual_M20_scalar_annulus_difference_at (B:Transport.Range Q c C T){h β:ℝ}(hh:h∈Ioc 0 1)(hβ:β∈Ioc 0 h)
    {Y:ℝ→Amb n→ℝ}(hY:Measurable (Function.uncurry Y))(hBand:centralSource Q c C T Y)(hFin:sourceCost Q T Y≠⊤):
    ∀ᵐ t∂logTime T,∀ᵐx∂round n,
      integrateHeat (h*t) (weighted ρ) (Y t) x-integrateHeat (β*t) (weighted ρ) (Y t) x=
      ∫l in β*t..h*t,∫z,kernel n l x z•Y t z∂weighted ρ:=by
  obtain ⟨g,hG⟩:=Rough.borel_exists B hY.aestronglyMeasurable hBand
  have hMass:=Q.weight_bounded B.hs.le
  filter_upwards [Comparison.ae_time T,hG.rep,hG.source B hFin] with t ht hRep hg
  have hSq:Integrable (fun x=>(ρ x*g t x)^2) (round n):=(slice_square B.hs hg hMass.2.2).1
  have hM:MemLp (ρ*g t) 2 (round n):=(memLp_two_iff_integrable_sq (pair.1.continuous.measurable.mul (hG.slices t)).aestronglyMeasurable).mpr hSq
  let f:=hM.toLp (ρ*g t)
  have hLo:0<β*t:=mul_pos hβ.1 ht.1
  have hHi:0<h*t:=mul_pos hh.1 ht.1
  have hLH:β*t≤h*t:=mul_le_mul_of_nonneg_right hβ.2 ht.1.le
  obtain ⟨Z,hZ,hGZ,hZE⟩:=phase_primitive_graph_difference_value hn hLo hLH hM
  let U:=roundH2Value (roundPrimitiveGraphMap hn hHi.le f)
  let V:=roundH2Value (roundPrimitiveGraphMap hn hLo.le f)
  have hUV:U-V=ᵐ[round n]Z:=by
    have he:U-V=roundH2Value (smoothRoundH2 (round n) (round_support n) Z hZ):=by
      unfold U V
      rw [←map_sub,hGZ]
    rw [he]
    exact (memLp_roundSupport (round_support n) hZ.continuous).coeFn_toLp
  have hUE:U=ᵐ[round n]fun x=>integrateHeat (h*t) (weighted ρ) (Y t) x:=by
    refine (actual_M20_weak_primitive_value hn hHi hM).trans ?_
    exact ae_of_all _ fun x=>integral_congr_ae (ae_of_all _ fun l=>M20_scalar_physical_heat_eq (p:=p) (pair:=pair) hRep l x)
  have hVE:V=ᵐ[round n]fun x=>integrateHeat (β*t) (weighted ρ) (Y t) x:=by
    refine (actual_M20_weak_primitive_value hn hLo hM).trans ?_
    exact ae_of_all _ fun x=>integral_congr_ae (ae_of_all _ fun l=>M20_scalar_physical_heat_eq (p:=p) (pair:=pair) hRep l x)
  filter_upwards [hUV,hUE,hVE,Lp.coeFn_sub U V,round_support n] with x hx hu hv hsub hSphere
  change (U-V) x=Z x at hx
  rw [hsub,Pi.sub_apply,hu,hv] at hx
  rw [hx,hZE x hSphere]
  apply intervalIntegral.integral_congr
  intro l hl
  have hl₀:0<l:=hLo.trans_le ((show l∈Icc (β*t) (h*t) from by simpa only [uIcc_of_le hLH] using hl).1)
  dsimp only
  rw [heatApply,ite_eq_right hl₀.ne']
  exact M20_scalar_physical_heat_eq (p:=p) (pair:=pair) hRep l x
end YauGap.Recovery
