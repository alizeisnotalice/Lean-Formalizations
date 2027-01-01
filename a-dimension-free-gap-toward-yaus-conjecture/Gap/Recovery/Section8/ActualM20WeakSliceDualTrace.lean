module
public import Gap.Endpoint.PrimitiveGraphWeakDual
public import Gap.Core.Components.Scale
public import Gap.Endpoint.FractionalBandPrimitive
public import Gap.Recovery.WeakSingleTimeTrace
public import Gap.Recovery.RoundPrimitiveGraphMap
public import Gap.Recovery.WeakBivectorHeatCommutation
public import Gap.Selection.RoundRellich
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 1800000 in
theorem actual_M20_weak_slice_dual_trace {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T t r N:ℝ}
    {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}(Q:CommonPhysicalSources hn p pair s ι)
    (B:Transport.Range Q c C T)(ht:t∈Ioc 0 T)(hr:r∈Ioc 0 1)(hN:0≤N)
    (f:RoundL2 n)(hDual:DualBound t f N):
    let U:=roundPrimitiveGraphMap hn (mul_pos hr.1 ht.1).le f
    let F:=commonBandVolumeDensity Q (centralBand c C s Q.scale t)
    Integrable (fun x=>F x*(roundH2Value U x)^2) (round n)∧
    (∫x,F x*(roundH2Value U x)^2∂round n)≤
       4*(s*massConstant C*r^Comparison.gainExponent/(1-Real.exp (-1)))*N^2:=by
  intro U F
  let hrt:=mul_pos hr.1 ht.1
  have hD:=hDual.shorten hrt (mul_le_of_le_one_left ht.1.le hr.2) hN
  obtain ⟨V,hV,hL,hBudget⟩:=weak_scalar_round_primitive_energy hn hrt f hD
  have hUV:U=V:=roundH2Value_injective hn ((roundPrimitiveGraphMap_spec hn hrt.le f).1.trans hV.symm)
  have hF:Integrable F (round n):=Q.bandVolumeDensity_integrable B.hs.le (band_measurable Q B.hs.le c C t)
  have hF₀:0≤ᵐ[round n]F:=by
    filter_upwards [round_support n] with x hx
    unfold F commonBandVolumeDensity
    by_cases h:x∈centralBand c C s Q.scale t
    · rw [indicator_of_mem h]
      exact mul_nonneg (pair.2.2.2 x hx).1.le ((Q.weight_bounded B.hs.le).1 x)
    · rw [indicator_of_notMem h];rfl
  have hHeat:∀ᵐx∂round n,positiveHeatPrimitive n (r*t) F x≤ENNReal.ofReal (s*massConstant C*r^Comparison.gainExponent):=by
    filter_upwards [round_support n] with x hx
    have h:=Q.fractional_band_volume_primitive B ht hr B.hs.le hF
      (by rw [div_self B.hs.ne',one_smul]) hx
    exact h
  have hK:0≤s*massConstant C*r^Comparison.gainExponent:=by have hC:=B.hc.trans_le B.hcc; have hs:=B.hs; have hb:=hr.1; unfold massConstant;positivity
  obtain ⟨hInt,hB⟩:=round_weak_single_time_trace hn hF hF₀ (roundDomain_volumeHOne U) hrt hK hHeat
  refine ⟨hInt,hB.trans ?_⟩
  have hE:(∫x,(r*t)⁻¹*(roundH2Value U x)^2+‖roundH2Gradient U x‖^2∂round n)≤4*N^2:=by
    rw [integral_add (((Lp.memLp (roundH2Value U)).integrable_sq).const_mul _) ((Lp.memLp (roundH2Gradient U)).integrable_norm_pow (p:=2) (by norm_num)),integral_const_mul]
    have hV:=lp_norm_sq_eq_of_ae (roundH2Value U) (roundH2Value U) (ae_eq_refl _)
    have hD:=lp_norm_sq_eq_of_ae (roundH2Gradient U) (roundH2Gradient U) (ae_eq_refl _)
    simp only [Real.norm_eq_abs,sq_abs] at hV
    rw [←hV,←hD,hUV]
    exact hBudget
  have hKK:0≤s*massConstant C*r^Comparison.gainExponent/(1-Real.exp (-1)):=div_nonneg hK (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))
  exact (mul_le_mul_of_nonneg_left hE hKK).trans_eq (by ring)
end YauGap.Recovery
