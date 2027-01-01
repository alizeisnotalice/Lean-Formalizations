module
public import Gap.Recovery.Section8.ActualM20FarSchur
@[expose] public noncomputable section
namespace YauGap.Transport
open MeasureTheory Filter Set Geometry Selection Moving Recovery Endpoint Comparison Transfer Heat
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{s c C T:ℝ}{ι:Type*}
  {S:CommonPhysicalSources hn p pair s ι}
def M20NearTimes (S:CommonPhysicalSources hn p pair s ι)(c C L:ℝ)(x:Amb n):Set ℝ:=
  {t | distBand c C s S.scale t x≤L}

theorem M20NearTimes_measurable (B:Range S c C T)(L:ℝ)(x:Amb n):MeasurableSet (M20NearTimes S c C L x):=by
  have hV:=Measurable.of_uncurry_right (f:=S.scale) (y:=x) (S.scale_joint_measurable B.hs.le)
  have hD:Measurable (fun t=>distBand c C s S.scale t x):=by
    unfold distBand logBandDistance
    have h:=Real.measurable_log.comp hV
    exact measurable_const.max ((measurable_const.sub h).max (h.sub measurable_const))
  exact measurableSet_le hD measurable_const

theorem M20_near_residence (B:Range S c C T){L:ℝ}(hL:0≤L){x:Amb n}(hx:‖x‖=Real.sqrt n):
    logTime T (M20NearTimes S c C L x)≤ENNReal.ofReal (Real.exp (Comparison.rate*L^2)*residence c C):=by
  let E:=M20NearTimes S c C L x
  have hE:=M20NearTimes_measurable B L x
  rw [←mul_one (logTime T E),mul_comm,←lintegral_indicator_const hE]
  have hR:0≤Comparison.rate:=by unfold Comparison.rate bandHeatExponent;positivity
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
  refine le_trans ?_ (mul_le_mul' le_rfl (common_residence S B.hs B.hc B.hcc B.hT B.hU hx))
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro t
  by_cases ht:t∈E
  · rw [indicator_of_mem ht]; dsimp only; rw [←ENNReal.ofReal_mul (Real.exp_nonneg _),←Real.exp_add]
    rw [←ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [←Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hd:0≤distBand c C s S.scale t x:=le_max_left _ _
    have hdL:distBand c C s S.scale t x≤L:=ht
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hdL 2) hR]
  · rw [indicator_of_notMem ht];exact zero_le

theorem M20_near_band_iff (B:Range S c C T){L:ℝ}(hL:0≤L){t:ℝ}(ht:t∈Ioc 0 T){x:Amb n}(hx:‖x‖=Real.sqrt n):
    t∈M20NearTimes S c C L x ↔ x∈centralBand (c*Real.exp (-L)) (C*Real.exp L) s S.scale t:=by
  have hV:0<S.scale t x:=(S.temporal B.hs hx ht.1 (B.time ht).1).1
  have hC:=B.hc.trans_le B.hcc
  have hLo:Real.log (c*Real.exp (-L)*s)=Real.log (c*s)-L:=by
    rw [show c*Real.exp (-L)*s=(c*s)*Real.exp (-L) by ring,Real.log_mul (mul_pos B.hc B.hs).ne' (Real.exp_pos _).ne',Real.log_exp];ring
  have hHi:Real.log (C*Real.exp L*s)=Real.log (C*s)+L:=by
    rw [show C*Real.exp L*s=(C*s)*Real.exp L by ring,Real.log_mul (mul_pos hC B.hs).ne' (Real.exp_pos _).ne',Real.log_exp]
  change logBandDistance (Real.log (c*s)) (Real.log (C*s)) (Real.log (S.scale t x))≤L ↔ _
  rw [logBandDistance_le_iff hL,←hLo,←hHi,Real.log_le_log_iff (mul_pos (mul_pos B.hc (Real.exp_pos _)) B.hs) hV,Real.log_le_log_iff hV (mul_pos (mul_pos hC (Real.exp_pos _)) B.hs)]
  rfl
end YauGap.Transport
