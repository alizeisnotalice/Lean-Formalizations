module
public import Gap.Recovery.ActualPhaseP31IntegratedSource

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Mixed
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
  {B:Transport.Range X c C T}{f:ℝ→ℝ}

def actualP31IntegratedWeight (W:ActualP31CommonJet B f) (x:Amb n):ℝ:=
  ∫t,W.val t x∂logTime T
def actualP31IntegratedDerivative (W:ActualP31CommonJet B f) (x:Amb n):Amb n:=
  ∫t,W.grad t x∂logTime T

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem actual_P31_integrated_weak_source (W:ActualP31CommonJet B f)
    (hF:∀x,|f x|≤1){D:ℝ}(hD:0≤D)(hDeriv:∀x,|deriv f x|≤D)
    (hUpper:∀ᵐx∂round n,X.weight x≤2):
    VolumeHOne (actualP31IntegratedWeight W) (actualP31IntegratedDerivative W) ∧
    (∀ᵐx∂round n,actualP31IntegratedWeight W x∈Icc 0 (2*commonBandLength c C)) ∧
    (∀ᵐx∂round n,∀ᵐt∂logTime T,0≤W.val t x) :=by
  let μ:=round n
  let ν:=logTime T
  let F(z:Amb n×ℝ):=W.val z.2 z.1
  let G(z:Amb n×ℝ):=W.grad z.2 z.1
  let S: Set (Amb n×ℝ):={z|z.1∈centralBand c C s X.scale z.2}
  have hS:MeasurableSet S:=by
    have hV₀:Measurable (Function.uncurry X.scale):=X.scale_joint_measurable B.hs.le
    have hV:Measurable (fun z:Amb n×ℝ=>X.scale z.2 z.1):=by
      change Measurable (Function.uncurry X.scale ∘ Prod.swap)
      exact hV₀.comp measurable_swap
    change MeasurableSet {z:Amb n×ℝ|c*s≤X.scale z.2 z.1∧X.scale z.2 z.1≤C*s}
    exact (measurableSet_le measurable_const hV).inter (measurableSet_le hV measurable_const)
  have hO:∀ᵐx∂μ,ν {t|(x,t)∈S}≤ENNReal.ofReal (commonBandLength c C):=
    (round_support n).mono fun x hx=>actual_P31_band_log_mass B hx
  have hSupp:∀ᵐz∂μ.prod ν,z∉S→F z=0∧G z=0:=by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_time T)] with z ht
    exact W.support z.2 ht z.1
  let q (t:ℝ):Lp ℝ 2 μ:=if ht:t∈Ioc 0 T then ((W.weak t ht).1).toLp (W.val t) else 0
  let d (t:ℝ):Form n:=if ht:t∈Ioc 0 T then ((W.weak t ht).2.1).toLp (W.grad t) else 0
  have hq:∀ᵐt∂ν,⇑(q t)=ᵐ[μ]fun x=>F (x,t):=by
    filter_upwards [ae_time T] with t ht
    rw [show q t=((W.weak t ht).1).toLp (W.val t) from dif_pos ht]
    exact ((W.weak t ht).1).coeFn_toLp
  have hd:∀ᵐt∂ν,⇑(d t)=ᵐ[μ]fun x=>G (x,t):=by
    filter_upwards [ae_time T] with t ht
    rw [show d t=((W.weak t ht).2.1).toLp (W.grad t) from dif_pos ht]
    exact ((W.weak t ht).2.1).coeFn_toLp
  obtain ⟨hFLp,hGLp⟩:=actual_P31_common_jet_prod_memLp W hF hD hDeriv hUpper
  have hGraph:VolumeHOne (actualP31IntegratedWeight W) (actualP31IntegratedDerivative W):=
    volumeHOne_overlap_time ν hFLp hGLp q d hq hd
      (by filter_upwards [ae_time T,hq,hd] with t ht hqt hdt
          exact volumeHOne_congr_ae (W.weak t ht) hqt.symm hdt.symm)
      S hS (commonBandLength_nonneg B.hc B.hcc) hO
      (hSupp.mono fun z hz he=>(hz he).1) (hSupp.mono fun z hz he=>(hz he).2)
  refine ⟨hGraph,?_,ae_of_all _ fun x=>ae_of_all _ fun t=>(W.bounded t x).1⟩
  filter_upwards [hO,round_support n] with x hx hSph
  let E: Set ℝ:={t|(x,t)∈S}
  have hE:MeasurableSet E:=hS.preimage (measurable_const.prodMk measurable_id)
  have hRep:(fun t=>W.val t x)=ᵐ[ν] E.indicator (fun t=>W.val t x):=by
    filter_upwards [ae_time T] with t ht
    by_cases he:t∈E
    · rw [indicator_of_mem he]
    · rw [indicator_of_notMem he,(W.support t ht x he).1]
  let _ : IsFiniteMeasure (ν.restrict E):=⟨by rw [Measure.restrict_apply_univ];exact lt_of_le_of_lt hx ENNReal.ofReal_lt_top⟩
  have hI:Integrable (fun t=>W.val t x) (ν.restrict E):=
    (MemLp.of_bound ((Measurable.of_uncurry_right W.measurable_val).aestronglyMeasurable) 2
      (ae_of_all _ fun t=>by rw [Real.norm_of_nonneg (W.bounded t x).1];exact (W.bounded t x).2) :MemLp (fun t=>W.val t x) 2 (ν.restrict E)).integrable (by norm_num)
  change (∫t,W.val t x∂ν)∈Icc _ _
  rw [integral_congr_ae hRep,integral_indicator hE]
  refine ⟨integral_nonneg fun t=>(W.bounded t x).1,?_⟩
  refine (integral_mono hI (integrable_const _) fun t=>(W.bounded t x).2).trans ?_
  rw [integral_const,smul_eq_mul,mul_comm]
  change 2*((ν.restrict E) univ).toReal≤_
  rw [Measure.restrict_apply_univ]
  exact mul_le_mul_of_nonneg_left (by rw [←ENNReal.toReal_ofReal (commonBandLength_nonneg B.hc B.hcc)];exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hx) (by norm_num)
end YauGap.Recovery
