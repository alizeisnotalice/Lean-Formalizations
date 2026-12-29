module
public import R532.Gliding.FirstTruncated
public import R532.CubicStoppingTruncated
public import R532.MixedNecessityLpInterpolation
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

/-- Original positive-time maximal on the fixed physical interval (a,2a).
There is no separate chosen time for separate inputs in this definition;
the witnesses happen to use finite rational subsets. -/
def paperTruncatedMaximal (α a:ℝ)(f:GlideSchwartz)(x:ℝ):ℝ≥0∞:=
  ⨆t:{t:ℝ//t∈Ioo a (2*a)},ENNReal.ofReal ‖glideObserve α t.val f x‖

def paperTruncatedBand (M:ℝ)(f:GlideSchwartz):Prop:=
  ∀ξ:ℝ,M≤|2*Real.pi*ξ|→(𝓕 f) ξ=0

/-- Exact restricted weak operator constant on frequency-truncated
Schwartz inputs, measured with the original J^s norm. The output is
tested on measurable finite positive measure subsets of U. Equivalently
one may define the usual weak L^p level-set quasi-norm. -/
def paperTruncatedWeakConstant (α s a M:ℝ)(p:ℝ≥0∞)(U:Set ℝ):ℝ≥0∞:=
  sSup {r|∃f:GlideSchwartz,f≠0∧paperTruncatedBand M f∧
    ∃E:Set ℝ,MeasurableSet E∧E⊆U∧0<volume E∧volume E<⊤∧
    ∃ell:ℝ,0<ell∧
      (∀ᵐx∂volume.restrict E,ENNReal.ofReal ell≤paperTruncatedMaximal α a f x)∧
      r=ENNReal.ofReal ell*(volume E)^((1/p).toReal)/eLpNorm (shortWeightedInput s 0 f) p volume}

theorem paperTruncatedMaximal_measurable (α a:ℝ)(f:GlideSchwartz):Measurable (paperTruncatedMaximal α a f):=by
  let F:=fun t:{t:ℝ//t∈Ioo a (2*a)}=>fun x=>ENNReal.ofReal ‖glideObserve α t.val f x‖
  change Measurable (fun x=>⨆t,F t x)
  exact (lowerSemicontinuous_iSup (f:=F) (fun t=>
    (ENNReal.continuous_ofReal.comp (glideObserve_continuous α t.val f).norm).lowerSemicontinuous)).measurable

theorem paperTruncatedWitness_ratio {α s a M C amp:ℝ}{p:ℝ≥0∞}{U E:Set ℝ}
    (hC:0<C)(hAmp:0<amp)(hE:MeasurableSet E)(hEU:E⊆U)(hE0:0<volume E)(hEf:volume E<⊤)
    (f:GlideSchwartz)(hBand:paperTruncatedBand M f)
    (hInput:eLpNorm (shortWeightedInput s 0 f) p volume≤ENNReal.ofReal C)
    (hObs:∀x∈E,∃t:ℚ,(t:ℝ)∈Ioo a (2*a)∧amp≤‖glideObserve α (t:ℝ) f x‖):
    ENNReal.ofReal (amp/C)*(volume E)^((1/p).toReal)≤paperTruncatedWeakConstant α s a M p U:=by
  have hfn:f≠0:=by
    intro h
    obtain ⟨x,hx⟩:=nonempty_of_measure_ne_zero hE0.ne'
    obtain ⟨t,ht,hO⟩:=hObs x hx
    have h0:glideObserve α (t:ℝ) f x=0:=by
      rw [h]
      simpa only [zero_smul,zero_mul] using glideObserve_smul α (t:ℝ) (0:GlideSchwartz) 0 x
    rw [h0,norm_zero] at hO
    exact hAmp.not_ge hO
  have hObs':∀ᵐx∂volume.restrict E,ENNReal.ofReal amp≤paperTruncatedMaximal α a f x:=by
    filter_upwards [ae_restrict_mem (μ:=volume) hE] with x hx
    obtain ⟨t,ht,hO⟩:=hObs x hx
    exact (ENNReal.ofReal_le_ofReal hO).trans (le_iSup (fun t:{t:ℝ//t∈Ioo a (2*a)}=>ENNReal.ofReal ‖glideObserve α t.val f x‖) ⟨(t:ℝ),ht⟩)
  have hSup:ENNReal.ofReal amp*(volume E)^((1/p).toReal)/eLpNorm (shortWeightedInput s 0 f) p volume≤
      paperTruncatedWeakConstant α s a M p U:=
    le_sSup (show _∈{r|∃f:GlideSchwartz,f≠0∧paperTruncatedBand M f∧
      ∃E:Set ℝ,MeasurableSet E∧E⊆U∧0<volume E∧volume E<⊤∧∃ell:ℝ,0<ell∧
      (∀ᵐx∂volume.restrict E,ENNReal.ofReal ell≤paperTruncatedMaximal α a f x)∧
      r=ENNReal.ofReal ell*(volume E)^((1/p).toReal)/eLpNorm (shortWeightedInput s 0 f) p volume} from
      ⟨f,hfn,hBand,E,hE,hEU,hE0,hEf,amp,hAmp,hObs',rfl⟩)
  refine le_trans ?_ hSup
  rw [ENNReal.ofReal_div_of_pos hC]
  calc
    _=ENNReal.ofReal amp*(volume E)^((1/p).toReal)/(ENNReal.ofReal C):=by simp only [div_eq_mul_inv];ac_rfl
    _≤_:=ENNReal.div_le_div le_rfl hInput

/-- A subinterval of any nonempty open spatial output domain. Its length
is fixed before the frequency cutoff M varies. -/
theorem paperTruncated_localInterval {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty):
    ∃B≥1,∃l r:ℝ,-B≤l∧r≤B∧l<r∧Icc l r⊆U:=by
  obtain ⟨x,hx⟩:=hne
  obtain ⟨δ,hδ,hB⟩:=Metric.isOpen_iff.mp hU x hx
  let B:=max 1 (|x|+δ)
  refine ⟨B,le_max_left _ _,x-δ/2,x+δ/2,?_,?_,by linarith,?_⟩
  · linarith [le_max_right (1:ℝ) (|x|+δ),neg_abs_le x]
  · linarith [le_max_right (1:ℝ) (|x|+δ),le_abs_self x]
  · intro y hy
    apply hB
    change dist y x<δ
    rw [Real.dist_eq]
    exact (abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩).trans_lt (by linarith:δ/2<δ)

/-- Exact lower measure from the favorable-set interval proportion. -/
theorem paperTruncated_localMass {E U:Set ℝ}{l r k η:ℝ}
    (hE:MeasurableSet E)(hI:Icc l r⊆U)(hlr:l<r)(hk:0<k)
    (hη:η=k*(r-l)/2)
    (hF:ENNReal.ofReal k*volume (Icc l r)≤volume (E∩Icc l r)+ENNReal.ofReal η):
    MeasurableSet (E∩Icc l r)∧E∩Icc l r⊆U∧
    0<volume (E∩Icc l r)∧volume (E∩Icc l r)<⊤∧
    ENNReal.ofReal (k*(r-l)/2)≤volume (E∩Icc l r):=by
  have hRL:0<r-l:=sub_pos.mpr hlr
  have hη0:0<η:=by rw [hη];positivity
  have hEf:volume (E∩Icc l r)<⊤:=(measure_mono inter_subset_right).trans_lt measure_Icc_lt_top
  rw [Real.volume_Icc,←ENNReal.ofReal_mul hk.le] at hF
  have hH:=ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hEf,ENNReal.ofReal_lt_top⟩).ne hF
  rw [ENNReal.toReal_add hEf.ne ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal hη0.le] at hH
  have hL:k*(r-l)/2≤volume.real (E∩Icc l r):=by change k*(r-l)/2≤(volume (E∩Icc l r)).toReal;linarith
  have hL':ENNReal.ofReal (k*(r-l)/2)≤volume (E∩Icc l r):=by
    rw [←ENNReal.ofReal_toReal hEf.ne];exact ENNReal.ofReal_le_ofReal hL
  exact ⟨hE.inter measurableSet_Icc,inter_subset_right.trans hI,
    (ENNReal.ofReal_pos.mpr (by positivity)).trans_le hL',hEf,hL'⟩

end
end R532
