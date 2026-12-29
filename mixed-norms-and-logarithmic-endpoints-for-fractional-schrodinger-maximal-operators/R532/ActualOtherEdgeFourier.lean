module
public import R532.ActualOtherEdgeAdjoint
public import R532.ActualAnnularFourierL1L2
public import R532.ActualAnnularSmoothFamily
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

def otherEdgeRaw (α:ℝ)(T:ℝ→ℝ)(g:ℝ→ℂ)(η:ℝ):ℂ:=
  ∫y,Complex.exp ((-(2*Real.pi*η*y+T y*|2*Real.pi*η|^α):ℝ)*Complex.I)*g y

def otherEdgeFreq (α N:ℝ)(T:ℝ→ℝ)(g:ℝ→ℂ)(η:ℝ):ℂ:=
  otherEdgeWide (2*Real.pi*η/N)*otherEdgeRaw α T g η

theorem otherEdgeRaw_measurable (α:ℝ)(T:ℝ→ℝ)(hT:Measurable T)(g:ℝ→ℂ)(hg:Measurable g):
    Measurable (otherEdgeRaw α T g):=by
  let H:=fun p:ℝ×ℝ=>Complex.exp ((-(2*Real.pi*p.1*p.2+T p.2*|2*Real.pi*p.1|^α):ℝ)*Complex.I)*g p.2
  have hH:Measurable H:=by dsimp[H];fun_prop
  exact hH.stronglyMeasurable.integral_prod_right.measurable

theorem otherEdgeRaw_bound (α:ℝ)(T:ℝ→ℝ)(g:ℝ→ℂ)(η:ℝ):‖otherEdgeRaw α T g η‖≤∫x,‖g x‖:=by
  unfold otherEdgeRaw
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by dsimp only;rw[norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem otherEdgeWide_scaled_compact {N:ℝ}(hN:0<N):
    HasCompactSupport (fun η:ℝ=>otherEdgeWide (2*Real.pi*η/N)):=by
  apply IsCompact.of_isClosed_subset (s:=Icc (-(4*N/(2*Real.pi))) (4*N/(2*Real.pi))) isCompact_Icc isClosed_closure
  apply isClosed_Icc.closure_subset_iff.mpr
  intro η hη
  have H:=otherEdgeWide_support (subset_closure (show 2*Real.pi*η/N∈Function.support otherEdgeWide from hη))
  change 1/4≤|2*Real.pi*η/N|∧|2*Real.pi*η/N|≤4 at H
  rw[abs_div,abs_of_pos hN,abs_mul,abs_of_nonneg Real.two_pi_pos.le] at H
  have H':|η|≤4*N/(2*Real.pi):=(le_div_iff₀ Real.two_pi_pos).mpr (by rw[mul_comm];exact (div_le_iff₀ hN).mp H.2)
  exact abs_le.mp H'

theorem otherEdgeFreq_integrable {N:ℝ}(hN:0<N)(α:ℝ)(T:ℝ→ℝ)(hT:Measurable T)(g:ℝ→ℂ)(hg:Measurable g)(hI:Integrable g):
    Integrable (otherEdgeFreq α N T g)∧MemLp (otherEdgeFreq α N T g) 2:=by
  let χ:=fun η:ℝ=>otherEdgeWide (2*Real.pi*η/N)
  have hχ:Continuous χ:=otherEdgeWide_smooth.continuous.comp ((continuous_const.mul continuous_id).div_const _)
  have hS:HasCompactSupport χ:=otherEdgeWide_scaled_compact hN
  have hm:Measurable (otherEdgeFreq α N T g):=hχ.measurable.mul (otherEdgeRaw_measurable α T hT g hg)
  have hb:∀η,‖otherEdgeFreq α N T g η‖≤∫x,‖g x‖:=by
    intro η
    unfold otherEdgeFreq
    rw[norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (otherEdgeWide_norm _)).trans (otherEdgeRaw_bound α T g η)
  have hs:∀η∉tsupport χ,otherEdgeFreq α N T g η=0:=by
    intro η hη
    have H:χ η=0:=notMem_support.mp (fun h=>hη (subset_closure h))
    unfold otherEdgeFreq
    change χ η*_ =0
    rw[H,zero_mul]
  have hBound:0≤∫x,‖g x‖:=integral_nonneg fun _=>norm_nonneg _
  have hM:∀p:ℝ≥0∞,MemLp (otherEdgeFreq α N T g) p:=by
    intro p
    let μ:=volume.restrict (tsupport χ)
    haveI:IsFiniteMeasure μ:=⟨by simpa [μ] using hS.measure_lt_top (μ:=volume)⟩
    have hR:MemLp (otherEdgeFreq α N T g) p μ:=(memLp_const (∫x,‖g x‖)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun x=>by simpa [Real.norm_eq_abs,abs_of_nonneg hBound] using hb x)
    have hEq:(tsupport χ).indicator (otherEdgeFreq α N T g)=otherEdgeFreq α N T g:=by
      funext x
      by_cases hx:x∈tsupport χ
      · rw[indicator_of_mem hx]
      · rw[indicator_of_notMem hx,hs x hx]
    have hSet:MeasurableSet (tsupport χ):=isClosed_closure.measurableSet
    rw[←hEq,memLp_indicator_iff_restrict hSet.nullMeasurableSet]
    exact hR
  exact ⟨memLp_one_iff_integrable.mp (hM 1),hM 2⟩
end
end R532
