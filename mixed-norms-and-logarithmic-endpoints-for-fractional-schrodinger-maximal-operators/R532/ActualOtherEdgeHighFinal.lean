module
public import R532.ActualOtherEdgeLPBridge
public import R532.ActualOtherEdgeEnergyUnconditional
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.OtherEdge R532.CFJLZ36
open scoped Classical ENNReal NNReal Topology BigOperators FourierTransform SchwartzMap ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000

def otherEdgeWaveIntegrand (α s:ℝ)(T:ℝ→ℝ)(f:LinePacket)(x η:ℝ):ℂ:=
  (actualJapanese (2*Real.pi*η)^(-s):ℝ)*Complex.exp ((2*Real.pi*η*x+T x*|2*Real.pi*η|^α:ℝ)*Complex.I)*(𝓕 f) η

theorem otherEdgeWaveIntegrand_measurable (α s:ℝ)(T:ℝ→ℝ)(f:LinePacket)(x:ℝ):
    Measurable (otherEdgeWaveIntegrand α s T f x):=by
  unfold otherEdgeWaveIntegrand
  have hM:Measurable (fun η:ℝ=>actualJapanese (2*Real.pi*η)^(-s)):=
    ((actualJapanese_smooth.continuous.comp (continuous_const.mul continuous_id)).measurable.pow_const _)
  have hP:Measurable (fun η:ℝ=>Complex.exp ((2*Real.pi*η*x+T x*|2*Real.pi*η|^α:ℝ)*Complex.I)):=by fun_prop
  exact ((Complex.continuous_ofReal.measurable.comp hM).mul hP).mul (𝓕 f : LinePacket).continuous.measurable

theorem otherEdgeWaveIntegrand_norm {s:ℝ}(hs:0≤ s)(α:ℝ)(T:ℝ→ℝ)(f:LinePacket)(x η:ℝ):
    ‖otherEdgeWaveIntegrand α s T f x η‖≤‖(𝓕 f : LinePacket) η‖:=by
  unfold otherEdgeWaveIntegrand
  rw [norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (actualJapanese_ge_one _)) _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos (actualJapanese_ge_one _) (neg_nonpos.mpr hs))

theorem otherEdgeWaveIntegrand_integrable {s:ℝ}(hs:0≤ s)(α:ℝ)(T:ℝ→ℝ)(f:LinePacket)(x:ℝ):
    Integrable (otherEdgeWaveIntegrand α s T f x):=by
  exact (𝓕 f : LinePacket).integrable.norm.mono' (otherEdgeWaveIntegrand_measurable α s T f x).aestronglyMeasurable
    (ae_of_all _ fun η=>otherEdgeWaveIntegrand_norm hs α T f x η)

theorem otherEdgeDyadic_integrable {s:ℝ}(hs:0≤ s)(α:ℝ)(T:ℝ→ℝ)(f:LinePacket)(x:ℝ)(j:ℕ):
    Integrable (fun η=>((dyadicCutoff (2*Real.pi*η/(2:ℝ)^j):ℝ):ℂ)*otherEdgeWaveIntegrand α s T f x η):=by
  have hM:Measurable (fun η:ℝ=>dyadicCutoff (2*Real.pi*η/(2:ℝ)^j)):=dyadicCutoff_smooth.continuous.measurable.comp ((measurable_const.mul measurable_id).div_const _)
  apply ((𝓕 f : LinePacket).integrable.norm.const_mul 2).mono'
    ((Complex.continuous_ofReal.measurable.comp hM).mul (otherEdgeWaveIntegrand_measurable α s T f x)).aestronglyMeasurable
  exact ae_of_all _ fun η=>by
    change ‖((dyadicCutoff (2*Real.pi*η/(2:ℝ)^j):ℝ):ℂ)*otherEdgeWaveIntegrand α s T f x η‖≤ 2*‖(𝓕 f : LinePacket) η‖
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    unfold dyadicCutoff
    have H:|actualEndpointCutoff (2*Real.pi*η/(2:ℝ)^j)-actualEndpointCutoff (2*(2*Real.pi*η/(2:ℝ)^j))|≤2:=by
      exact abs_le.mpr ⟨by linarith [actualEndpointCutoff_nonneg (2*Real.pi*η/(2:ℝ)^j),actualEndpointCutoff_le_one (2*(2*Real.pi*η/(2:ℝ)^j))],by linarith [actualEndpointCutoff_le_one (2*Real.pi*η/(2:ℝ)^j),actualEndpointCutoff_nonneg (2*(2*Real.pi*η/(2:ℝ)^j))]⟩
    exact mul_le_mul H (otherEdgeWaveIntegrand_norm hs α T f x η) (norm_nonneg _) (by norm_num)

def otherEdgeIndexedInput (s:ℝ)(f:LinePacket)(j:ℤ):LinePacket:=lpInput s j.toNat f

def otherEdgeNatIndices (n:ℕ):Finset ℕ:=(Finset.range n).image Nat.succ

theorem otherEdgeInputMagnitude_eq (s:ℝ)(f:LinePacket)(n:ℕ)(x:ℝ):
    otherEdgeInputMagnitude (otherEdgeLPIndices n) (otherEdgeIndexedInput s f) x=
      Real.sqrt (∑j∈otherEdgeNatIndices n,‖lpInput s j f x‖^2):=by
  unfold otherEdgeInputMagnitude otherEdgeLPIndices otherEdgeNatIndices
  rw [Finset.sum_image,Finset.sum_image]
  · rfl
  · intro a ha b hb hab;exact Nat.succ.inj hab
  · intro a ha b hb hab;exact Nat.add_right_cancel (Int.ofNat.inj hab)

theorem otherEdgeFinite_eq_highPartial {s:ℝ}(hs:0≤ s)(α:ℝ)(T:ℝ→ℝ)(f:LinePacket)(n:ℕ)(x:ℝ):
    otherEdgeForwardSum α s (otherEdgeLPIndices n) T (otherEdgeIndexedInput s f) x=
      otherEdgeHighPartial α s T f n x:=by
  unfold otherEdgeForwardSum otherEdgeLPIndices
  rw [Finset.sum_image]
  · have hE(j:ℕ):((2:ℝ)^(-(((j+1:ℕ):ℤ):ℝ)*s):ℝ) •
        otherEdgeForward α (2^(((j+1:ℕ):ℤ):ℝ)) T (otherEdgeIndexedInput s f ((j+1:ℕ):ℤ)) x=
      ∫η,((dyadicCutoff (2*Real.pi*η/(2:ℝ)^(j+1):ℝ):ℂ))*otherEdgeWaveIntegrand α s T f x η:=by
      simp only [Int.cast_natCast,otherEdgeIndexedInput,show ((j+1:ℕ):ℤ).toNat=j+1 from rfl,Real.rpow_natCast]
      rw [otherEdgeForward_lpInput]
      apply integral_congr_ae
      exact ae_of_all _ fun η=>by unfold otherEdgeWaveIntegrand;dsimp only;push_cast;ring
    simp_rw [hE]
    rw [←integral_finsetSum]
    · unfold otherEdgeHighPartial
      apply integral_congr_ae
      exact ae_of_all _ fun η=>by
        dsimp only
        rw [←Finset.sum_mul,←Complex.ofReal_sum,otherEdgeCutoff_telescope]
        unfold otherEdgeWaveIntegrand
        push_cast
        ring
    · intro j hj
      exact otherEdgeDyadic_integrable hs α T f x (j+1)
  · intro a ha b hb hab
    exact Nat.add_right_cancel (Int.ofNat.inj hab)

theorem otherEdge_highPartial_measurable {s:ℝ}(hs:0≤ s)(α:ℝ)(T:ℝ→ℝ)(hT:Measurable T)(f:LinePacket)(n:ℕ):
    Measurable (otherEdgeHighPartial α s T f n):=by
  have he:otherEdgeHighPartial α s T f n=otherEdgeForwardSum α s (otherEdgeLPIndices n) T (otherEdgeIndexedInput s f):=funext (fun x=>(otherEdgeFinite_eq_highPartial hs α T f n x).symm)
  rw [he]
  exact otherEdgeForwardSum_measurable α s _ T hT _

def otherEdgeHighOutput (α s:ℝ)(T:ℝ→ℝ)(f:LinePacket)(x:ℝ):ℂ:=
  ∫η,((1-actualEndpointCutoff (2*Real.pi*η):ℝ):ℂ)*otherEdgeWaveIntegrand α s T f x η

theorem otherEdgeHigh_limit {s:ℝ}(hs:0≤ s)(α:ℝ)(T:ℝ→ℝ)(f:LinePacket)(x:ℝ):
    Tendsto (fun n:ℕ=>otherEdgeHighPartial α s T f n x) atTop (𝓝 (otherEdgeHighOutput α s T f x)):=by
  let F:=otherEdgeWaveIntegrand α s T f x
  have he(n:ℕ):otherEdgeHighPartial α s T f n x=∫η,((actualEndpointCutoff (2*Real.pi*η/(2:ℝ)^n)-actualEndpointCutoff (2*Real.pi*η):ℝ):ℂ)*F η:=by
    unfold otherEdgeHighPartial F otherEdgeWaveIntegrand
    apply integral_congr_ae
    exact ae_of_all _ fun η=>by dsimp only;push_cast;ring
  simp_rw [he]
  unfold otherEdgeHighOutput
  apply tendsto_integral_of_dominated_convergence (fun η=>2*‖F η‖)
  · intro n
    have hM:Measurable (fun η:ℝ=>actualEndpointCutoff (2*Real.pi*η/(2:ℝ)^n)-actualEndpointCutoff (2*Real.pi*η)):=
      (actualEndpointCutoff_smooth.continuous.measurable.comp ((measurable_const.mul measurable_id).div_const _)).sub
      (actualEndpointCutoff_smooth.continuous.measurable.comp (measurable_const.mul measurable_id))
    exact ((Complex.continuous_ofReal.measurable.comp hM).mul (otherEdgeWaveIntegrand_measurable α s T f x)).aestronglyMeasurable
  · exact (otherEdgeWaveIntegrand_integrable hs α T f x).norm.const_mul 2
  · intro n
    exact ae_of_all _ fun η=>by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact abs_le.mpr ⟨by linarith [actualEndpointCutoff_nonneg (2*Real.pi*η/(2:ℝ)^n),actualEndpointCutoff_le_one (2*Real.pi*η)],by linarith [actualEndpointCutoff_le_one (2*Real.pi*η/(2:ℝ)^n),actualEndpointCutoff_nonneg (2*Real.pi*η)]⟩
  · exact ae_of_all _ fun η=>by
      apply tendsto_const_nhds.congr'
      have hN:Tendsto (fun n:ℕ=>(2:ℝ)^n) atTop atTop:=tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      filter_upwards [hN.eventually_ge_atTop |2*Real.pi*η|] with n hn
      have h:|2*Real.pi*η/(2:ℝ)^n|≤1:=by rw [abs_div,abs_of_pos (show 0<(2:ℝ)^n by positivity),div_le_one (by positivity)];exact hn
      rw [actualEndpointCutoff_one _ h]

end
end R532
