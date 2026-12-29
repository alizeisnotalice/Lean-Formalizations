module
public import R532.Gliding.CubicRawNegativeWide
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section

def cubicChosenBump (α:ℝ):ℝ:=min (1/4) (1/(16*(α*Real.pi+cubicDelayConstant α*cubicPhaseBound α+1)))

theorem cubicDelayConstant_pos {α:ℝ}(hα:0<α):0<cubicDelayConstant α:=by unfold cubicDelayConstant;positivity

theorem cubicChosenBump_bounds {α:ℝ}(hα:0<α):
    0<cubicChosenBump α ∧ cubicChosenBump α≤1/4 ∧
    cubicChosenBump α*(α*Real.pi+cubicDelayConstant α*cubicPhaseBound α)≤1/16:=by
  let C:=α*Real.pi+cubicDelayConstant α*cubicPhaseBound α
  have hC:0≤C:=add_nonneg (by positivity) (mul_nonneg (cubicDelayConstant_pos hα).le ((show 0≤(1:ℝ) by norm_num).trans (cubicPhaseBound_ge_one α)))
  unfold cubicChosenBump
  change 0<min (1/4) (1/(16*(C+1))) ∧ min (1/4) (1/(16*(C+1)))≤1/4 ∧ _≤1/16
  refine ⟨lt_min (by norm_num) (by positivity),min_le_left _ _,?_⟩
  calc
    _≤(1/(16*(C+1)))*C:=mul_le_mul_of_nonneg_right (min_le_right _ _) hC
    _≤1/16:=by
      rw [div_mul_eq_mul_div,one_mul]
      exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)

theorem cubicFocused_integral_close {α a γ κ:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a):
    ∀ᶠ N:ℝ in atTop,∀b c:ℝ,
      |b|≤α*Real.pi/cubicPacketLambda α a N→ |c|≤cubicDelayConstant α→
      ‖cubicOscIntegral α (cubicPacketLambda α a N) b c (cubicChosenBump α)
        (cubicRawAmplitude (α/6) γ κ N (cubicPacketLambda α a N) (cubicChosenBump α))-1‖≤1/8:=by
  filter_upwards [cubicRawFactor_close (s:=α/6) (γ:=γ) (κ:=κ) hα ha (by positivity) (show (0:ℝ)<1/16 by norm_num),
    (cubicPacketLambda_tends hα ha).eventually_ge_atTop 1] with N hF hlam
  intro b c hb hc
  let δ:=cubicChosenBump α
  let lam:=cubicPacketLambda α a N
  let K:=cubicPhaseBound α
  let A:=cubicRawAmplitude (α/6) γ κ N lam δ
  let E:=actualPhaseExp (cubicOscPhase α lam b c)
  let B:=cubicBumpComplex δ
  obtain ⟨hδ,hδ₁,hδ₂⟩:=cubicChosenBump_bounds hα
  have hab:-δ≤δ:=by linarith
  have hC:=cubicDelayConstant_pos hα
  have hK:0≤K:=(show 0≤(1:ℝ) by norm_num).trans (cubicPhaseBound_ge_one α)
  have hP:∀z∈Icc (-δ) δ, |cubicOscPhase α lam b c z|≤1/16:=by
    intro z hz
    have hz': |z|≤δ:=abs_le.mpr hz
    have hz₁: |z|≤1/4:=hz'.trans hδ₁
    have H:= (cubicPacketPhase_value_bounds hα hα₁ hlam (hz₁.trans (by norm_num))).2
    have hb': |b|≤α*Real.pi:=hb.trans (div_le_self (by positivity) hlam)
    have hQ: |cubicPacketPhase α lam z|≤K*δ:=by
      refine H.trans ?_
      apply mul_le_mul_of_nonneg_left _ hK
      exact (show |z|^2≤ |z| by nlinarith [abs_nonneg z]).trans hz'
    unfold cubicOscPhase
    calc
      _≤ |b*z|+|c*cubicPacketPhase α lam z|:=abs_add_le _ _
      _≤ α*Real.pi*δ+cubicDelayConstant α*(K*δ):=by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul hb' hz' (abs_nonneg _) (by positivity))
          (mul_le_mul hc hQ (abs_nonneg _) hC.le)
      _=δ*(α*Real.pi+cubicDelayConstant α*K):=by ring
      _≤_:=hδ₂
  have hE:∀z∈Icc (-δ) δ,‖E z-1‖≤1/16:=by
    intro z hz
    unfold E actualPhaseExp
    rw [mul_comm]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs]
    exact hP z hz
  have hB:∫z in -δ..δ,B z=1:=by
    unfold B cubicBumpComplex
    rw [intervalIntegral.integral_ofReal,cubicBump_interval_integral hδ]
    norm_num
  have hAC:Continuous A:=(cubicRawAmplitude_smooth _ _ _ _ _ _).continuous
  have hEC:ContinuousOn E (Icc (-δ) δ):=by
    apply actualPhaseExp_continuousOn
    unfold cubicOscPhase cubicPacketPhase
    fun_prop
  have hBC:Continuous B:=(cubicBumpComplex_smooth δ).continuous
  have hInt:IntervalIntegrable (fun z=>A z*E z) volume (-δ) δ:=(hAC.continuousOn.mul hEC).intervalIntegrable_of_Icc hab
  have hIntB:=hBC.intervalIntegrable (μ:=volume) (-δ) δ
  change ‖(∫z in -δ..δ,A z*E z)-1‖≤_
  rw [← hB,← intervalIntegral.integral_sub hInt hIntB]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  have hPt:∀z∈Icc (-δ) δ,‖A z*E z-B z‖≤(1/8)*cubicBump δ z:=by
    intro z hz
    let u:=cubicRawFactor (α/6) γ κ N lam z
    have hu:‖u-1‖≤1/16:=hF z (abs_le.mp ((abs_le.mpr hz).trans hδ₁))
    have hE₀:‖E z‖=1:=actualPhaseExp_norm _ _
    have hh:‖u*E z-1‖≤1/8:=by
      calc
        _=‖(u-1)*E z+(E z-1)‖:=by congr 1;ring
        _≤_:= (norm_add_le _ _).trans (by rw [norm_mul,hE₀,mul_one];linarith only [hu,hE z hz])
    have he:A z*E z-B z=(u*E z-1)*B z:=by unfold A cubicRawAmplitude u;change _=_;ring
    rw [he,norm_mul]
    have HB:‖B z‖=cubicBump δ z:=by unfold B cubicBumpComplex;rw [Complex.norm_real,Real.norm_of_nonneg (cubicBump_nonneg hδ z)]
    rw [HB]
    exact mul_le_mul_of_nonneg_right hh (cubicBump_nonneg hδ z)
  calc
    _≤∫z in -δ..δ,(1/8)*cubicBump δ z:=intervalIntegral.integral_mono_on hab (hInt.sub hIntB).norm
      ((continuous_const.mul (cubicBump_smooth δ).continuous).intervalIntegrable _ _) hPt
    _=_:=by rw [intervalIntegral.integral_const_mul,cubicBump_interval_integral hδ,mul_one]

theorem cubicFocused_packet {α a γ κ:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a):
    ∀ᶠ N:ℝ in atTop,∀X σ x:ℝ, |x-X|≤cubicPacketR α a N/2→
    ∃t:ℝ, |t-σ|≤cubicDelayConstant α*a/cubicPacketLambda α a N ∧
    |cubicLinear α N (cubicPacketH α a N) X σ t x|≤α*Real.pi/cubicPacketLambda α a N ∧
    |cubicQuadratic α N (cubicPacketLambda α a N) σ t|≤cubicDelayConstant α ∧
    7/8≤(cubicRawPositiveObserve α (α/6) γ κ N (cubicPacketLambda α a N) (cubicPacketH α a N) (cubicChosenBump α) X σ t x).re:=by
  filter_upwards [cubicFocused_integral_close (γ:=γ) (κ:=κ) hα hα₁ ha,
    (cubicPacketLambda_tends hα ha).eventually_ge_atTop 1,eventually_gt_atTop (0:ℝ)] with N hF hlam hN
  intro X σ x hx
  obtain ⟨t,hD,hb,hc,hC⟩:=cubicFavorableTime hα ha hN hlam hx
  refine ⟨t,hD,hb,hc,?_⟩
  unfold cubicRawPositiveObserve
  rw [hC,one_mul]
  have H:=hF _ _ hb hc
  have H': |(cubicOscIntegral α (cubicPacketLambda α a N)
      (cubicLinear α N (cubicPacketH α a N) X σ t x)
      (cubicQuadratic α N (cubicPacketLambda α a N) σ t) (cubicChosenBump α)
      (cubicRawAmplitude (α/6) γ κ N (cubicPacketLambda α a N) (cubicChosenBump α))).re-1|≤1/8:=by
    refine _root_.le_trans ?_ H
    simpa only [Complex.sub_re,Complex.one_re] using Complex.abs_re_le_norm
      (cubicOscIntegral α (cubicPacketLambda α a N) (cubicLinear α N (cubicPacketH α a N) X σ t x) (cubicQuadratic α N (cubicPacketLambda α a N) σ t) (cubicChosenBump α) (cubicRawAmplitude (α/6) γ κ N (cubicPacketLambda α a N) (cubicChosenBump α))-1)
  linarith only [(abs_le.mp H').1]

end
end R532
