module
public import R532.Gliding.CubicFocusedPacket

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff ComplexConjugate
noncomputable section

theorem cubicPhaseExp_lip (a b:ℝ):
  ‖Complex.exp ((a:ℂ)*Complex.I)-Complex.exp ((b:ℂ)*Complex.I)‖≤ |a-b|:=by
  have H:Complex.exp ((a:ℂ)*Complex.I)-Complex.exp ((b:ℂ)*Complex.I)=
    Complex.exp ((b:ℂ)*Complex.I)*(Complex.exp (Complex.I*((a-b:ℝ):ℂ))-1):=by
    rw [mul_sub,mul_one,← Complex.exp_add]
    congr 2 <;> push_cast <;> ring
  rw [H,norm_mul,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,
    zero_mul,sub_zero,Real.exp_zero,one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

def cubicPhysicalPhase (α N lam X σ t x z:ℝ):ℝ:=
    N*(1+z/lam)*(x-X)+(t-σ)*(N*(1+z/lam))^α

theorem cubicRawPositiveObserve_integral {α a s γ κ N δ X σ t x:ℝ}
    (hα:0<α)(ha:0<a)(hN:0<N)(hlam:1≤cubicPacketLambda α a N)(hδ:0<δ)(hδ₁:δ≤1/4):
    let lam:=cubicPacketLambda α a N
    let h:=cubicPacketH α a N
    cubicRawPositiveObserve α s γ κ N lam h δ X σ t x=
      ∫z in -δ..δ,cubicRawAmplitude s γ κ N lam δ z*actualPhaseExp (cubicPhysicalPhase α N lam X σ t x) z:=by
  dsimp only
  obtain ⟨hL,hh,_,_,hhN,_,_,_,_,_⟩:=cubicPacketScales hα ha hN
  let lam:=cubicPacketLambda α a N
  let h:=cubicPacketH α a N
  unfold cubicRawPositiveObserve cubicOscIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le (show -δ≤δ by linarith)] at hz
  have hz₁: |z|≤1/4:=(abs_le.mpr hz).trans hδ₁
  have hz':0<1+z/lam:=by
    have H:-(1/4:ℝ)≤z/lam:=(le_div_iff₀ hL).mpr (by linarith [(abs_le.mp hz₁).1])
    linarith
  have H:=cubicPhase_split (α:=α) (X:=X) (σ:=σ) (t:=t) (x:=x) hN hL hh hhN hz'
  unfold actualPhaseExp cubicPhysicalPhase
  dsimp only
  rw [H]
  push_cast
  rw [add_mul,Complex.exp_add]
  ring

theorem cubicRawPositiveObserve_lip {α a γ κ δ:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a)(hδ:0<δ)(hδ₁:δ≤1/4):
    ∀ᶠ N:ℝ in atTop,∀X σ t t' x y:ℝ,
      let F:=cubicRawPositiveObserve α (α/6) γ κ N (cubicPacketLambda α a N) (cubicPacketH α a N) δ X σ
      ‖F t x-F t' y‖≤4*N*(|t-t'|+|x-y|):=by
  filter_upwards [cubicRawFactor_close (s:=α/6) (γ:=γ) (κ:=κ) hα ha (by positivity) (show (0:ℝ)<1 by norm_num),
    (cubicPacketLambda_tends hα ha).eventually_ge_atTop 1,eventually_ge_atTop (1:ℝ)] with N hF hlam hN
  intro X σ t t' x y
  dsimp only
  have hN₀:0<N:=zero_lt_one.trans_le hN
  let lam:=cubicPacketLambda α a N
  have hL:0<lam:=zero_lt_one.trans_le hlam
  let A:=cubicRawAmplitude (α/6) γ κ N lam δ
  let P:=cubicPhysicalPhase α N lam X σ t x
  let Q:=cubicPhysicalPhase α N lam X σ t' y
  have hab:-δ≤δ:=by linarith
  rw [cubicRawPositiveObserve_integral hα ha hN₀ hlam hδ hδ₁,
    cubicRawPositiveObserve_integral hα ha hN₀ hlam hδ hδ₁]
  change ‖(∫z in -δ..δ,A z*actualPhaseExp P z)-(∫z in -δ..δ,A z*actualPhaseExp Q z)‖≤_
  have hAC:Continuous A:=(cubicRawAmplitude_smooth _ _ _ _ _ _).continuous
  have hPC:Continuous P:=by unfold P cubicPhysicalPhase;fun_prop
  have hQC:Continuous Q:=by unfold Q cubicPhysicalPhase;fun_prop
  have hI:IntervalIntegrable (fun z=>A z*actualPhaseExp P z) volume (-δ) δ:=
    (hAC.continuousOn.mul (actualPhaseExp_continuousOn hPC.continuousOn)).intervalIntegrable_of_Icc hab
  have hJ:IntervalIntegrable (fun z=>A z*actualPhaseExp Q z) volume (-δ) δ:=
    (hAC.continuousOn.mul (actualPhaseExp_continuousOn hQC.continuousOn)).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_sub hI hJ]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  have hPt:∀z∈Icc (-δ) δ,‖A z*actualPhaseExp P z-A z*actualPhaseExp Q z‖≤
    (4*N*(|t-t'|+|x-y|))*cubicBump δ z:=by
    intro z hz
    have hz': |z|≤1/4:=(abs_le.mpr hz).trans hδ₁
    let freq:=N*(1+z/lam)
    have hzL: |z/lam|≤1/4:=by rw [abs_div,abs_of_pos hL];exact (div_le_self (abs_nonneg _) hlam).trans hz'
    have hfreq:0<freq:=mul_pos hN₀ (by linarith [(abs_le.mp hzL).1])
    have hfreq':freq≤2*N:=by
      calc
        freq≤N*2:=mul_le_mul_of_nonneg_left (show 1+z/lam≤2 by linarith [(abs_le.mp hzL).2]) hN₀.le
        _=_:=by ring
    have hfreqα:freq^α≤2*N:=by
      refine (Real.rpow_le_rpow hfreq.le hfreq' hα.le).trans ?_
      calc
        (2*N)^α≤(2*N)^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le (show 1≤2*N by linarith) hα₁.le
        _=_:=Real.rpow_one _
    have hP: |P z-Q z|≤2*N*(|t-t'|+|x-y|):=by
      have H:P z-Q z=freq*(x-y)+freq^α*(t-t'):=by unfold P Q cubicPhysicalPhase freq;ring
      rw [H]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul freq (x-y),abs_mul (freq^α) (t-t'),abs_of_pos hfreq,abs_of_nonneg (Real.rpow_nonneg hfreq.le _),mul_add]
      exact (add_le_add (mul_le_mul_of_nonneg_right hfreq' (abs_nonneg _)) (mul_le_mul_of_nonneg_right hfreqα (abs_nonneg _))).trans_eq (by ring)
    have hA:‖A z‖≤2*cubicBump δ z:=by
      unfold A cubicRawAmplitude
      rw [norm_mul,cubicBumpComplex,Complex.norm_real,Real.norm_of_nonneg (cubicBump_nonneg hδ z)]
      apply mul_le_mul_of_nonneg_right _ (cubicBump_nonneg hδ z)
      have H:=hF z (abs_le.mp hz')
      exact calc
        _=‖(cubicRawFactor (α/6) γ κ N lam z-1)+1‖:=by congr 1;ring
        _≤_:= (norm_add_le _ _).trans (by simp only [norm_one];linarith)
    rw [← mul_sub,norm_mul]
    have hE:‖actualPhaseExp P z-actualPhaseExp Q z‖≤2*N*(|t-t'|+|x-y|):=(cubicPhaseExp_lip _ _).trans hP
    exact (mul_le_mul hA hE (norm_nonneg _) (by positivity [cubicBump_nonneg hδ z])).trans_eq (by ring)
  calc
    _≤∫z in -δ..δ,(4*N*(|t-t'|+|x-y|))*cubicBump δ z:=intervalIntegral.integral_mono_on hab (hI.sub hJ).norm
      ((continuous_const.mul (cubicBump_smooth δ).continuous).intervalIntegrable _ _) hPt
    _=_:=by rw [intervalIntegral.integral_const_mul,cubicBump_interval_integral hδ,mul_one]

end
end R532
