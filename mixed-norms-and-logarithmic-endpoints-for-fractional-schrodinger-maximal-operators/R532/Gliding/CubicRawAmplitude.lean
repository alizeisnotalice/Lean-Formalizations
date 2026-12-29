module
public import R532.Gliding.CubicOscillationTail

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section

def cubicRawFactor (s γ κ N lam x:ℝ):ℂ:=glideNormalizedAmplitude s γ κ N N (x/lam)
def cubicRawAmplitude (s γ κ N lam δ x:ℝ):ℂ:=cubicRawFactor s γ κ N lam x*cubicBumpComplex δ x

theorem cubicPacketLambda_tends {α a:ℝ}(hα:0<α)(ha:0<a):Tendsto (cubicPacketLambda α a) atTop atTop:=by
  unfold cubicPacketLambda
  exact (tendsto_rpow_atTop (show (0:ℝ)<1/3 by norm_num)).comp ((tendsto_rpow_atTop hα).const_mul_atTop ha)

theorem cubicRawFactor_smooth (s γ κ N lam:ℝ):ContDiff ℝ 1 (cubicRawFactor s γ κ N lam):=
  (glideNormalizedAmplitude_smooth s γ κ N N).comp (by fun_prop)

theorem cubicRawFactor_deriv (s γ κ N lam x:ℝ):
    deriv (cubicRawFactor s γ κ N lam) x=(1/lam:ℝ) • deriv (glideNormalizedAmplitude s γ κ N N) (x/lam):=by
  have hX:HasDerivAt (fun y:ℝ=>y/lam) (1/lam) x:=(hasDerivAt_id x).div_const lam
  exact (((glideNormalizedAmplitude_smooth s γ κ N N).differentiable (by norm_num) (x/lam)).hasDerivAt.scomp x hX).deriv

theorem cubicRawFactor_at_zero {s γ κ N lam:ℝ}(hN:0<N):
    cubicRawFactor s γ κ N lam 0=((N/actualJapanese N)^s:ℝ):=by
  unfold cubicRawFactor glideNormalizedAmplitude
  rw [zero_div,add_zero,mul_one,glidePowerAmplitude_eq,Real.div_rpow hN.le (zero_le_one.trans (actualJapanese_ge_one _)),Real.rpow_neg (zero_le_one.trans (actualJapanese_ge_one _))]
  congr 1
  field_simp [(actualLogWeight_pos _ _ _ _).ne'] <;> ring

theorem cubicRawFactor_zero_limit (s γ κ:ℝ):
    Tendsto (fun N:ℝ=>cubicRawFactor s γ κ N 1 0) atTop (𝓝 1):=by
  have hR:Tendsto (fun N:ℝ=>N/actualJapanese N) atTop (𝓝 1):=by
    have hSq:Tendsto (fun N:ℝ=>1+N⁻¹^2) atTop (𝓝 (1+0^2)):=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.pow 2)
    have H:=Real.continuous_sqrt.continuousAt.tendsto.comp hSq
    change Tendsto (fun N:ℝ=>Real.sqrt (1+N⁻¹^2)) atTop (𝓝 (Real.sqrt (1+0^2))) at H
    have H':Tendsto (fun N:ℝ=>(Real.sqrt (1+N⁻¹^2))⁻¹) atTop (𝓝 1):=by
      have H₀:Tendsto (fun N:ℝ=>Real.sqrt (1+N⁻¹^2)) atTop (𝓝 1):=by simpa only [Function.comp_apply,zero_pow (by norm_num : (2:ℕ)≠0),add_zero,Real.sqrt_one] using H
      simpa using H₀.inv₀ one_ne_zero
    apply H'.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
    have hEq:actualJapanese N/N=Real.sqrt (1+N⁻¹^2):=by
      unfold actualJapanese
      calc
        _=Real.sqrt ((1+N^2)/N^2):=by rw [Real.sqrt_div (by positivity),Real.sqrt_sq hN.le]
        _=_:=by congr 1;field_simp;ring
    rw [← hEq,inv_div]
  have H:=(Real.continuousAt_rpow_const 1 s (Or.inl one_ne_zero)).tendsto.comp hR
  have H':Tendsto (fun N:ℝ=>(((N/actualJapanese N)^s:ℝ):ℂ)) atTop (𝓝 1):=by
    have HH:=Complex.continuous_ofReal.continuousAt.tendsto.comp H
    change Tendsto (fun N:ℝ=>(((N/actualJapanese N)^s:ℝ):ℂ)) atTop (𝓝 ((1^s:ℝ):ℂ)) at HH
    simpa only [Real.one_rpow,Complex.ofReal_one] using HH
  refine H'.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
  exact (cubicRawFactor_at_zero (s:=s) (γ:=γ) (κ:=κ) (lam:=1) hN).symm

theorem cubicRawFactor_uniform {α a s γ κ:ℝ}(hα:0<α)(ha:0<a)(hs:0≤s):
    ∃C>0,∀ᶠ N:ℝ in atTop,
      let lam:=cubicPacketLambda α a N
      1≤lam ∧ ∀x∈Icc (-(1/4:ℝ)) (1/4),‖cubicRawFactor s γ κ N lam x‖≤C ∧ ‖deriv (cubicRawFactor s γ κ N lam) x‖≤C:=by
  let C:=max 1 (max (2*(3/4:ℝ)^(-s)) ((4/3)*(|s|+|γ|+|κ|)*(2*(3/4:ℝ)^(-s))))
  refine ⟨C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  filter_upwards [glideNormalizedAmplitude_uniform (γ:=γ) (κ:=κ) hs,(cubicPacketLambda_tends hα ha).eventually_ge_atTop 1,eventually_ge_atTop (1:ℝ)] with N hA hlam hN
  let lam:=cubicPacketLambda α a N
  have hlam₀:0<lam:=zero_lt_one.trans_le hlam
  have h₁:N^(3/4:ℝ)≤N:=by
    calc
      _≤N^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
      _=_:=Real.rpow_one _
  have h₂:N≤N^(3/2:ℝ):=by
    calc
      _=N^(1:ℝ):=(Real.rpow_one _).symm
      _≤_:=Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  refine ⟨hlam,?_⟩
  intro x hx
  have hx':x/lam∈Icc (-1/4:ℝ) (1/4):=by
    have H:|x/lam|≤1/4:=by rw [abs_div,abs_of_pos hlam₀];exact (div_le_self (abs_nonneg _) hlam).trans (abs_le.mpr hx)
    exact ⟨by linarith [(abs_le.mp H).1],(abs_le.mp H).2⟩
  have H:=hA N h₁ h₂ (x/lam) hx'
  refine ⟨H.1.trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  rw [cubicRawFactor_deriv,norm_smul,Real.norm_of_nonneg (by positivity)]
  have hInv:1/lam≤1:=(div_le_one hlam₀).mpr hlam
  exact (mul_le_of_le_one_left (norm_nonneg _) hInv).trans (H.2.trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem cubicRawFactor_close {α a s γ κ:ℝ}(hα:0<α)(ha:0<a)(hs:0≤s){ε:ℝ}(hε:0<ε):
    ∀ᶠ N:ℝ in atTop,∀x∈Icc (-(1/4:ℝ)) (1/4),‖cubicRawFactor s γ κ N (cubicPacketLambda α a N) x-1‖≤ε:=by
  let C:=max 1 ((4/3)*(|s|+|γ|+|κ|)*(2*(3/4:ℝ)^(-s)))
  have hC:0<C:=zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [glideNormalizedAmplitude_uniform (γ:=γ) (κ:=κ) hs,
    (cubicPacketLambda_tends hα ha).eventually_ge_atTop (max 1 (C/ε)),
    eventually_ge_atTop (1:ℝ),Metric.tendsto_nhds.mp (cubicRawFactor_zero_limit s γ κ) (ε/2) (by positivity)] with N hA hlam hN h0
  let lam:=cubicPacketLambda α a N
  have hlam₁:1≤lam:=(le_max_left _ _).trans hlam
  have hlam₀:0<lam:=zero_lt_one.trans_le hlam₁
  have h₁:N^(3/4:ℝ)≤N:=by
    calc
      _≤N^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
      _=_:=Real.rpow_one _
  have h₂:N≤N^(3/2:ℝ):=by
    calc
      _=N^(1:ℝ):=(Real.rpow_one _).symm
      _≤_:=Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  intro x hx
  let S:=Icc (-(1/4:ℝ)) (1/4)
  have hx':x/lam∈S:=by
    have H:|x/lam|≤1/4:=by rw [abs_div,abs_of_pos hlam₀];exact (div_le_self (abs_nonneg _) hlam₁).trans (abs_le.mpr hx)
    exact ⟨by linarith [(abs_le.mp H).1],(abs_le.mp H).2⟩
  have H:‖glideNormalizedAmplitude s γ κ N N (x/lam)-glideNormalizedAmplitude s γ κ N N 0‖≤C*|x/lam|:=by
    have H:= (convex_Icc (-(1/4:ℝ)) (1/4)).norm_image_sub_le_of_norm_deriv_le
      (f:=glideNormalizedAmplitude s γ κ N N) (C:=C) (fun z _=>(glideNormalizedAmplitude_smooth s γ κ N N).differentiable (by norm_num) z)
      (fun z hz=>(hA N h₁ h₂ z (by convert hz using 1 <;> norm_num)).2.trans (le_max_right _ _)) (by unfold S;norm_num : (0:ℝ)∈S) hx'
    simpa only [Real.norm_eq_abs,sub_zero] using H
  have hX:|x/lam|≤(1/4)/lam:=by rw [abs_div,abs_of_pos hlam₀];exact div_le_div_of_nonneg_right (abs_le.mpr hx) hlam₀.le
  have hL:C/ε≤lam:=(le_max_right _ _).trans hlam
  have hE:C*|x/lam|≤ε/2:=by
    have H:=mul_le_mul_of_nonneg_left hX hC.le
    have H':C≤ε*lam:=by linarith only [(div_le_iff₀ hε).mp hL]
    have H'':C/lam≤ε:=(div_le_iff₀ hlam₀).mpr H'
    rw [show C*((1/4)/lam)=(C/lam)/4 by ring] at H
    linarith only [H,H'',hε]
  rw [dist_eq_norm] at h0
  have hZ:glideNormalizedAmplitude s γ κ N N 0=cubicRawFactor s γ κ N 1 0:=by unfold cubicRawFactor;rw [zero_div]
  have H':‖glideNormalizedAmplitude s γ κ N N (x/lam)-cubicRawFactor s γ κ N 1 0‖≤ε/2:=by rw [← hZ];exact H.trans hE
  unfold cubicRawFactor
  calc
    _=‖(glideNormalizedAmplitude s γ κ N N (x/lam)-glideNormalizedAmplitude s γ κ N N 0)+(glideNormalizedAmplitude s γ κ N N 0-1)‖:=by congr 1;ring
    _≤_:= (norm_add_le _ _).trans (by rw [hZ];linarith only [H',h0.le])

end
end R532
