module
public import R532.ActualKernelEnvelopeNonstationary

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualEnvelopeRight_physical_upper {α T N:ℝ}(hα:0<α)(hα1:α<1)(hT:0<T)
    (hN:1≤N)(hTN:T≤N^α):
    N*actualEnvelopeRight α T≤(2:ℝ)^(1/(1-α))*N^(1/(1-α)):=by
  let p:=1/(1-α)
  have hp:0<p:=one_div_pos.mpr (sub_pos.mpr hα1)
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hB:actualEnvelopeRight α T≤(2:ℝ)^p*N^(α*p):=by
    unfold actualEnvelopeRight
    change (2*α*T)^p≤_
    rw [Real.rpow_mul hN0.le,←Real.mul_rpow (by norm_num) (Real.rpow_nonneg hN0.le _)]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith only [hTN,mul_nonneg (sub_nonneg.mpr hα1.le) hT.le]) hp.le
  calc
    _ ≤ N*((2:ℝ)^p*N^(α*p)):=mul_le_mul_of_nonneg_left hB hN0.le
    _ = _:=by
      rw [mul_left_comm]
      change (2:ℝ)^p*(N*N^(α*p))=2^p*N^p
      congr 1
      calc
        N*N^(α*p)=N^(1:ℝ)*N^(α*p):=by rw [Real.rpow_one]
        _=N^p:=by
          rw [←Real.rpow_add hN0,show 1+α*p=p by dsimp[p];field_simp <;> ring]

theorem actualEnvelopeRight_normalized_power {α T N s:ℝ}(hα:0<α)(hα1:α<1)(hT:0<T)
    (hN:1≤N)(hTN:T≤N^α)(hb:1≤actualEnvelopeRight α T):
    (actualEnvelopeRight α T)^(1/2-s)≤
      (2:ℝ)^(max (1/2-s) 0/(1-α))*N^((α/(1-α))*max (1/2-s) 0):=by
  let p:=1/(1-α)
  let e:=max (1/2-s) 0
  have he:0≤e:=le_max_right _ _
  have hp:0<p:=one_div_pos.mpr (sub_pos.mpr hα1)
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hb0:0<actualEnvelopeRight α T:=zero_lt_one.trans_le hb
  have H:=actualEnvelopeRight_physical_upper hα hα1 hT hN hTN
  have hU:actualEnvelopeRight α T≤(2:ℝ)^p*N^(p-1):=by
    rw [Real.rpow_sub hN0,Real.rpow_one,←mul_div_assoc]
    apply (le_div_iff₀ hN0).2
    change N*actualEnvelopeRight α T≤(2:ℝ)^p*N^p at H
    simpa only [mul_comm] using H
  calc
    _ ≤ (actualEnvelopeRight α T)^e:=Real.rpow_le_rpow_of_exponent_le hb (le_max_left _ _)
    _ ≤ ((2:ℝ)^p*N^(p-1))^e:=Real.rpow_le_rpow hb0.le hU he
    _ = _:=by
      rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hN0.le _),
        ←Real.rpow_mul (by norm_num : (0:ℝ)≤2),←Real.rpow_mul hN0.le]
      have H1:p*e=e/(1-α):=by dsimp[p];ring
      have H2:(p-1)*e=(α/(1-α))*e:=by dsimp[p];field_simp <;> ring
      rw [H1,H2]

/-- Actual normalized stationary-window estimate with no power-loss in
the logarithmic weight. The polynomial frequency comparison is exact. -/
theorem actualEnvelope_stationary_window {α s N T:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)
    (hN:1≤N)(hT:0<T)(hTN:T≤N^α)(hb:1≤actualEnvelopeRight α T)
    (γ κ τ:ℝ){A:ℝ}(hA:0<A)
    (hWeight:∀y:ℝ,1≤y→y≤(2:ℝ)^(1/(1-α))*N^(1/(1-α)-1)→
      actualLogWeight γ κ τ N/actualLogWeight γ κ τ (N*y)≤A):
    let a:=max 1 (actualEnvelopeLeft α T)
    let b:=actualEnvelopeRight α T
    let K:=(4:ℝ)^(1/(1-α))
    let D:=|s|+|γ|+|κ|+|τ|
    ‖∫y in a..b,actualEnvelopeOscillation α (-1) s γ κ τ N T y‖≤
      10*A*K^s*(1+D*K)*Real.sqrt (2/(1-α))*b^(1/2-s):=by
  let a:=max 1 (actualEnvelopeLeft α T)
  let b:=actualEnvelopeRight α T
  let K:=(4:ℝ)^(1/(1-α))
  let D:=|s|+|γ|+|κ|+|τ|
  let v:=actualBesselWeight s γ κ τ N
  let f:=actualEnvelopePhase α (-1) T
  let u:=actualEnvelopeSlope α (-1) T
  let du:=actualEnvelopeCurvature α T
  have hD:0≤D:=by dsimp[D];positivity
  have hK:0<K:=Real.rpow_pos_of_pos (by norm_num) _
  have ha:1≤a:=le_max_left _ _
  have ha0:0<a:=zero_lt_one.trans_le ha
  have hb0:0<b:=zero_lt_one.trans_le hb
  have hab:a≤b:=max_le hb (actualEnvelopeLeft_le_Right hα hα1 hT)
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hNbound:b≤(2:ℝ)^(1/(1-α))*N^(1/(1-α)-1):=by
    have H:=actualEnvelopeRight_physical_upper hα hα1 hT hN hTN
    rw [Real.rpow_sub hN0,Real.rpow_one,←mul_div_assoc]
    apply (le_div_iff₀ hN0).2
    simpa only [mul_comm] using H
  have hBdiv:b/K=actualEnvelopeLeft α T:=by
    rw [show b=K*actualEnvelopeLeft α T from actualEnvelopeRight_eq α T hα hα1 hT]
    field_simp [hK.ne']
  have hVbound(y)(hy:y∈Icc a b):v y≤A*K^s*b^(-s):=by
    have hy0:0<y:=ha0.trans_le hy.1
    have hy1:1≤y:=ha.trans hy.1
    have hRatio:=hWeight y hy1 (hy.2.trans hNbound)
    have hAct:=actualBesselWeight_exact s γ κ τ hN y
    have hPow: (actualJapanese (N*y)/N)^(-s)≤y^(-s):=(actualBesselWeight_power_bound hs hN hy0).1
    have hyB:b/K≤y:=by rw [hBdiv];exact (le_max_right _ _).trans hy.1
    change actualBesselWeight s γ κ τ N y≤_
    rw [hAct]
    calc
      _ ≤ y^(-s)*A:=mul_le_mul hPow hRatio (div_nonneg (actualLogWeight_pos γ κ τ N).le
        (actualLogWeight_pos γ κ τ (N*y)).le) (Real.rpow_nonneg hy0.le _)
      _ ≤ (b/K)^(-s)*A:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (div_pos hb0 hK) hyB (neg_nonpos.mpr hs.le)) hA.le
      _ = _:=by rw [Real.div_rpow hb0.le hK.le,Real.rpow_neg hK.le s,div_inv_eq_mul];ring
  let M:=A*K^s*b^(-s)
  have hM:0≤M:=by dsimp[M];positivity
  have hDer(y)(hy:y∈Icc a b):|deriv v y|≤M*D*K/b:=by
    have hy0:0<y:=ha0.trans_le hy.1
    have hyB:b/K≤y:=by rw [hBdiv];exact (le_max_right _ _).trans hy.1
    refine (actualBesselWeight_deriv_bound s γ κ τ hN0 hy0).trans ?_
    change v y*D/y≤_
    calc
      _ ≤ M*D/y:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hVbound y hy) hD) hy0.le
      _ ≤ M*D/(b/K):=div_le_div_of_nonneg_left (mul_nonneg hM hD) (div_pos hb0 hK) hyB
      _ = _:=by rw [div_div_eq_mul_div]
  have hV:ContDiff ℝ 1 v:=(actualBesselWeight_smooth s γ κ τ N).of_le (by simp)
  have hF:ContinuousOn f (Icc a b):=(actualEnvelopePhase_continuous hα (-1) T).continuousOn
  have hU:ContinuousOn u (Icc a b):=actualEnvelopeSlope_continuousOn α (-1) T ha0
  have hDU:ContinuousOn du (Icc a b):=actualEnvelopeCurvature_continuousOn α T ha0
  let k:ℝ:=(1-α)/(2*b)
  have hk:0<k:=div_pos (sub_pos.mpr hα1) (by positivity)
  have hS:∀y∈Icc a b,du y≤ -k:=fun y hy=>actualEnvelopeCurvature_stationary hα hα1 hT (ha0.trans_le hy.1) hy.2
  have H:=actualOscillation_second_weighted hab hk f u du hF hU hDU
    (fun y hy=>actualEnvelopePhase_hasDeriv α (-1) T (ha0.trans_le hy.1))
    (fun y hy=>actualEnvelopeSlope_hasDeriv α (-1) T (ha0.trans_le hy.1))
    (Or.inr hS) (fun y=>(v y:ℂ)) (fun y=>((deriv v y:ℝ):ℂ))
    (Complex.continuous_ofReal.comp_continuousOn hV.continuous.continuousOn)
    (Complex.continuous_ofReal.comp_continuousOn hV.continuous_deriv_one.continuousOn)
    (fun y _=>(hV.differentiable (by norm_num) y).hasDerivAt.ofReal_comp)
  simp only [Complex.norm_real,Real.norm_eq_abs] at H
  rw [abs_of_pos (show 0<v b from actualBesselWeight_pos s γ κ τ N b)] at H
  have hI:(∫y in a..b,|deriv v y|)≤M*D*K:=by
    calc
      _ ≤ ∫y in a..b,M*D*K/b:=intervalIntegral.integral_mono_on hab
        (hV.continuous_deriv_one.abs.intervalIntegrable _ _) intervalIntegrable_const hDer
      _ = (b-a)*(M*D*K/b):=by rw [intervalIntegral.integral_const,smul_eq_mul]
      _ ≤ b*(M*D*K/b):=mul_le_mul_of_nonneg_right (by linarith [ha0.le]) (by positivity)
      _ = _:=by field_simp
  change ‖∫y in a..b,(v y:ℂ)*actualPhaseExp f y‖≤_
  refine H.trans ?_
  calc
    _ ≤ (10/Real.sqrt k)*(M+M*D*K):=mul_le_mul_of_nonneg_left
      (add_le_add (hVbound b ⟨hab,le_rfl⟩) hI) (by positivity)
    _ = _:=by
      change _=10*A*K^s*(1+D*K)*Real.sqrt (2/(1-α))*b^(1/2-s)
      have hSqrt:1/Real.sqrt k=Real.sqrt (2/(1-α))*b^(1/2:ℝ):=by
        unfold k
        rw [one_div,←Real.sqrt_inv,show ((1-α)/(2*b))⁻¹=(2/(1-α))*b by field_simp,
          Real.sqrt_mul (by positivity)]
        congr 1
        exact Real.sqrt_eq_rpow b
      have H1:10/Real.sqrt k=10*(Real.sqrt (2/(1-α))*b^(1/2:ℝ)):=by rw [←hSqrt];ring
      rw [H1,Real.rpow_sub hb0]
      dsimp[M]
      rw [Real.rpow_neg hb0.le s]
      ring

end
end R532
