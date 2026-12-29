module
public import R532.ActualBlowupFarLowRay

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualBlowup_high_decay_bounds {slo D:ℝ}(hslo:0<slo)(hslo1:slo≤1/2)(hD:0≤D):
    ∃M:ℝ,0<M∧∀s∈Icc slo (1/2),∀γ∈Icc (-D) D,∀κ∈Icc (-D) D,∀τ∈Icc (-D) D,∀x≥1,
      |actualFarHigh s γ κ τ x|≤M*x^(-slo/2)∧
      |deriv (actualFarHigh s γ κ τ) x|≤M*x^(-slo/2-1)∧
      |deriv (deriv (actualFarHigh s γ κ τ)) x|≤M*x^(-slo/2-2):=by
  let χ:ℝ→ℝ:=fun y=>1-actualFarBump y
  have hχ:ContDiff ℝ ∞ χ:=contDiff_const.sub actualFarBump.contDiff
  obtain ⟨C,hC,hEnvC⟩:=actualBlowup_cutoff_compact_bounds hslo1 hD χ hχ
  obtain ⟨P,hP,hEnv⟩:=actualBesselWeight_varying_envelope (D:=D) hslo hslo1 (show 0<slo/2 by positivity)
  let K:=1/2+3*D
  let E:=1+18*D
  let M:=C*(4:ℝ)^(slo/2+2)+P*(1+K+K^2+E)
  have hK:0≤K:=by dsimp[K];positivity
  have hE:0≤E:=by dsimp[E];positivity
  have hM:0<M:=by dsimp[M];positivity
  refine ⟨M,hM,fun s hs γ hγ κ hκ τ hτ x hx=>?_⟩
  let w:=actualFarHigh s γ κ τ
  let v:=actualPhysicalAmplitude s γ κ τ
  have hs0:0<s:=hslo.trans_le hs.1
  have hx0:0<x:=zero_lt_one.trans_le hx
  by_cases h4:x≤4
  · have hC': |w x|≤C∧|deriv w x|≤C∧|deriv (deriv w) x|≤C:=
      hEnvC s hs γ hγ κ hκ τ hτ x ⟨zero_le_one.trans hx,h4⟩
    have H(j:ℝ)(hj:0≤j)(hj2:j≤2):C≤M*x^(-slo/2-j):=by
      have hP':x^(slo/2+j)≤(4:ℝ)^(slo/2+2):=
        (Real.rpow_le_rpow hx0.le h4 (by positivity)).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      have hX:0<x^(slo/2+j):=Real.rpow_pos_of_pos hx0 _
      rw [show -slo/2-j= -(slo/2+j) by ring,Real.rpow_neg hx0.le,←div_eq_mul_inv]
      apply (le_div_iff₀ hX).2
      exact (mul_le_mul_of_nonneg_left hP' hC.le).trans (by dsimp[M]; exact le_add_of_nonneg_right (by positivity))
    exact ⟨hC'.1.trans (by simpa using H 0 le_rfl (by norm_num)),
      hC'.2.1.trans (H 1 (by norm_num) (by norm_num)),hC'.2.2.trans (H 2 (by norm_num) le_rfl)⟩
  · have hEq:=actualFarHigh_eq_amplitude (s:=s) (γ:=γ) (κ:=κ) (τ:=τ) (show 3<x by linarith)
    have hv:0<v x:=actualBesselWeight_pos s γ κ τ 1 x
    have hV0:v x≤P*x^(-slo/2):=by
      simpa only [v,actualPhysicalAmplitude,show -slo+slo/2= -slo/2 by ring] using
        (hEnv s hs γ hγ κ hκ τ hτ 1 le_rfl x hx0).2 hx
    have hD':|s|+|γ|+|κ|+|τ|≤K:=by
      dsimp[K];rw [abs_of_pos hs0];linarith [hs.2,abs_le.2 hγ,abs_le.2 hκ,abs_le.2 hτ]
    have hE':2*|s|+4*|γ|+6*|κ|+8*|τ|≤E:=by
      dsimp[E];rw [abs_of_pos hs0];linarith [hs.2,abs_le.2 hγ,abs_le.2 hκ,abs_le.2 hτ]
    have hV1:|deriv v x|≤v x*K/x:=(actualBesselWeight_deriv_bound s γ κ τ zero_lt_one hx0).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD' hv.le) hx0.le)
    have hV2:|deriv (deriv v) x|≤v x*(K^2+E)/x^2:=(actualPhysicalAmplitude_second_bound s γ κ τ hx).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by
        have hSq:=pow_le_pow_left₀ (show 0≤|s|+|γ|+|κ|+|τ| by positivity) hD' 2
        linarith only [hSq,hE']) hv.le) (sq_nonneg x))
    change |w x|≤M*x^(-slo/2)∧|deriv w x|≤M*x^(-slo/2-1)∧|deriv (deriv w) x|≤M*x^(-slo/2-2)
    change w=ᶠ[𝓝 x] v at hEq
    rw [hEq.eq_of_nhds,hEq.deriv_eq,hEq.deriv.deriv_eq,abs_of_pos hv]
    have hA:0≤C*(4:ℝ)^(slo/2+2):=by positivity
    have hP1:0≤P*K:=mul_nonneg hP.le hK
    have hP2:0≤P*K^2:=mul_nonneg hP.le (sq_nonneg K)
    have hP3:0≤P*E:=mul_nonneg hP.le hE
    have hM1:P≤M:=by dsimp[M];nlinarith only [hA,hP1,hP2,hP3]
    have hM2:P*K≤M:=by dsimp[M];nlinarith only [hA,hP.le,hP2,hP3]
    have hM3:P*(K^2+E)≤M:=by dsimp[M];nlinarith only [hA,hP.le,hP1]
    refine ⟨hV0.trans (mul_le_mul_of_nonneg_right hM1 (Real.rpow_nonneg hx0.le _)),?_,?_⟩
    · calc
        _≤v x*K/x:=hV1
        _≤P*x^(-slo/2)*K/x:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hV0 hK) hx0.le
        _=P*K*x^(-slo/2-1):=by rw [Real.rpow_sub hx0,Real.rpow_one];ring
        _≤_:=mul_le_mul_of_nonneg_right hM2 (Real.rpow_nonneg hx0.le _)
    · calc
        _≤v x*(K^2+E)/x^2:=hV2
        _≤P*x^(-slo/2)*(K^2+E)/x^2:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hV0 (by positivity)) (sq_nonneg _)
        _=P*(K^2+E)*x^(-slo/2-2):=by rw [Real.rpow_sub hx0,Real.rpow_two];ring
        _≤_:=mul_le_mul_of_nonneg_right hM3 (Real.rpow_nonneg hx0.le _)

end
end R532
