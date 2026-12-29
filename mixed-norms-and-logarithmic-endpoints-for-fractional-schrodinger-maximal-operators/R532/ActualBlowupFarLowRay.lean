module
public import R532.ActualBlowupFarHighRay

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualBlowup_lowWave_derivative_bounds {α A:ℝ}(hα:0<α)(hα1:α<1)(hA:0<A)(s γ κ τ:ℝ)
    (hBound:∀x∈Icc (0:ℝ) 4,|actualFarLow s γ κ τ x|≤A∧
      |deriv (actualFarLow s γ κ τ) x|≤A∧|deriv (deriv (actualFarLow s γ κ τ)) x|≤A):
    ∀t:ℝ,|t| ≤ 1→∀x:ℝ,0<x→x≤4→
      ‖actualFarLowWaveD α s γ κ τ t x‖≤40*A*x^(α-1)∧
      ‖actualFarLowWaveDD α s γ κ τ t x‖≤40*A*x^(α-2):=by
  intro t ht x hx hx4
  let w:=actualFarLow s γ κ τ
  let u:=t*α*x^(α-1)
  let du:=t*α*(α-1)*x^(α-2)
  let P:=actualPhaseExp (fun y=>t*y^α) x
  have H:=hBound x ⟨hx.le,hx4⟩
  have hP:‖P‖=1:=actualPhaseExp_norm _ _
  have hU:|u| ≤ x^(α-1):=by
    unfold u
    rw [abs_mul,abs_mul,abs_of_pos hα,abs_of_nonneg (Real.rpow_nonneg hx.le _)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hx.le _) (by nlinarith only [mul_le_mul_of_nonneg_right ht hα.le,hα1.le])
  have hDU:|du| ≤ x^(α-2):=by
    unfold du
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos hα,abs_of_neg (sub_neg.mpr hα1),abs_of_nonneg (Real.rpow_nonneg hx.le _)]
    apply mul_le_of_le_one_left (Real.rpow_nonneg hx.le _)
    have hTα:|t| * α≤1:=(mul_le_mul_of_nonneg_right ht hα.le).trans (by linarith)
    rw [neg_sub]
    exact (mul_le_mul_of_nonneg_right hTα (sub_nonneg.mpr hα1.le)).trans (by linarith)
  have hPow1:1≤4*x^(α-1):=by
    have H:x^(1-α)≤4:=(Real.rpow_le_rpow hx.le hx4 (sub_nonneg.mpr hα1.le)).trans
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4) (show 1-α≤1 by linarith))
    rw [show α-1= -(1-α) by ring,Real.rpow_neg hx.le,←div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).2 (by simpa using H)
  have hPow2:1≤16*x^(α-2):=by
    have H:x^(2-α)≤16:=(Real.rpow_le_rpow hx.le hx4 (by linarith)).trans
      (by have H:=Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4) (show 2-α≤2 by linarith); rw [Real.rpow_two] at H; norm_num at H ⊢; exact H)
    rw [show α-2= -(2-α) by ring,Real.rpow_neg hx.le,←div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).2 (by simpa using H)
  have hPow3:x^(α-1)≤4*x^(α-2):=by
    rw [show α-1=(α-2)+1 by ring,Real.rpow_add hx,Real.rpow_one]
    simpa only [mul_comm (4:ℝ)] using mul_le_mul_of_nonneg_left hx4 (Real.rpow_nonneg hx.le (α-2))
  have hPow4:(x^(α-1))^2≤4*x^(α-2):=by
    have H:x^α≤4:=(Real.rpow_le_rpow hx.le hx4 hα.le).trans
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4) hα1.le)
    rw [←Real.rpow_natCast,←Real.rpow_mul hx.le]
    norm_num
    rw [show (α-1)*2=(α-2)+α by ring,Real.rpow_add hx]
    simpa only [mul_comm (4:ℝ)] using mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hx.le (α-2))
  have hw:|w x|≤A:=H.1
  have hd:|deriv w x|≤A:=H.2.1
  have hdd:|deriv (deriv w) x|≤A:=H.2.2
  constructor
  · unfold actualFarLowWaveD
    change ‖((((deriv w x:ℝ):ℂ)+((u*w x:ℝ):ℂ)*Complex.I)*P)‖≤_
    rw [norm_mul,hP,mul_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
    have H1:=mul_le_mul hU hw (abs_nonneg _) (Real.rpow_nonneg hx.le (α-1))
    calc
      _ ≤ A+x^(α-1)*A:=add_le_add hd H1
      _ ≤ _:=by nlinarith only [mul_le_mul_of_nonneg_left hPow1 hA.le, mul_nonneg hA.le (Real.rpow_nonneg hx.le (α-1))]
  · unfold actualFarLowWaveDD
    have hUeq:2*t*α*x^(α-1)=2*u:=by dsimp[u];ring
    rw [hUeq]
    change ‖((((deriv (deriv w) x:ℝ):ℂ)+
      ((2*u*deriv w x+du*w x:ℝ):ℂ)*Complex.I-((u^2*w x:ℝ):ℂ))*P)‖≤_
    rw [norm_mul,hP,mul_one]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add_left (norm_add_le _ _) _).trans ?_
    simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
    have HB:|2*u*deriv w x+du*w x|≤2*x^(α-1)*A+x^(α-2)*A:=by
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
      exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hU (by norm_num)) hd (abs_nonneg _) (by positivity))
        (mul_le_mul hDU hw (abs_nonneg _) (Real.rpow_nonneg hx.le (α-2)))
    have Hsq:|u|^2≤4*x^(α-2):=(pow_le_pow_left₀ (abs_nonneg _) hU 2).trans hPow4
    calc
      _ ≤ A+(2*x^(α-1)*A+x^(α-2)*A)+(4*x^(α-2))*A:=
        add_le_add (add_le_add hdd HB) (mul_le_mul Hsq hw (abs_nonneg _) (by positivity))
      _ ≤ _:=by nlinarith only [mul_le_mul_of_nonneg_left hPow2 hA.le,mul_le_mul_of_nonneg_right hPow3 hA.le,
        mul_nonneg hA.le (Real.rpow_nonneg hx.le (α-2))]


theorem actualBlowup_low_cosine {α A:ℝ}(hα:0<α)(hα1:α<1)(hA:0<A)(s γ κ τ:ℝ)
    (hBound:∀x∈Icc (0:ℝ) 4,|actualFarLow s γ κ τ x|≤A∧
      |deriv (actualFarLow s γ κ τ) x|≤A∧|deriv (deriv (actualFarLow s γ κ τ)) x|≤A):
    ∀t:ℝ,|t| ≤ 1→∀r≥1,
      ‖∫x in (0:ℝ)..4,actualFarLowWave α s γ κ τ t x*(Real.cos (r*x):ℂ)‖≤
      40*A*(1/α+1+1/(1-α))*r^(-1-α):=by
  intro t ht r hr
  have hz:=actualFarLowWave_zero_jet α s γ κ τ t
  exact actualFarCosine_bound hα hα1 (show 0<40*A by positivity) hr _ _ _
    (actualFarLowWave_continuous hα s γ κ τ t)
    (fun x hx=>actualFarLowWave_hasDeriv α s γ κ τ t hx)
    (fun x hx=>actualFarLowWaveD_hasDeriv α s γ κ τ t hx)
    (fun a ha=>actualFarLowWaveDD_continuousOn α s γ κ τ t ha)
    (actualBlowup_lowWave_derivative_bounds hα hα1 hA s γ κ τ hBound t ht) hz.1 hz.2

end
end R532
