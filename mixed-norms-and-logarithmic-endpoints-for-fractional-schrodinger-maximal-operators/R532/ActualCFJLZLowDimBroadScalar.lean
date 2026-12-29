module
public import R532.ActualCFJLZLowDimApproximation

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff

theorem cfjlzLowDim_broad_scalar (C u v γ γ₀ b':ℝ)(hC:0≤C)(hu:0<u)(hv:v>γ₀+u/2)
    (hγ₀:0<γ₀)(hγ:γ₀<γ)(hb':0<b')(hGap:u/2<b'*(γ-γ₀)/2)
    (h95:γ₀+u/2<95):
    ∀ᶠ K:ℝ in atTop,∀lam ≥ K^(-5:ℝ),∀r:ℝ,K⁻¹≤r → r ≤ K^(-b'/2)→
      C*K^(-v)*lam+K^(-100:ℝ)≤K^(-u/2)*lam∧
      2*r^γ*lam+C*K^(-v)*lam+K^(-100:ℝ)≤r^γ₀*(K^(-u/2)*lam):=by
  have hExp1:0<b'*(γ-γ₀)/2-u/2:=sub_pos.mpr hGap
  have hExp2:0<v-γ₀-u/2:=by linarith
  have hExp3:0<95-γ₀-u/2:=by linarith
  have H1:∀ᶠK:ℝ in atTop,6≤K^(b'*(γ-γ₀)/2-u/2):=(tendsto_rpow_atTop hExp1).eventually (eventually_ge_atTop 6)
  have H2:∀ᶠK:ℝ in atTop,3*C≤K^(v-γ₀-u/2):=(tendsto_rpow_atTop hExp2).eventually (eventually_ge_atTop (3*C))
  have H3:∀ᶠK:ℝ in atTop,3≤K^(95-γ₀-u/2):=(tendsto_rpow_atTop hExp3).eventually (eventually_ge_atTop 3)
  filter_upwards [H1,H2,H3,eventually_ge_atTop (1:ℝ)] with K H1 H2 H3 hK lam hLam r hr hr'
  have hK0:0<K:=by linarith
  have hr0:0<r:=(inv_pos.mpr hK0).trans_le hr
  have hl0:0<lam:=(Real.rpow_pos_of_pos hK0 _).trans_le hLam
  have hR1:r≤1:=hr'.trans (Real.rpow_le_one_of_one_le_of_nonpos hK (by linarith))
  have hRp:0<r^γ₀:=Real.rpow_pos_of_pos hr0 _
  have hLow:K^(-γ₀)≤r^γ₀:=by
    rw [Real.rpow_neg hK0.le]
    have H:=Real.rpow_le_rpow (inv_nonneg.mpr hK0.le) hr hγ₀.le
    simpa [Real.inv_rpow hK0.le] using H
  have h1:6*r^(γ-γ₀)≤K^(-u/2):=by
    have h:=Real.rpow_le_rpow hr0.le hr' (sub_nonneg.mpr hγ.le)
    rw [←Real.rpow_mul hK0.le] at h
    have H:=mul_le_mul_of_nonneg_right H1 (Real.rpow_nonneg hK0.le ((-b'/2)*(γ-γ₀)))
    rw [←Real.rpow_add hK0,show b'*(γ-γ₀)/2-u/2+(-b'/2)*(γ-γ₀)= -u/2 by ring] at H
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans H
  have h2:3*C*K^(-v)≤K^(-u/2)*r^γ₀:=by
    have H:=mul_le_mul_of_nonneg_right H2 (Real.rpow_nonneg hK0.le (-v))
    rw [←Real.rpow_add hK0,show v-γ₀-u/2+ -v= -u/2+ -γ₀ by ring,Real.rpow_add hK0] at H
    exact H.trans (mul_le_mul_of_nonneg_left hLow (Real.rpow_nonneg hK0.le _))
  have h3:3*K^(-100:ℝ)≤K^(-u/2)*lam*r^γ₀:=by
    have H:=mul_le_mul_of_nonneg_right H3 (Real.rpow_nonneg hK0.le (-100))
    rw [←Real.rpow_add hK0,show 95-γ₀-u/2+(-100)=(-u/2)+(-5)+(-γ₀) by ring,
      Real.rpow_add hK0,Real.rpow_add hK0] at H
    exact H.trans (mul_le_mul (mul_le_mul_of_nonneg_left hLam (Real.rpow_nonneg hK0.le _)) hLow (Real.rpow_nonneg hK0.le _) (by positivity))
  have hTerm1:6*r^γ*lam≤r^γ₀*(K^(-u/2)*lam):=by
    have H:=mul_le_mul_of_nonneg_right h1 (mul_nonneg hRp.le hl0.le)
    rw [show 6*r^(γ-γ₀)*(r^γ₀*lam)=6*(r^(γ-γ₀)*r^γ₀)*lam by ring,←Real.rpow_add hr0,sub_add_cancel] at H
    convert H using 1 <;> ring
  have hTerm2:=mul_le_mul_of_nonneg_right h2 hl0.le
  have hMain:2*r^γ*lam+C*K^(-v)*lam+K^(-100:ℝ)≤r^γ₀*(K^(-u/2)*lam):=by
    nlinarith only [hTerm1,hTerm2,h3]
  have hRpow:r^γ₀≤1:=Real.rpow_le_one hr0.le hR1 hγ₀.le
  have hErr:C*K^(-v)*lam+K^(-100:ℝ)≤r^γ₀*(K^(-u/2)*lam):=by
    have H:0≤2*r^γ*lam:=by positivity
    linarith only [H,hMain]
  refine ⟨hErr.trans ?_,hMain⟩
  simpa using mul_le_mul_of_nonneg_right hRpow (mul_nonneg (Real.rpow_nonneg hK0.le _) hl0.le)

end R532.CFJLZSelection
