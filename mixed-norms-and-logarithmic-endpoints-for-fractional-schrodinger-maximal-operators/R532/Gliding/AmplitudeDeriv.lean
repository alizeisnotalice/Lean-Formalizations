module
public import R532.Gliding.LogRatio
public import R532.Gliding.Bandpass

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section

theorem glideJapanese_derivative (x:ℝ):
    HasDerivAt actualJapanese (x/actualJapanese x) x:=by
  unfold actualJapanese
  have h:0<(1+x^2):=by positivity
  have H:=(((hasDerivAt_id x).pow 2).const_add 1).sqrt h.ne'
  convert H using 1 <;> simp only [id_eq,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] <;> ring

theorem glideJapanese_deriv_bounds {x:ℝ}(hx:0<x):
    0≤deriv actualJapanese x ∧ deriv actualJapanese x≤actualJapanese x/x:=by
  rw [(glideJapanese_derivative x).deriv]
  have hJ:0<actualJapanese x:=zero_lt_one.trans_le (actualJapanese_ge_one _)
  constructor
  · exact div_nonneg hx.le hJ.le
  · apply (div_le_div_iff₀ hJ hx).mpr
    unfold actualJapanese
    rw [← pow_two,← pow_two,Real.sq_sqrt (by positivity)]
    linarith

theorem glideLogLevel_derivative (j:ℕ)(x:ℝ):
    HasDerivAt (actualLogLevel (j+1)) (deriv (actualLogLevel j) x/(Real.exp 1+actualLogLevel j x)) x:=by
  have h:(Real.exp 1+actualLogLevel j x)≠0:=by have H:=actualLogLevel_ge_one j x; positivity
  have H:=((actualLogLevel_smooth j).differentiable (by norm_num) x).hasDerivAt.const_add (Real.exp 1)
  exact H.log h

theorem glideLogLevel_deriv_ratio {x:ℝ}(hx:0<x)(j:ℕ):
    0≤deriv (actualLogLevel j) x ∧ deriv (actualLogLevel j) x≤actualLogLevel j x/x:=by
  induction j with
  | zero=>exact glideJapanese_deriv_bounds hx
  | succ j ih=>
    rw [(glideLogLevel_derivative j x).deriv]
    have hL:0<actualLogLevel j x:=actualLogLevel_pos j x
    have hNext:1≤actualLogLevel (j+1) x:=actualLogLevel_ge_one _ _
    constructor
    · exact div_nonneg ih.1 (by positivity)
    · calc
        _≤(actualLogLevel j x/x)/(Real.exp 1+actualLogLevel j x):=div_le_div_of_nonneg_right ih.2 (by positivity)
        _≤1/x:=by
          apply (div_le_div_iff₀ (by positivity) hx).mpr
          have H:0≤Real.exp 1:=Real.exp_nonneg _
          field_simp
          linarith
        _≤_:=div_le_div_of_nonneg_right hNext hx.le

def glidePowerAmplitude (s γ κ x:ℝ):ℝ:=
  actualJapanese x^(-s)*(actualLogLevel 2 x)^(-γ)*(actualLogLevel 3 x)^(-κ)

theorem glidePowerAmplitude_pos (s γ κ x:ℝ):0<glidePowerAmplitude s γ κ x:=by
  unfold glidePowerAmplitude
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le (actualJapanese_ge_one _)) _) (Real.rpow_pos_of_pos (actualLogLevel_pos _ _) _)) (Real.rpow_pos_of_pos (actualLogLevel_pos _ _) _)

theorem glidePowerAmplitude_smooth (s γ κ:ℝ):ContDiff ℝ (⊤:ℕ∞) (glidePowerAmplitude s γ κ):=by
  have h:=((glideRpow_comp glideJapanese_temperate actualJapanese_ge_one (-s)).mul
    (glideRpow_comp (glideLogLevel_temperate 2) (actualLogLevel_ge_one 2) (-γ))).mul
      (glideRpow_comp (glideLogLevel_temperate 3) (actualLogLevel_ge_one 3) (-κ))
  exact h.1

theorem glidePowerAmplitude_derivative (s γ κ x:ℝ):
    deriv (glidePowerAmplitude s γ κ) x=
      glidePowerAmplitude s γ κ x*
        ((-s)*(deriv actualJapanese x/actualJapanese x)+(-γ)*(deriv (actualLogLevel 2) x/actualLogLevel 2 x)+(-κ)*(deriv (actualLogLevel 3) x/actualLogLevel 3 x)):=by
  let J:=actualJapanese
  let L:=actualLogLevel 2
  let M:=actualLogLevel 3
  have hJ:0<J x:=zero_lt_one.trans_le (actualJapanese_ge_one x)
  have hL:0<L x:=actualLogLevel_pos 2 x
  have hM:0<M x:=actualLogLevel_pos 3 x
  have hJd:=((actualJapanese_smooth.differentiable (by norm_num) x).hasDerivAt.rpow_const (p:= -s) (Or.inl hJ.ne'))
  have hLd:=(((actualLogLevel_smooth 2).differentiable (by norm_num) x).hasDerivAt.rpow_const (p:= -γ) (Or.inl hL.ne'))
  have hMd:=(((actualLogLevel_smooth 3).differentiable (by norm_num) x).hasDerivAt.rpow_const (p:= -κ) (Or.inl hM.ne'))
  have h:=((hJd.mul hLd).mul hMd).deriv
  unfold glidePowerAmplitude
  have hEq:(fun x=>actualJapanese x^(-s)*actualLogLevel 2 x^(-γ)*actualLogLevel 3 x^(-κ))=((fun y=>actualJapanese y^(-s))*(fun y=>actualLogLevel 2 y^(-γ)))*(fun y=>actualLogLevel 3 y^(-κ)):=rfl
  rw [hEq,h]
  simp only [Pi.mul_apply]
  change _ = _
  rw [show -s-1= -s+(-1) by ring,show -γ-1= -γ+(-1) by ring,show -κ-1= -κ+(-1) by ring,
    Real.rpow_add hJ,Real.rpow_add hL,Real.rpow_add hM]
  simp only [Real.rpow_neg_one,div_eq_mul_inv]
  ring

theorem glidePowerAmplitude_deriv_bound {x:ℝ}(hx:0<x)(s γ κ:ℝ):
    x*|deriv (glidePowerAmplitude s γ κ) x|≤(|s|+|γ|+|κ|)*glidePowerAmplitude s γ κ x:=by
  have hJ:=glideJapanese_deriv_bounds hx
  have hL:=glideLogLevel_deriv_ratio hx 2
  have hM:=glideLogLevel_deriv_ratio hx 3
  have hJp:0<actualJapanese x:=zero_lt_one.trans_le (actualJapanese_ge_one _)
  have h₁:0≤deriv actualJapanese x/actualJapanese x ∧ deriv actualJapanese x/actualJapanese x≤1/x:=by
    refine ⟨div_nonneg hJ.1 hJp.le,?_⟩
    apply (div_le_div_iff₀ hJp hx).mpr
    exact (le_div_iff₀ hx).mp hJ.2 |>.trans_eq (one_mul _).symm
  have h₂(j:ℕ):0≤deriv (actualLogLevel j) x/actualLogLevel j x ∧ deriv (actualLogLevel j) x/actualLogLevel j x≤1/x:=by
    have hj:=glideLogLevel_deriv_ratio hx j
    refine ⟨div_nonneg hj.1 (actualLogLevel_pos j x).le,?_⟩
    apply (div_le_div_iff₀ (actualLogLevel_pos j x) hx).mpr
    exact (le_div_iff₀ hx).mp hj.2 |>.trans_eq (one_mul _).symm
  rw [glidePowerAmplitude_derivative,abs_mul,abs_of_pos (glidePowerAmplitude_pos _ _ _ _)]
  have hAbs:|(-s)*(deriv actualJapanese x/actualJapanese x)+(-γ)*(deriv (actualLogLevel 2) x/actualLogLevel 2 x)+(-κ)*(deriv (actualLogLevel 3) x/actualLogLevel 3 x)| ≤
    (|s|+|γ|+|κ|)/x:=by
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    simp only [abs_mul,abs_neg,abs_of_nonneg h₁.1,abs_of_nonneg (h₂ 2).1,abs_of_nonneg (h₂ 3).1]
    rw [add_div,add_div]
    simp only [one_div] at h₁ h₂
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁.2 (abs_nonneg _)) (mul_le_mul_of_nonneg_left (h₂ 2).2 (abs_nonneg _))) (mul_le_mul_of_nonneg_left (h₂ 3).2 (abs_nonneg _))
  calc
    _≤x*(glidePowerAmplitude s γ κ x*((|s|+|γ|+|κ|)/x)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAbs (glidePowerAmplitude_pos _ _ _ _).le) hx.le
    _=_:=by field_simp

end
end R532
