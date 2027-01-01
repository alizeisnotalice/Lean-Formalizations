module
public import R587.ActualRadialProjectionMoments
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory intervalIntegral Set
open scoped Real

/-- Smooth prefactor in the exact Kesten radial moment after cancelling
one sine. Its derivative bound is global, including the endpoint. -/
def gapPrefactor (θ:ℝ):ℝ:=Real.sin θ/gppwD θ
def gapPrefactorDeriv (θ:ℝ):ℝ:=
  Real.cos θ/gppwD θ - (Real.sin θ*(6*Real.cos θ*Real.sin θ))/(gppwD θ)^2

theorem gapPrefactor_cont:Continuous gapPrefactor:=
  Real.continuous_sin.div gppwD_cont (fun _=>(gppwD_pos _).ne')

theorem gapPrefactorDeriv_cont:Continuous gapPrefactorDeriv:=by
  unfold gapPrefactorDeriv
  apply Continuous.sub (Real.continuous_cos.div gppwD_cont (fun x=>(gppwD_pos x).ne'))
  apply Continuous.div _ (gppwD_cont.pow 2) (fun x=>pow_ne_zero _ (gppwD_pos x).ne')
  fun_prop

theorem gppwD_hasDerivAt (θ:ℝ):HasDerivAt gppwD (6*Real.cos θ*Real.sin θ) θ:=by
  unfold gppwD
  convert (hasDerivAt_const θ (4:ℝ)).sub ((Real.hasDerivAt_cos θ).pow 2 |>.const_mul 3) using 1
  ring

theorem gapPrefactor_hasDerivAt (θ:ℝ):HasDerivAt gapPrefactor (gapPrefactorDeriv θ) θ:=by
  unfold gapPrefactor gapPrefactorDeriv
  convert (Real.hasDerivAt_sin θ).div (gppwD_hasDerivAt θ) (gppwD_pos θ).ne' using 1
  field_simp [(gppwD_pos θ).ne']

theorem gapPrefactor_zero:gapPrefactor 0=0:=by simp [gapPrefactor]

theorem gapPrefactor_bound {θ:ℝ}(hθ:0≤θ):|gapPrefactor θ|≤θ:=by
  rw [gapPrefactor,abs_div,abs_of_pos (gppwD_pos θ)]
  apply (div_le_iff₀ (gppwD_pos θ)).mpr
  have h:=Real.abs_sin_le_abs (x:=θ)
  rw [abs_of_nonneg hθ] at h
  exact h.trans (by nlinarith [mul_nonneg hθ (sub_nonneg.mpr (gppwD_ge θ))])

theorem gapPrefactorDeriv_bound (θ:ℝ):|gapPrefactorDeriv θ|≤7:=by
  unfold gapPrefactorDeriv
  apply (abs_sub _ _).trans
  simp only [abs_div,abs_of_pos (gppwD_pos θ),abs_of_nonneg (sq_nonneg (gppwD θ))]
  have h₁:|Real.cos θ|/gppwD θ≤1:=(div_le_iff₀ (gppwD_pos θ)).mpr
    (by linarith [Real.abs_cos_le_one θ,gppwD_ge θ])
  have h₂:|Real.sin θ*(6*Real.cos θ*Real.sin θ)|≤6:=by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(6:ℝ))]
    have hinner:6 * |Real.cos θ| * |Real.sin θ| ≤ 6:=by
      calc
        _≤(6:ℝ)*1*1:=mul_le_mul
          (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (by norm_num))
          (Real.abs_sin_le_one θ) (abs_nonneg _) (by positivity)
        _=6:=by norm_num
    exact (mul_le_mul (Real.abs_sin_le_one θ) hinner (by positivity) (by norm_num)).trans_eq (by ring)

  have h₃:|Real.sin θ*(6*Real.cos θ*Real.sin θ)|/(gppwD θ)^2≤6:=by
    apply (div_le_iff₀ (sq_pos_of_pos (gppwD_pos θ))).mpr
    nlinarith [gppwD_ge θ]
  linarith

/-- True oscillatory integral by parts. For all positive real
frequencies t, the interval near the spectral edge yields O(a/t). -/
theorem gapPrefactor_sin_integral {a t:ℝ}(ha:0≤a)(ht:0<t):
    |∫ θ in (0:ℝ)..a,gapPrefactor θ*Real.sin (t*θ)|≤8*a/t:=by
  let v:ℝ→ℝ:=fun θ=>-Real.cos (t*θ)/t
  have hv:Continuous v:=by dsimp [v];fun_prop
  have hv' (x:ℝ):HasDerivAt v (Real.sin (t*x)) x:=by
    dsimp [v]
    convert (((Real.hasDerivAt_cos (t*x)).comp x ((hasDerivAt_id x).const_mul t)).neg.div_const t) using 1
    · funext y;dsimp <;> ring
    · field_simp [ht.ne'] <;> ring
  have hIBP:=integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=0) (b:=a) gapPrefactor_cont.continuousOn hv.continuousOn
    (fun x _=>gapPrefactor_hasDerivAt x) (fun x _=>hv' x)
    (gapPrefactorDeriv_cont.intervalIntegrable 0 a)
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 a)
  rw [hIBP,gapPrefactor_zero,zero_mul,sub_zero]
  have hb:∀x,|v x|≤1/t:=by
    intro x
    dsimp [v]
    rw [abs_div,abs_neg,abs_of_pos ht]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) ht.le
  have h₁:|gapPrefactor a*v a|≤a/t:=by
    rw [abs_mul]
    exact (mul_le_mul (gapPrefactor_bound ha) (hb a) (abs_nonneg _) ha).trans_eq (by ring)
  have h₂:|∫ θ in (0:ℝ)..a,gapPrefactorDeriv θ*v θ|≤7*a/t:=by
    have H:=norm_integral_le_of_norm_le_const (a:=0) (b:=a)
      (f:=fun θ=>gapPrefactorDeriv θ*v θ) (C:=7/t) (fun θ _=>by
        rw [Real.norm_eq_abs,abs_mul]
        exact (mul_le_mul (gapPrefactorDeriv_bound θ) (hb θ) (abs_nonneg _) (by norm_num)).trans_eq (by ring))
    rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg ha] at H
    exact H.trans_eq (by ring)
  exact (abs_sub _ _).trans (add_le_add h₁ h₂ |>.trans_eq (by ring))

/-- Exact sine representation valid also when m=1, where the second
sine term vanishes. -/
theorem gapRadial_sine {m:ℕ}(hm:1 ≤ m)(θ:ℝ):
    gppwP m (Real.cos θ)*gppwWeight θ=
      gapPrefactor θ*(Real.sin (((m:ℝ)+1)*θ)-1/3*Real.sin (((m:ℝ)-1)*θ)):=by
  have he:gppwP m (Real.cos θ)*Real.sin θ=
      Real.sin (((m:ℝ)+1)*θ)-1/3*Real.sin (((m:ℝ)-1)*θ):=by
    by_cases hm':m=1
    · subst m
      simp
      rw [show (1:ℝ)+1=2 by norm_num,Real.sin_two_mul]
      ring
    · obtain ⟨n,rfl⟩:∃n,m=n+2:=⟨m-2,by omega⟩
      have H:=gppwP_trig n θ
      convert H using 2 <;> push_cast <;> ring
  unfold gapPrefactor gppwWeight
  rw [show gppwP m (Real.cos θ)*(Real.sin θ^2/gppwD θ)=
    Real.sin θ/gppwD θ*(gppwP m (Real.cos θ)*Real.sin θ) by ring,he]

theorem gapRadial_integral_bound {m:ℕ}(hm:1 ≤ m){a:ℝ}(ha:0≤a):
    |∫ θ in (0:ℝ)..a,gppwP m (Real.cos θ)*gppwWeight θ|≤24*a/m:=by
  simp_rw [gapRadial_sine hm]
  have h₁:=gapPrefactor_sin_integral ha (show 0<(m:ℝ)+1 by positivity)
  have hcont (t:ℝ):Continuous (fun θ=>gapPrefactor θ*Real.sin (t*θ)):=
    gapPrefactor_cont.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hE : (fun θ=>gapPrefactor θ*(Real.sin (((m:ℝ)+1)*θ)-1/3*Real.sin (((m:ℝ)-1)*θ)))=
      (fun θ=>gapPrefactor θ*Real.sin (((m:ℝ)+1)*θ)-(1/3)*(gapPrefactor θ*Real.sin (((m:ℝ)-1)*θ))):=by funext θ;ring
  rw [hE,intervalIntegral.integral_sub ((hcont _).intervalIntegrable _ _)
    ((hcont _).intervalIntegrable _ _ |>.const_mul (1/3)),intervalIntegral.integral_const_mul]
  by_cases h:m=1
  · subst m
    norm_num at h₁ ⊢
    linarith
  have hm2:2 ≤ m:=by omega
  have hm2':(2:ℝ) ≤ (m:ℝ) :=by exact_mod_cast hm2
  have h₂:=gapPrefactor_sin_integral ha (show 0<(m:ℝ)-1 by linarith)
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (by norm_num:0≤(1/3:ℝ))]
  have h₃:8*a/((m:ℝ)+1)≤8*a/(m:ℝ):=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have h₄:8*a/((m:ℝ)-1)≤16*a/(m:ℝ):=by
    apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
    nlinarith
  calc
    _≤8*a/(m:ℝ)+(1/3)*(16*a/(m:ℝ)):=add_le_add (h₁.trans h₃)
      (mul_le_mul_of_nonneg_left (h₂.trans h₄) (by norm_num))
    _≤_:=by
      have hpos:0≤a/(m:ℝ):=by positivity
      calc
        _=(8+16/3)*(a/(m:ℝ)):=by ring
        _≤24*(a/(m:ℝ)):=mul_le_mul_of_nonneg_right (by norm_num) hpos
        _=_:=by ring

end R587
