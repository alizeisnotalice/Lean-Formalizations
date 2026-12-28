module
public import R545.ActualGaussianFresnel
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 6000000

/-- Uniform weighted Gaussian maximum, from one actual nonnegative
Taylor term of the real exponential. -/
theorem actual_gaussian_polynomial_bound {α c:ℝ}(hα:0≤α) (hc:0<c):
    ∃C>0,∀y≥0,(1+y)^α*Real.exp (-c*y^2) ≤ C:=by
  let m:=⌈α⌉₊
  let C:ℝ:=(2:ℝ)^α*max 1 ((m.factorial:ℝ)/c^m)
  have hcp:0<c^m:=pow_pos hc _
  have hC:0<C:=by dsimp[C];positivity
  refine ⟨C,hC,fun y hy=>?_⟩
  by_cases hy1:y≤1
  · have h1:(1+y)^α≤(2:ℝ)^α:=Real.rpow_le_rpow (by linarith) (by linarith) hα
    have he:Real.exp (-c*y^2)≤1:=Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc.le (sq_nonneg y)])
    calc
      _ ≤ (2:ℝ)^α*1:=mul_le_mul h1 he (Real.exp_nonneg _) (by positivity)
      _ ≤ C:=by dsimp[C];gcongr;exact le_max_left _ _
  · have hy':1≤y:=(le_of_not_ge hy1)
    have hm:α≤(m:ℝ):=Nat.le_ceil _
    have h1:(1+y)^α≤(2*y)^α:=Real.rpow_le_rpow (by linarith) (by linarith) hα
    have h2:y^α≤y^(2*m):=by
      rw[←Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hy'
      push_cast
      linarith
    have h3: y^(2*m)*Real.exp (-c*y^2) ≤ (m.factorial:ℝ)/c^m:=by
      have ht:=Real.pow_div_factorial_le_exp (c*y^2) (show 0≤c*y^2 by positivity) m
      rw[mul_pow,←pow_mul] at ht
      have hn:0<(m.factorial:ℝ):=by positivity
      have h4: c^m*y^(2*m)≤Real.exp (c*y^2)*(m.factorial:ℝ):=(div_le_iff₀ hn).mp ht
      apply (le_div_iff₀ hcp).mpr
      calc
        _ = (c^m*y^(2*m))*Real.exp (-c*y^2):=by ring
        _ ≤ (Real.exp (c*y^2)*(m.factorial:ℝ))*Real.exp (-c*y^2):=
          mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
        _ = _:=by
          rw[show (Real.exp (c*y^2)*(m.factorial:ℝ))*Real.exp (-c*y^2)=(m.factorial:ℝ)*(Real.exp (c*y^2)*Real.exp (-c*y^2)) by ring,
            ←Real.exp_add,show c*y^2+-c*y^2=0 by ring,Real.exp_zero,mul_one]
    calc
      _ ≤ (2*y)^α*Real.exp (-c*y^2):=mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = (2:ℝ)^α*(y^α*Real.exp (-c*y^2)):=by rw[Real.mul_rpow (by norm_num) hy];ring
      _ ≤ (2:ℝ)^α*((m.factorial:ℝ)/c^m):=mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)).trans h3) (by positivity)
      _ ≤ C:=mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

/-- Exact norm of Fourier transform of the unit damped physical chirp. -/
theorem actual_unit_chirp_norm_formula {d:ℕ} (t:ℝ) (ξ:EVec d):
    ‖𝓕 (chirpGaussian (d:=d) 1 t) ξ‖=
      (1+4*t^2)^(-(d:ℝ)/4)*Real.exp (-Real.pi*‖ξ‖^2/(1+4*t^2)):=by
  let b:=chirpDamp 1 t
  have hb:0<b.re:=by dsimp[b];rw[chirpDamp_re];simpa using Real.pi_pos
  have hS:0<1+4*t^2:=by positivity
  have hNormSq:Complex.normSq b=Real.pi^2*(1+4*t^2):=by
    rw[Complex.normSq_apply]
    simp only[b,chirpDamp_re,chirpDamp_im,mul_one]
    ring
  have hN:‖b‖=Real.pi*Real.sqrt (1+4*t^2):=by
    rw[Complex.norm_def,hNormSq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos Real.pi_pos]
  have hE:(-(Real.pi:ℂ)^2*(‖ξ‖:ℂ)^2/b).re=-Real.pi*‖ξ‖^2/(1+4*t^2):=by
    rw[Complex.div_re,hNormSq]
    simp only[Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
      pow_two,mul_zero,zero_mul,sub_zero,zero_add,add_zero,neg_zero]
    rw[show b.re=Real.pi by simp[b,chirpDamp_re]]
    field_simp[Real.pi_ne_zero,hS.ne'] <;> ring
  change ‖𝓕 (fun x:EVec d=>Complex.exp (-b*(‖x‖:ℂ)^2)) ξ‖=_
  rw[fourier_gaussian_innerProductSpace hb,finrank_euclideanSpace_fin,norm_mul,Complex.norm_exp,hE]
  congr 1
  have hpow:‖((Real.pi:ℂ)/b)^((d:ℂ)/2)‖=‖(Real.pi:ℂ)/b‖^((d:ℝ)/2):=by
    calc
      _ = ‖((Real.pi:ℂ)/b)^(Complex.ofReal ((d:ℝ)/2))‖:=congrArg (fun z:ℂ=>‖((Real.pi:ℂ)/b)^z‖) (by push_cast;ring)
      _ = _:=Complex.norm_cpow_real ((Real.pi:ℂ)/b) ((d:ℝ)/2)
  rw[hpow,norm_div,
    Complex.norm_of_nonneg Real.pi_pos.le,hN]
  have hs:Real.sqrt (1+4*t^2)≠0:=(Real.sqrt_pos.2 hS).ne'
  rw[show Real.pi/(Real.pi*Real.sqrt (1+4*t^2))=(Real.sqrt (1+4*t^2))⁻¹ by field_simp[hs,Real.pi_ne_zero]]
  rw[Real.inv_rpow (Real.sqrt_nonneg _),Real.sqrt_eq_rpow, ←Real.rpow_mul hS.le,←Real.rpow_neg hS.le]
  congr 1
  ring

/-- Actual weighted stationary-phase bound for all physical
frequencies, without a separate off-support integration-by-parts argument. -/
theorem actual_unit_chirp_weighted_all {d:ℕ}{α:ℝ}(hα:0≤α)(hd:α≤(d:ℝ)/2):
    ∃ C>0,∀t:ℝ,∀ξ:EVec d,
      (1+‖ξ‖)^α*‖𝓕 (chirpGaussian (d:=d) 1 t) ξ‖ ≤ C*(max 1 |t|)^(α-(d:ℝ)/2):=by
  obtain ⟨C,hC,H⟩:=actual_gaussian_polynomial_bound hα (show 0<Real.pi/5 by positivity)
  refine ⟨C,hC,fun t ξ=>?_⟩
  let T:=max 1 |t|
  have ht:1≤T:=le_max_left _ _
  have ht':0<T:=lt_of_lt_of_le zero_lt_one ht
  have htAbs:|t|≤T:=le_max_right _ _
  let y:=‖ξ‖/T
  have hy:0≤y:=by dsimp[y];positivity
  have h1:1+‖ξ‖≤T*(1+y):=by dsimp[y];field_simp[ht'.ne'] <;> nlinarith [mul_nonneg (sub_nonneg.mpr ht) ht'.le]
  have h2:(1+4*t^2)^(-(d:ℝ)/4)≤T^(-(d:ℝ)/2):=by
    have hle:T^2≤1+4*t^2:=by
      dsimp[T]
      rcases le_total |t| 1 with h|h
      · rw[max_eq_left h];nlinarith [sq_nonneg t]
      · rw[max_eq_right h,sq_abs];nlinarith [sq_nonneg t]
    have h:=Real.rpow_le_rpow_of_nonpos (show 0<T^2 by positivity) hle (by linarith [show 0≤(d:ℝ) by positivity] : -(d:ℝ)/4≤0)
    refine h.trans_eq ?_
    rw[show T^2=T^(2:ℝ) from (Real.rpow_natCast T 2).symm,←Real.rpow_mul ht'.le]
    congr 1;ring
  have h3:Real.exp (-Real.pi*‖ξ‖^2/(1+4*t^2))≤Real.exp (-(Real.pi/5)*y^2):=by
    apply Real.exp_le_exp.mpr
    have hden:1+4*t^2≤5*T^2:=by
      have h1:1≤T^2:=by nlinarith
      have h2:t^2≤T^2:=by rw[←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) htAbs 2
      linarith
    have hdiv := div_le_div_of_nonneg_left (show 0≤Real.pi*‖ξ‖^2 by positivity)
      (show 0<1+4*t^2 by positivity) hden
    dsimp[y]
    rw[div_pow]
    convert neg_le_neg hdiv using 1 <;> field_simp[ht'.ne'] <;> ring
  rw[actual_unit_chirp_norm_formula]
  have hh:=Real.rpow_le_rpow (by positivity:0≤1+‖ξ‖) h1 hα
  rw[Real.mul_rpow ht'.le (by positivity)] at hh
  calc
    _ ≤ (T^α*(1+y)^α)*(T^(-(d:ℝ)/2)*Real.exp (-(Real.pi/5)*y^2)):=by
      gcongr
    _ = T^(α-(d:ℝ)/2)*((1+y)^α*Real.exp (-(Real.pi/5)*y^2)):=by
      rw[sub_eq_add_neg,Real.rpow_add ht'];ring
    _ ≤ _:=by rw[mul_comm C];exact mul_le_mul_of_nonneg_left (H y hy) (by positivity)


theorem actual_unit_chirp_weighted {d:ℕ}{α:ℝ}(hα:0≤α)(hd:α≤(d:ℝ)/2):
    ∃ C>0,∀t:ℝ,1≤|t|→∀ξ:EVec d,
      (1+‖ξ‖)^α*‖𝓕 (chirpGaussian (d:=d) 1 t) ξ‖ ≤ C*|t|^(α-(d:ℝ)/2):=by
  obtain ⟨C,hC,H⟩:=actual_unit_chirp_weighted_all (d:=d) hα hd
  exact ⟨C,hC,fun t ht ξ=>by simpa[max_eq_right ht] using H t ξ⟩

end
end R545.Actual
