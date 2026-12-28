module
public import R543.ActualGaussianFrequency
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 7000000

def chirpDamp (h t:ℝ):ℂ:=(Real.pi:ℂ)*((h:ℂ)-2*(t:ℂ)*Complex.I)
def chirpGaussian {d:ℕ}(h t:ℝ) (x:EVec d):ℂ:=
  Complex.exp (-chirpDamp h t*(‖x‖:ℂ)^2)

theorem chirpDamp_re (h t:ℝ):(chirpDamp h t).re=Real.pi*h:=by
  simp [chirpDamp,Complex.mul_re,Complex.mul_im]
theorem chirpDamp_im (h t:ℝ):(chirpDamp h t).im=-(2*Real.pi*t):=by
  simp [chirpDamp,Complex.mul_re,Complex.mul_im];ring

theorem chirpDamp_norm_lower (h t:ℝ):
    2*Real.pi*|t|≤‖chirpDamp h t‖:=by
  have h:=Complex.abs_im_le_norm (chirpDamp h t)
  rw[chirpDamp_im,abs_neg,abs_mul,abs_of_nonneg (by positivity:0≤2*Real.pi)] at h
  exact h

/-- The actual Fourier transform of the damped complex Gaussian,
with the whole-space dimension and the physical frequency variable. -/
theorem actual_damped_chirp_norm {d:ℕ}{h t:ℝ}(hh:0<h) (ht:t≠0) (ξ:EVec d):
    ‖𝓕 (chirpGaussian (d:=d) h t) ξ‖≤(1/(2*|t|))^((d:ℝ)/2):=by
  let b:=chirpDamp h t
  have hb:0<b.re:=by dsimp[b];rw[chirpDamp_re];positivity
  have hbn:b≠0:=by intro hz;rw[hz,Complex.zero_re] at hb;linarith
  have h2:0<2*|t|:=by positivity
  have hbound:2*Real.pi*|t|≤‖b‖:=chirpDamp_norm_lower h t
  have hnorm:‖(Real.pi:ℂ)/b‖≤1/(2*|t|):=by
    rw[norm_div,Complex.norm_of_nonneg Real.pi_pos.le]
    exact (div_le_div_iff₀ (norm_pos_iff.mpr hbn) h2).mpr (by simpa [mul_assoc,mul_comm,mul_left_comm] using hbound)
  have hExp:‖Complex.exp (-(Real.pi:ℂ)^2*(‖ξ‖:ℂ)^2/b)‖≤1:=by
    rw[Complex.norm_exp,Real.exp_le_one_iff]
    rw[Complex.div_re]
    simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
      pow_two,mul_zero,zero_mul,sub_zero,zero_add,add_zero,neg_zero,zero_div]
    apply div_nonpos_of_nonpos_of_nonneg _ (Complex.normSq_nonneg _)
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg Real.pi_pos.le Real.pi_pos.le)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hb.le
  change ‖𝓕 (fun x:EVec d=>Complex.exp (-b*(‖x‖:ℂ)^2)) ξ‖≤_
  rw[fourier_gaussian_innerProductSpace hb,finrank_euclideanSpace_fin,norm_mul]
  have hpow:‖((Real.pi:ℂ)/b)^((d:ℂ)/2)‖≤(1/(2*|t|))^((d:ℝ)/2):=by
    calc
      _ = ‖((Real.pi:ℂ)/b)^(Complex.ofReal ((d:ℝ)/2))‖ := congrArg (fun z:ℂ=>‖((Real.pi:ℂ)/b)^z‖) (by push_cast;ring)
      _ = ‖(Real.pi:ℂ)/b‖^((d:ℝ)/2):=Complex.norm_cpow_real ((Real.pi:ℂ)/b) ((d:ℝ)/2)
      _ ≤ _:=Real.rpow_le_rpow (norm_nonneg _) hnorm (by positivity)
  exact (mul_le_mul hpow hExp (norm_nonneg _) (by positivity)).trans_eq (mul_one _)

theorem chirpGaussian_integrable {d:ℕ}{h t:ℝ}(hh:0<h):
    Integrable (chirpGaussian (d:=d) h t):=by
  let b:=chirpDamp h t
  have hb:0<b.re:=by dsimp[b];rw[chirpDamp_re];positivity
  unfold chirpGaussian
  convert GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb (0:ℂ) (0:EVec d) using 1
  funext x
  simp[b,neg_mul]

theorem chirpGaussian_norm {d:ℕ}{h t:ℝ}(hh:0≤h) (x:EVec d):
    ‖chirpGaussian h t x‖≤1:=by
  unfold chirpGaussian
  rw[Complex.norm_exp,Real.exp_le_one_iff]
  simp only[Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    pow_two,mul_zero,zero_mul,sub_zero,zero_add,add_zero,neg_zero,chirpDamp_re]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg Real.pi_pos.le hh)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end
end R545.Actual
