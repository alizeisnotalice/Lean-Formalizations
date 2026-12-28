module
public import R545.ActualGaussianFresnel
public import R545.ActualComplexDensityFourierL2
public import R545.ActualDyadicBandInterpolation
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace FourierTransform ComplexConjugate
noncomputable section
set_option maxHeartbeats 8000000

def actualSpatialPairKernel {d:ℕ}(h s:ℝ)(ξ η:EVec d):ℂ:=
  𝓕 (chirpGaussian h s) (η-ξ)
def actualSpatialPairBilinear {d:ℕ}(h s:ℝ)(f g:EVec d→ℂ):ℂ:=
  ∫p:EVec d×EVec d,actualSpatialPairKernel h s p.1 p.2*f p.1*conj (g p.2)∂(volume.prod volume)

theorem actual_chirpGaussian_fourier_uniform {d:ℕ}{h:ℝ}(hh:0<h)(s:ℝ)(ξ:EVec d):
    ‖𝓕 (chirpGaussian h s) ξ‖≤h^(-(d:ℝ)/2):=by
  let b:=chirpDamp h s
  have hb:0<b.re:=by dsimp[b];rw[chirpDamp_re];positivity
  have hbn:b≠0:=by intro hz;rw[hz,Complex.zero_re] at hb;linarith
  have hnorm:‖(Real.pi:ℂ)/b‖≤h⁻¹:=by
    rw[norm_div,Complex.norm_of_nonneg Real.pi_pos.le]
    have hbNorm:Real.pi*h≤‖b‖:=by
      dsimp[b];rw[←chirpDamp_re];exact Complex.re_le_norm _
    exact (div_le_iff₀ (norm_pos_iff.mpr hbn)).2 (by rw[←div_eq_inv_mul];exact (le_div_iff₀ hh).2 (by simpa [mul_comm] using hbNorm))
  have hExp:‖Complex.exp (-(Real.pi:ℂ)^2*(‖ξ‖:ℂ)^2/b)‖≤1:=by
    rw[Complex.norm_exp,Real.exp_le_one_iff,Complex.div_re]
    simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
      pow_two,mul_zero,zero_mul,sub_zero,zero_add,add_zero,neg_zero,zero_div]
    apply div_nonpos_of_nonpos_of_nonneg _ (Complex.normSq_nonneg _)
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg Real.pi_pos.le Real.pi_pos.le)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hb.le
  change ‖𝓕 (fun x:EVec d=>Complex.exp (-b*(‖x‖:ℂ)^2)) ξ‖≤_
  rw[fourier_gaussian_innerProductSpace hb,finrank_euclideanSpace_fin,norm_mul]
  have hp:‖((Real.pi:ℂ)/b)^((d:ℂ)/2)‖≤h^(-(d:ℝ)/2):=by
    calc
      _=‖((Real.pi:ℂ)/b)^(Complex.ofReal ((d:ℝ)/2))‖:=congrArg (fun z:ℂ=>‖((Real.pi:ℂ)/b)^z‖) (by push_cast;ring)
      _=‖(Real.pi:ℂ)/b‖^((d:ℝ)/2):=Complex.norm_cpow_real _ _
      _≤(h⁻¹)^((d:ℝ)/2):=Real.rpow_le_rpow (norm_nonneg _) hnorm (by positivity)
      _=_:=by rw[Real.inv_rpow hh.le,←Real.rpow_neg hh.le,neg_div]
  exact (mul_le_mul hp hExp (norm_nonneg _) (by positivity)).trans_eq (mul_one _)

theorem actual_Schrodinger_spatial_kernel_bound {d:ℕ}{L:ℝ}(hL:0<L)(s:ℝ)(ξ η:EVec d):
    ‖actualSpatialPairKernel (2/L^2) s ξ η‖≤(max ((L^2)⁻¹) |s|)^(-(d:ℝ)/2):=by
  have h:0<2/L^2:=by positivity
  by_cases hs:|s|≤(L^2)⁻¹
  · rw[max_eq_left hs]
    refine (actual_chirpGaussian_fourier_uniform h s (η-ξ)).trans ?_
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by rw[div_eq_mul_inv];nlinarith [inv_nonneg.mpr (sq_nonneg L)])
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
  · rw[max_eq_right (le_of_not_ge hs)]
    have hpA : 0 < (L^2)⁻¹ := by positivity
    have hs0 : 0 < |s| := lt_trans hpA (lt_of_not_ge hs)
    have hs':s≠0:=abs_pos.mp hs0
    refine (actual_damped_chirp_norm h hs' (η-ξ)).trans ?_
    calc
      _ ≤ (|s|⁻¹)^((d:ℝ)/2):=Real.rpow_le_rpow (by positivity)
        (by simpa only[one_div] using one_div_le_one_div_of_le hs0 (show |s|≤2*|s| by linarith)) (by positivity)
      _ = _ := by rw[Real.inv_rpow hs0.le,←Real.rpow_neg hs0.le,neg_div]

/-- Actual physical frequency kernel bilinear pairing equals the
damped chirp times the two true inverse spatial Fourier integrals.
The entire quantity is absolutely integrable; all rearrangements
are genuine product-measure Fubini. -/
theorem actual_spatialPair_fourier_identity {d:ℕ}{h:ℝ}(hh:0<h)(s:ℝ)
    (f g:EVec d→ℂ)(hf:Measurable f)(hg:Measurable g)(hfi:Integrable f)(hgi:Integrable g):
    actualSpatialPairBilinear h s f g=
      ∫x,chirpGaussian h s x*(𝓕 f (-x))*conj (𝓕 g (-x)):=by
  let P:=fun (x:EVec d)(p:EVec d×EVec d)=>
    chirpGaussian h s x*Complex.exp (Complex.ofReal (2*Real.pi*⟪x,p.1-p.2⟫)*Complex.I)*f p.1*conj (g p.2)
  have hP:Measurable (Function.uncurry P):=by
    unfold P chirpGaussian
    exact (((by fun_prop:Measurable (fun z:EVec d×(EVec d×EVec d)=>
      Complex.exp (-chirpDamp h s*(‖z.1‖:ℂ)^2))).mul (by fun_prop)).mul (hf.comp (measurable_fst.comp measurable_snd))).mul
      (Complex.continuous_conj.measurable.comp (hg.comp (measurable_snd.comp measurable_snd)))
  have hPI:Integrable (Function.uncurry P) (volume.prod (volume.prod volume)):=by
    apply ((chirpGaussian_integrable (d:=d) (t:=s) hh).norm.mul_prod (hfi.norm.mul_prod hgi.norm)).mono hP.aestronglyMeasurable
    filter_upwards with z
    dsimp[P,Function.uncurry]
    rw[norm_mul,norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_conj,
      abs_of_nonneg (by positivity)]
    ring_nf
    exact le_rfl
  have hX(p:EVec d×EVec d):(∫x,P x p)=actualSpatialPairKernel h s p.1 p.2*f p.1*conj (g p.2):=by
    unfold P actualSpatialPairKernel
    rw[integral_mul_const,integral_mul_const,Real.fourier_eq']
    congr 1
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    change chirpGaussian h s x*Complex.exp (Complex.ofReal (2*Real.pi*⟪x,p.1-p.2⟫)*Complex.I)=
      Complex.exp (Complex.ofReal (-2*Real.pi*⟪x,p.2-p.1⟫)*Complex.I)*chirpGaussian h s x
    have he:2*Real.pi*⟪x,p.1-p.2⟫=(-2*Real.pi)*⟪x,p.2-p.1⟫:=by rw [inner_sub_right,inner_sub_right];ring
    rw[he];ring
  have hY(x:EVec d):(∫p,P x p∂volume.prod volume)=
      chirpGaussian h s x*𝓕 f (-x)*conj (𝓕 g (-x)):=by
    unfold P
    rw[Real.fourier_eq',Real.fourier_eq',←integral_conj,mul_assoc,←integral_prod_mul,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    simp only [smul_eq_mul]
    rw[inner_neg_right,inner_neg_right,inner_sub_right,map_mul,←Complex.exp_conj]
    simp only[map_mul,Complex.conj_ofReal,Complex.conj_I]
    rw[show Complex.ofReal (2*Real.pi*(⟪x,p.1⟫-⟪x,p.2⟫))*Complex.I=
      Complex.ofReal (-2*Real.pi*(-⟪p.1,x⟫))*Complex.I+
      Complex.ofReal (-2*Real.pi*(-⟪p.2,x⟫))*(-Complex.I) by
      rw[real_inner_comm x p.1,real_inner_comm x p.2];push_cast;ring,
      Complex.exp_add]
    ring
  rw[actualSpatialPairBilinear,←show (fun p:EVec d×EVec d=>∫x,P x p)=
    (fun p=>actualSpatialPairKernel h s p.1 p.2*f p.1*conj (g p.2)) from funext hX]
  rw[←integral_integral_swap hPI]
  simp_rw[hY]

end
end R545.Actual
