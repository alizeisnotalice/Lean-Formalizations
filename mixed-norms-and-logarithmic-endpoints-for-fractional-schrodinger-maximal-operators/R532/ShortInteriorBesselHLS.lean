module
public import R532.ShortInteriorHLSFinal

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorBessel (D x:ℝ):ℝ:=(actualJapanese (2*Real.pi*x))^(-D)

theorem shortInteriorBessel_smooth (D:ℝ):ContDiff ℝ ∞ (shortInteriorBessel D):=
  (actualJapanese_smooth.comp (contDiff_const.mul contDiff_id)).rpow_const_of_ne (fun x=>by change actualJapanese (2*Real.pi*x)≠0;exact ne_of_gt (zero_lt_one.trans_le (actualJapanese_ge_one _)))

theorem shortInteriorBessel_jets {D u:ℝ}(hD:0<D)(hu:0<u):
    0 < shortInteriorBessel D u ∧
    shortInteriorBessel D u≤(2*Real.pi)^(-D)*u^(-D) ∧
    u * |deriv (shortInteriorBessel D) u|≤D*shortInteriorBessel D u ∧
    u^2 * |deriv (deriv (shortInteriorBessel D)) u|≤(D^2+3*D)*shortInteriorBessel D u:=by
  let f:=shortInteriorWeight D 0
  let A:=2*Real.pi
  have hA:0<A:=by unfold A;positivity
  have hx:0<A*u:=mul_pos hA hu
  have hE:shortInteriorBessel D=fun u=>f (A*u):=by funext u;simp [shortInteriorBessel,f,shortInteriorWeight,A]
  rw [hE]
  have hf:0<f (A*u):=shortInteriorWeight_pos _ _ _
  have hF:f (A*u)≤A^(-D)*u^(-D):=by
    unfold f shortInteriorWeight
    rw [neg_zero,Real.rpow_zero,mul_one,←Real.mul_rpow hA.le hu.le]
    exact Real.rpow_le_rpow_of_nonpos hx (by exact (le_abs_self _).trans (actualJapanese_abs_le _)) (by linarith)
  have h1 (z:ℝ):deriv (fun z=>f (A*z)) z=A*deriv f (A*z):=by
    have H:=(((shortInteriorWeight_smooth D 0).differentiable (by simp) (A*z)).hasDerivAt.comp z ((hasDerivAt_id z).const_mul A)).deriv
    change deriv (fun z=>f (A*z)) z=_ at H
    simpa [mul_comm] using H
  have h2:deriv (deriv (fun z=>f (A*z))) u=A^2*deriv (deriv f) (A*u):=by
    rw [funext h1]
    have hfd:ContDiff ℝ ∞ (deriv f):=(shortInteriorWeight_smooth D 0).deriv'
    have H:=((hfd.differentiable (by simp) (A*u)).hasDerivAt.comp u ((hasDerivAt_id u).const_mul A)).const_mul A
    have HH:=H.deriv
    change deriv (fun z=>A*deriv f (A*z)) u=_ at HH
    rw [HH];ring
  have hSl:=shortInteriorWeightSlope_bound hx D 0
  simp only [abs_of_pos hD,abs_zero,add_zero,mul_zero] at hSl
  have hJ1:u*deriv (fun z=>f (A*z)) u=f (A*u)*shortInteriorWeightSlope D 0 (A*u):=by rw [h1,←mul_assoc,mul_comm u A];exact shortInteriorWeight_deriv hx D 0
  have hJ2:u^2*deriv (deriv (fun z=>f (A*z))) u=f (A*u)*((shortInteriorWeightSlope D 0 (A*u))^2-shortInteriorWeightSlope D 0 (A*u)+A*u*deriv (shortInteriorWeightSlope D 0) (A*u)):=by rw [h2,←mul_assoc,show u^2*A^2=(A*u)^2 by ring];exact shortInteriorWeight_deriv2 hx D 0
  refine ⟨hf,hF,?_,?_⟩
  · calc
      _=|u*deriv (fun z=>f (A*z)) u|:=by rw [abs_mul,abs_of_pos hu]
      _≤_:=by rw [hJ1,abs_mul,abs_of_pos hf];exact (mul_le_mul_of_nonneg_left hSl.1 hf.le).trans_eq (mul_comm _ _)
  · calc
      _=|u^2*deriv (deriv (fun z=>f (A*z))) u|:=by rw [abs_mul,abs_of_nonneg (sq_nonneg u)]
      _≤_:=by
        rw [hJ2,abs_mul,abs_of_pos hf,mul_comm (D^2+3*D)]
        apply mul_le_mul_of_nonneg_left _ hf.le
        refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
        rw [abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_pos hx]
        have hS:=pow_le_pow_left₀ (abs_nonneg _) hSl.1 2
        rw [sq_abs] at hS
        linarith [hSl.1,hSl.2]

theorem shortInteriorBessel_density_bound {D u:ℝ}(hD:0<D)(hu:0<u):
    |shortInteriorTriangleDensity (shortInteriorBessel D) u|≤(D^2+3*D)*(2*Real.pi)^(-D)*u^(-D-1):=by
  have H:=shortInteriorBessel_jets hD hu
  unfold shortInteriorTriangleDensity
  rw [abs_mul,abs_of_pos hu,Real.rpow_sub hu,Real.rpow_one]
  rw [←mul_div_assoc]
  apply (le_div_iff₀ hu).2
  calc
    _=u^2 * |deriv (deriv (shortInteriorBessel D)) u|:=by ring
    _≤_:=H.2.2.2.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left H.2.1 (by positivity))

theorem shortInteriorBessel_density_integrable {D:ℝ}(hD:0<D):IntegrableOn (shortInteriorTriangleDensity (shortInteriorBessel D)) (Ioi 0):=by
  have hC:Continuous (shortInteriorTriangleDensity (shortInteriorBessel D)):=by
    have h1:ContDiff ℝ ∞ (deriv (shortInteriorBessel D)):=(shortInteriorBessel_smooth D).deriv'
    have h2:ContDiff ℝ ∞ (deriv (deriv (shortInteriorBessel D))):=h1.deriv'
    exact continuous_id.mul h2.continuous
  have hI:IntegrableOn (shortInteriorTriangleDensity (shortInteriorBessel D)) (Icc 0 1):=hC.continuousOn.integrableOn_compact isCompact_Icc
  have hI':IntegrableOn (shortInteriorTriangleDensity (shortInteriorBessel D)) (Ioi 1):=by
    have HB:IntegrableOn (fun u:ℝ=>(D^2+3*D)*(2*Real.pi)^(-D)*u^(-D-1)) (Ioi 1):=
      (integrableOn_Ioi_rpow_of_lt (by linarith: -D-1< -1) (by norm_num:0<(1:ℝ))).const_mul _
    apply HB.mono' hC.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs];exact shortInteriorBessel_density_bound hD (zero_lt_one.trans hu)
  exact (hI.union hI').mono_set (fun u hu=>by rcases le_total u 1 with h|h;exact Or.inl ⟨hu.le,h⟩;by_cases hh:u=1;exact Or.inl ⟨hu.le,hh.le⟩;exact Or.inr (lt_of_le_of_ne h (Ne.symm hh)))

theorem shortInteriorBessel_limits {D:ℝ}(hD:0<D):Tendsto (shortInteriorBessel D) atTop (𝓝 0) ∧
    Tendsto (fun u=>u*deriv (shortInteriorBessel D) u) atTop (𝓝 0):=by
  have hT:Tendsto (fun u:ℝ=>(2*Real.pi)^(-D)*u^(-D)) atTop (𝓝 0):=by
    simpa only [mul_zero] using ((tendsto_rpow_neg_atTop hD).const_mul ((2*Real.pi)^(-D)))
  have H:Tendsto (shortInteriorBessel D) atTop (𝓝 0):=squeeze_zero' ((eventually_gt_atTop (0:ℝ)).mono (fun u hu=>(shortInteriorBessel_jets hD hu).1.le)) ((eventually_gt_atTop (0:ℝ)).mono (fun u hu=>(shortInteriorBessel_jets hD hu).2.1)) hT
  refine ⟨H,?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun u=>norm_nonneg _) ?_ (by simpa only [mul_zero] using H.const_mul D)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hu]
  exact (shortInteriorBessel_jets hD hu).2.2.1

end
end R532
