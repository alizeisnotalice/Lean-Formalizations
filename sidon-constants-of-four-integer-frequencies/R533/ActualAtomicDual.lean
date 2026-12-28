module
public import R533.ActualScreenCertificates
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Normed.Module.RCLike.Real

@[expose] public section
namespace R533.Actual
open MeasureTheory Real Finset Set Metric
open scoped BigOperators ENNReal
noncomputable section

theorem actual_coefficient_square_sum {m:ℕ}(n:Fin m→ℤ)(hn:Function.Injective n)
    (a:Fin m→ℂ){M:ℝ}(hP:laurentBound n a M):
    ∑i,‖a i‖^2≤M^2:=by
  let f:=haarLaurent n a
  have hf:Continuous f:=haarLaurent_continuous _ _
  have hf2:MemLp f 2 AddCircle.haarAddCircle:=
    hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let F:=hf2.toLp f
  have hEq(i:Fin m):AddCircle.fourierCoeff F (n i)=a i:=
    by rw[AddCircle.fourierCoeff_congr_ae hf2.coeFn_toLp];exact haarLaurent_coefficient n hn a i
  have hS:=AddCircle.hasSum_sq_fourierCoeff F
  have hM:0≤M:=(norm_nonneg _).trans (hP 1 norm_one)
  have hI:Integrable (fun t:AddCircle (1:ℝ)=>‖f t‖^2) AddCircle.haarAddCircle:=
    (hf.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _=∑i,‖AddCircle.fourierCoeff F (n i)‖^2:=by simp[hEq]
    _=∑j ∈ Finset.univ.image n,‖AddCircle.fourierCoeff F j‖^2:=by rw[Finset.sum_image (fun i _ j _ h=>hn h)]
    _≤∫t,‖F t‖^2 ∂AddCircle.haarAddCircle:=(hS.summable.sum_le_tsum (Finset.univ.image n) (fun _ _=>sq_nonneg _)).trans_eq hS.tsum_eq
    _=∫t,‖f t‖^2 ∂AddCircle.haarAddCircle:= integral_congr_ae (hf2.coeFn_toLp.mono fun t h=>by change ‖(hf2.toLp f) t‖^2=‖f t‖^2;rw[h])
    _≤∫_t:AddCircle (1:ℝ),M^2 ∂AddCircle.haarAddCircle:=integral_mono hI (integrable_const _) fun t=>
      pow_le_pow_left₀ (norm_nonneg _) (by unfold f;rw[haarLaurent_toCircle];exact hP _ (Circle.norm_coe _)) 2
    _=_:=by simp

def dualBound {m:ℕ}(n:Fin m→ℤ)(u:Fin m→ℂ)(C:ℝ):Prop:=
  ∀a:Fin m→ℂ,∀M:ℝ,laurentBound n a M→‖∑i,u i*a i‖≤C*M

theorem dualBound_error {m:ℕ}(n:Fin m→ℤ)(hn:Function.Injective n)
    (u v:Fin m→ℂ){C E:ℝ}(hB:dualBound n v C)(hE:∑i,‖u i-v i‖^2≤E^2)(hE0:0≤E):
    dualBound n u (C+E):=by
  intro a M hP
  have hM:0≤M:=(norm_nonneg _).trans (hP 1 norm_one)
  have hS:=actual_coefficient_square_sum n hn a hP
  have he:∑i,u i*a i=(∑i,v i*a i)+(∑i,(u i-v i)*a i):=by
    rw[←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _=>by ring
  rw[he]
  calc
    _≤‖∑i,v i*a i‖+‖∑i,(u i-v i)*a i‖:=norm_add_le _ _
    _≤C*M+E*M:=add_le_add (hB a M hP) (by
      calc
        _≤∑i,‖(u i-v i)*a i‖:=norm_sum_le _ _
        _=∑i,‖u i-v i‖*‖a i‖:=by simp[norm_mul]
        _≤Real.sqrt (∑i,‖u i-v i‖^2)*Real.sqrt (∑i,‖a i‖^2):=Real.sum_mul_le_sqrt_mul_sqrt _ _ _
        _≤E*M:=by
          apply mul_le_mul _ _ (Real.sqrt_nonneg _) hE0
          · exact (Real.sqrt_le_sqrt hE).trans_eq (Real.sqrt_sq hE0)
          · exact (Real.sqrt_le_sqrt hS).trans_eq (Real.sqrt_sq hM))
    _=_:=by ring

theorem actual_disk_bound {m:ℕ}(n:Fin m→ℕ)(a:Fin m→ℂ){M:ℝ}
    (hP:laurentBound (fun i=>(n i:ℤ)) a M)(z:ℂ)(hz:‖z‖≤1):
    ‖∑i,a i*z^(n i)‖≤M:=by
  let P:=fun z:ℂ=>∑i,a i*z^(n i)
  have hDiff:Differentiable ℂ P:=by unfold P;fun_prop
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U:=ball (0:ℂ) 1) isBounded_ball
    hDiff.diffContOnCl
  · intro z' hz'
    have hS:=frontier_ball_subset_sphere hz'
    have hN:‖z'‖=1:=mem_sphere_zero_iff_norm.mp hS
    simpa[P,evalLaurent] using hP z' hN
  · rw[closure_ball _ (by norm_num)]
    simpa[mem_closedBall,dist_zero_right] using hz

theorem dualBound_atomic {m r:ℕ}(n:Fin m→ℕ)(z w:Fin r→ℂ)
    (hz:∀i,‖z i‖≤1)(C:ℝ)(hC:∑i,‖w i‖≤C):
    dualBound (fun i=>(n i:ℤ)) (fun j=>∑i,w i*(z i)^(n j)) C:=by
  intro a M hP
  have hM:0≤M:=(norm_nonneg _).trans (hP 1 norm_one)
  have he:(∑j,(∑i,w i*(z i)^(n j))*a j)=∑i,w i*(∑j,a j*(z i)^(n j)):=by
    simp_rw[Finset.sum_mul]
    rw[Finset.sum_comm]
    simp_rw[Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw[he]
  calc
    _≤∑i,‖w i*(∑j,a j*(z i)^(n j))‖:=norm_sum_le _ _
    _≤∑i,‖w i‖*M:=by
      apply Finset.sum_le_sum
      intro i _
      rw[norm_mul]
      exact mul_le_mul_of_nonneg_left (actual_disk_bound n a hP (z i) (hz i)) (norm_nonneg _)
    _≤C*M:=by rw[←Finset.sum_mul];exact mul_le_mul_of_nonneg_right hC hM

theorem dualBound_convex {m:ℕ}(n:Fin m→ℤ)(u v:Fin m→ℂ)(C D q:ℝ)
    (h0:0≤q)(h1:q≤1)(hu:dualBound n u C)(hv:dualBound n v D):
    dualBound n (fun i=>((1-q:ℝ):ℂ)*u i+(q:ℂ)*v i) ((1-q)*C+q*D):=by
  intro a M hP
  have he:(∑i,(((1-q:ℝ):ℂ)*u i+(q:ℂ)*v i)*a i)=
    ((1-q:ℝ):ℂ)*(∑i,u i*a i)+(q:ℂ)*(∑i,v i*a i):=by
    simp_rw[add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum]
  rw[he]
  calc
    _≤‖((1-q:ℝ):ℂ)*(∑i,u i*a i)‖+‖(q:ℂ)*(∑i,v i*a i)‖:=norm_add_le _ _
    _=(1-q)*‖∑i,u i*a i‖+q*‖∑i,v i*a i‖:=by
      rw[norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg h0]
    _≤(1-q)*(C*M)+q*(D*M):=add_le_add (mul_le_mul_of_nonneg_left (hu a M hP) (sub_nonneg.mpr h1))
      (mul_le_mul_of_nonneg_left (hv a M hP) h0)
    _=_:=by ring

theorem dualBound_all_sidon {m:ℕ}(n:Fin m→ℤ){C:ℝ}
    (h:∀u:Fin m→ℂ,(∀i,‖u i‖=1)→dualBound n u C):sidonBound n C:=by
  intro a M hP
  choose u hu he using fun i:Fin m=>align_phase (a i)
  have H:=h u hu a M hP
  simp_rw[he,←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] at H
  exact (le_abs_self _).trans H
end
end R533.Actual
