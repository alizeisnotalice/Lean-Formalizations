module
public import R552.ActualDiskLogDerivative
public import R552.ActualDiskTrigRootCount
public import Mathlib.Analysis.Analytic.Polynomial
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def diskKDen (A:Polynomial ℂ)(r:ℝ):Polynomial ℂ:=A*(1-Polynomial.C (r:ℂ)*X)

def diskKNum (A:Polynomial ℂ)(n:ℕ)(p r:ℝ):Polynomial ℂ:=
  Polynomial.C ((p/2:ℝ):ℂ)*(X*A.derivative)-Polynomial.C ((p*r/2:ℝ):ℂ)*(X*(X*A.derivative))+
    Polynomial.C (((1+(n:ℝ)*p/2)*r:ℝ):ℂ)*(X*A)

theorem diskKNum_degree {A:Polynomial ℂ}{n:ℕ}(hA:A.natDegree≤n)(p r:ℝ):
    (diskKNum A n p r).natDegree≤n+1:=by
  have hX:(X*A.derivative:Polynomial ℂ).natDegree≤n+1:=(natDegree_mul_le_of_le (show (X:Polynomial ℂ).natDegree≤1 by simp) (natDegree_derivative_le A |>.trans (Nat.sub_le _ _) |>.trans hA)).trans (by omega)
  have hX':(X*(X*A.derivative):Polynomial ℂ).natDegree≤n+1:=by
    by_cases h0:A.natDegree=0
    · have h:A=Polynomial.C (A.coeff 0):=eq_C_of_natDegree_le_zero (by omega)
      have hD:A.derivative=0:=by rw[h,derivative_C]
      simp only[hD,mul_zero,natDegree_zero,Nat.zero_le]
    · have hD:1+A.derivative.natDegree≤n:=by have hh:=natDegree_derivative_le A;omega
      have h1:(X*A.derivative:Polynomial ℂ).natDegree≤n:=(natDegree_mul_le_of_le (show (X:Polynomial ℂ).natDegree≤1 by simp) (le_refl _)).trans hD
      exact (natDegree_mul_le_of_le (show (X:Polynomial ℂ).natDegree≤1 by simp) h1).trans (by omega)
  have hX2:(X*A:Polynomial ℂ).natDegree≤n+1:=(natDegree_mul_le_of_le (show (X:Polynomial ℂ).natDegree≤1 by simp) hA).trans (by omega)
  unfold diskKNum
  have hc (c:ℂ)(P:Polynomial ℂ)(hP:P.natDegree≤n+1):(Polynomial.C c*P).natDegree≤n+1:=
    (natDegree_mul_le_of_le (show (Polynomial.C c).natDegree≤0 by simp) hP).trans (by omega)
  exact (natDegree_add_le_of_le ((natDegree_sub_le _ _).trans (max_le (hc _ _ hX) (hc _ _ hX'))) (hc _ _ hX2)).trans (max_le le_rfl le_rfl)

theorem diskKDen_degree {A:Polynomial ℂ}{n:ℕ}(hA:A.natDegree≤n)(r:ℝ):
    (diskKDen A r).natDegree≤n+1:=by
  unfold diskKDen
  refine natDegree_mul_le_of_le hA ((natDegree_sub_le _ _).trans (max_le (by simp) ?_))
  exact natDegree_mul_le.trans (by simp)

theorem diskKNum_ne_zero {A:Polynomial ℂ}{n:ℕ}(hA:A.natDegree≤n)(hA0:A.eval 0=1){p r:ℝ}
    (hp:0<p)(hr:0<r):diskKNum A n p r≠0:=by
  let m:=A.natDegree
  have hAn:A≠0:=by intro h;simp[h] at hA0
  have hLead:A.coeff m≠0:=leadingCoeff_ne_zero.mpr hAn
  have hC:(X*A.derivative:Polynomial ℂ).coeff m=A.coeff m*(m:ℂ):=by
    cases hm:m with
    | zero=>simp
    | succ j=>rw[coeff_X_mul,coeff_derivative];push_cast;ring
  have hC0:A.derivative.coeff m=0:=by rw[coeff_derivative,coeff_eq_zero_of_natDegree_lt (by dsimp[m];omega),zero_mul]
  have hcoef:(diskKNum A n p r).coeff (m+1)=(((1+((n:ℝ)-(m:ℝ))*p/2)*r:ℝ):ℂ)*A.coeff m:=by
    simp only[diskKNum,coeff_add,coeff_sub,coeff_C_mul,coeff_X_mul,hC,hC0,mul_zero,zero_sub]
    push_cast
    ring
  have hpos:0<(1+((n:ℝ)-(m:ℝ))*p/2)*r:=mul_pos (by positivity [show (m:ℝ)≤n by exact_mod_cast hA]) hr
  intro he
  rw[he,coeff_zero] at hcoef
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') hLead) hcoef.symm

theorem diskKDen_ne_zero {α:Multiset ℂ}{r:ℝ}(hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1){z:ℂ}(hz:‖z‖≤1):
    (diskKDen (diskFactorPolynomial α) r).eval z≠0:=by
  have hd(t:ℂ)(ht:t∈α):1-conj t*z≠0:=by
    have H:=diskFactor_re_pos ( (mul_le_of_le_one_right (norm_nonneg t) hz).trans_lt (hα t ht))
    intro h
    simp[h] at H
  unfold diskKDen
  simp only[eval_mul,eval_sub,eval_one,eval_C,eval_X]
  apply mul_ne_zero _ (diskMobius_den_ne hr0 hr1 hz)
  rw[diskFactorPolynomial_eval]
  exact Multiset.prod_ne_zero (fun h=>by obtain ⟨a,ha,he⟩:=Multiset.mem_map.mp h;exact hd a ha he)

theorem diskK_eq_rational {α:Multiset ℂ}{p r:ℝ}(hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1){z:ℂ}(hz:‖z‖≤1):
    diskK α p r z=(diskKNum (diskFactorPolynomial α) α.card p r).eval z/(diskKDen (diskFactorPolynomial α) r).eval z:=by
  let A:=diskFactorPolynomial α
  have hD:1-(r:ℂ)*z≠0:=diskMobius_den_ne hr0 hr1 hz
  have hP:A.eval z≠0:=by
    intro he
    exact diskKDen_ne_zero hα hr0 hr1 hz (by simp[diskKDen,he,A] at *)
  unfold diskK diskKDerivative
  rw[diskFactorLogDerivative_eq_poly α (fun t ht=>(mul_le_of_le_one_right (norm_nonneg t) hz).trans_lt (hα t ht))]
  simp only[diskKNum,diskKDen,eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_one]
  change z*(((p/2:ℝ):ℂ)*(A.derivative.eval z/A.eval z)+((1+(α.card:ℝ)*p/2:ℝ):ℂ)*((r:ℂ)/(1-(r:ℂ)*z)))=
    (((p/2:ℝ):ℂ)*(z*A.derivative.eval z)-((p*r/2:ℝ):ℂ)*(z*(z*A.derivative.eval z))+(((1+(α.card:ℝ)*p/2)*r:ℝ):ℂ)*(z*A.eval z))/(A.eval z*(1-(r:ℂ)*z))
  have hD':1-z*(r:ℂ)≠0:=by simpa[mul_comm] using hD
  field_simp[hD,hD',hP]
  push_cast
  ring

theorem diskK_rational_analytic {α:Multiset ℂ}{p r:ℝ}(hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1):
    ∃K:ℂ→ℂ,AnalyticOnNhd ℂ K (Metric.closedBall 0 1) ∧ ∀z:ℂ,‖z‖≤1→K z=diskK α p r z:=by
  let A:=diskFactorPolynomial α
  let T:=diskKNum A α.card p r
  let U:=diskKDen A r
  refine⟨fun z=>T.eval z/U.eval z,?_,fun z hz=>(diskK_eq_rational hα hr0 hr1 hz).symm⟩
  intro z hz
  exact ((AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) T) z (mem_univ z)).div ((AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) U) z (mem_univ z)) (diskKDen_ne_zero hα hr0 hr1 (by simpa[Metric.mem_closedBall,dist_zero_right] using hz))

theorem diskK_im_not_identically_zero {α:Multiset ℂ}{p r:ℝ}(hp:0<p)(hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1):
    ∃z:ℂ,‖z‖=1∧(diskK α p r z).im≠0:=by
  by_contra! h
  obtain ⟨K,hK,hEq⟩:=diskK_rational_analytic (p:=p) hα hr0 hr1
  have hpos:AnalyticOnNhd ℂ (fun z=>Complex.exp (Complex.I*K z)) (Metric.closedBall 0 1):=fun z hz=>
    analyticAt_cexp.comp ((analyticAt_const (v:=Complex.I)).mul (hK z hz))
  have hneg:AnalyticOnNhd ℂ (fun z=>Complex.exp (-Complex.I*K z)) (Metric.closedBall 0 1):=fun z hz=>
    analyticAt_cexp.comp ((analyticAt_const (v:=-Complex.I)).mul (hK z hz))
  have hplus(z:ℂ)(hz:‖z‖=1):‖Complex.exp (Complex.I*K z)‖≤1:=by
    rw[Complex.norm_exp,Complex.mul_re,hEq z hz.le,h z hz]
    simp
  have hminus(z:ℂ)(hz:‖z‖=1):‖Complex.exp (-Complex.I*K z)‖≤1:=by
    rw[Complex.norm_exp,Complex.mul_re,hEq z hz.le,h z hz]
    simp
  have hzero(z:ℂ)(hz:‖z‖≤1):(K z).im=0:=by
    have h1:=actual_disk_norm_bound hpos hplus hz
    have h2:=actual_disk_norm_bound hneg hminus hz
    rw[Complex.norm_exp,Real.exp_le_one_iff,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub] at h1
    rw[Complex.norm_exp,Real.exp_le_one_iff,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,neg_zero,zero_mul,neg_one_mul,zero_sub,neg_neg] at h2
    linarith
  obtain ⟨c,hc⟩:∃c,∀z∈Metric.ball (0:ℂ) 1,K z=c:=
    (hK.mono Metric.ball_subset_closedBall).eq_const_of_im_eq_const
      (fun z hz=>hzero z (by simpa[Metric.mem_ball,dist_zero_right] using (Metric.ball_subset_closedBall hz : z∈Metric.closedBall (0:ℂ) 1)))
      Metric.isOpen_ball (convex_ball (0:ℂ) 1 |>.isConnected ⟨0,Metric.mem_ball_self zero_lt_one⟩)
  have hc0:c=0:=by
    rw[←hc 0 (Metric.mem_ball_self zero_lt_one),hEq 0 (by simp)]
    simp[diskK]
  let A:=diskFactorPolynomial α
  let T:=diskKNum A α.card p r
  have hT:T≠0:=diskKNum_ne_zero (diskFactorPolynomial_degree α) (by simp[diskFactorPolynomial_eval]) hp hr0
  have hRoots:Metric.ball (0:ℂ) 1⊆{z:ℂ|T.IsRoot z}:=by
    intro z hz
    have hZ:‖z‖≤1:=(by simpa[Metric.mem_ball,dist_zero_right] using hz : ‖z‖<1).le
    have H:=diskK_eq_rational (p:=p) hα hr0 hr1 hZ
    rw[←hEq z hZ,hc z hz,hc0] at H
    exact (div_eq_zero_iff.mp H.symm).resolve_right (diskKDen_ne_zero hα hr0 hr1 hZ)
  exact hT (Polynomial.eq_zero_of_infinite_isRoot _ ((infinite_of_mem_nhds (0:ℂ) (Metric.ball_mem_nhds 0 zero_lt_one)).mono hRoots))

theorem actual_disk_density_level_root_bound {α:Multiset ℂ}{p r I:ℝ}
    (hp:0<p)(hI:0<I)(hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1):
    ({z:ℂ|‖z‖=1∧diskBoundaryDensity α p r I z-1=0}:Set ℂ).encard≤((2*(α.card+1):ℕ):ℕ∞):=by
  let A:=diskFactorPolynomial α
  let T:=diskKNum A α.card p r
  let U:=diskKDen A r
  have H:=actual_rational_imaginary_circle_zeros (diskKNum_degree (diskFactorPolynomial_degree α) p r)
    (diskKDen_degree (diskFactorPolynomial_degree α) r)
    (fun z hz=>diskKDen_ne_zero hα hr0 hr1 hz.le)
    (by obtain ⟨z,hz,he⟩:=diskK_im_not_identically_zero hp hα hr0 hr1;exact ⟨z,hz,by rw[←diskK_eq_rational hα hr0 hr1 hz.le];exact he⟩)
  apply actual_disk_periodic_rolle_le (F:=fun z=>diskBoundaryDensity α p r I z-1)
    (G:=fun z=> (-2*(diskK α p r z).im)*diskBoundaryDensity α p r I z) _ (diskK_angular_log_density α p r I hI hα hr0 hr1) (2*(α.card+1))
  · refine (Set.encard_le_encard (t:={z:ℂ|‖z‖=1∧(T.eval z/U.eval z).im=0}) ?_).trans H
    intro z hz
    refine⟨hz.1,?_⟩
    rw[←diskK_eq_rational hα hr0 hr1 hz.1.le]
    have hh: (-2*(diskK α p r z).im)*diskBoundaryDensity α p r I z=0:=hz.2
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (diskBoundaryDensity_pos α p r I hI z).ne')).resolve_left (by norm_num)
  · exact continuous_iff_continuousAt.mpr (fun t=>(diskK_angular_log_density α p r I hI hα hr0 hr1 t).continuousAt)
end R552
