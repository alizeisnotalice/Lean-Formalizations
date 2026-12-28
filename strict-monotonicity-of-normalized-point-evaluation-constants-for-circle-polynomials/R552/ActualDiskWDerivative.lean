module
public import R552.ActualDiskRMEquation
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def diskPoissonSum (α:Multiset ℂ)(z:ℂ):ℝ:=(α.map fun t=>poissonKernel 0 t z).sum

theorem diskPoisson_positive {t z:ℂ}(ht:‖t‖<1)(hz:‖z‖=1):0<poissonKernel 0 t z:=by
  have hden:z-t≠0:=by intro h;rw[sub_eq_zero.mp h] at hz;linarith
  rw[poissonKernel_def,sub_zero,sub_zero,hz]
  exact div_pos (by nlinarith[norm_nonneg t]) (sq_pos_of_pos (norm_pos_iff.mpr hden))

theorem diskPoissonSum_positive {α:Multiset ℂ}(hα:∀t∈α,‖t‖<1)(hne:α≠0){z:ℂ}(hz:‖z‖=1):
    0<diskPoissonSum α z:=by
  induction α using Multiset.induction_on with
  | empty=>exact (hne rfl).elim
  | cons t α ih=>
    have hTail:∀u∈α,‖u‖<1:=fun u hu=>hα u (Multiset.mem_cons_of_mem hu)
    have hT:=diskPoisson_positive (hα t (Multiset.mem_cons_self _ _)) hz
    change 0<(α.cons t |>.map fun t=>poissonKernel 0 t z).sum
    rw[Multiset.map_cons,Multiset.sum_cons]
    by_cases h:α=0
    · simpa[h] using hT
    · exact add_pos hT (ih hTail h)

theorem diskH_re_poisson {t z:ℂ}(ht:‖t‖<1)(hz:‖z‖=1):
    2*(diskH t z).re=poissonKernel 0 t z-1:=by
  have H:=congrArg Complex.re (diskH_poisson_boundary ht hz)
  rw[diskHReverse_boundary ht hz,Complex.add_re,Complex.add_re,Complex.one_re,Complex.conj_re,Complex.ofReal_re] at H
  linarith

theorem diskK_re_poisson {α:Multiset ℂ}{p r:ℝ}(hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1){z:ℂ}(hz:‖z‖=1):
    2*(diskK α p r z).re=(1+(α.card:ℝ)*p/2)*poissonKernel 0 (r:ℂ) z-1-(p/2)*diskPoissonSum α z:=by
  have hr:‖(r:ℂ)‖<1:=by simpa[Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0] using hr1
  have hS:2*((α.map fun t=>diskH t z).sum).re=diskPoissonSum α z-(α.card:ℝ):=by
    induction α using Multiset.induction_on with
    | empty=>simp[diskPoissonSum]
    | cons t α ih=>
      have H:=diskH_re_poisson (hα t (Multiset.mem_cons_self _ _)) hz
      have H':=ih (fun u hu=>hα u (Multiset.mem_cons_of_mem hu))
      simp only[diskPoissonSum,Multiset.map_cons,Multiset.sum_cons,Complex.add_re,Multiset.card_cons,Nat.cast_add,Nat.cast_one] at *
      linarith
  rw[diskK_factor_formula]
  simp only[Complex.add_re,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
  have H:=diskH_re_poisson hr hz
  nlinarith [congrArg (fun x:ℝ=>(p/2)*x) hS,congrArg (fun x:ℝ=>(1+(α.card:ℝ)*p/2)*x) H]

def diskBlaschkeFactor (t z:ℂ):ℂ:=(z-t)/(1-conj t*z)

theorem diskBlaschke_product (α:Multiset ℂ)(z:ℂ):
    diskBlaschke α z=z*(α.map fun t=>diskBlaschkeFactor t z).prod:=by
  unfold diskBlaschke
  simp_rw[diskBlaschkeFactor]
  rw[diskFactorPolynomial_eval,Multiset.prod_map_div]
  ring

theorem diskBlaschkeFactor_hasDerivAt {t z:ℂ}(ht:‖t‖<1)(hz:‖z‖=1):
    HasDerivAt (diskBlaschkeFactor t) ((poissonKernel 0 t z:ℂ)/z*diskBlaschkeFactor t z) z:=by
  have hD:=diskH_den_ne ht hz
  have hN:z-t≠0:=by intro h;rw[sub_eq_zero.mp h] at hz;linarith
  have hn:z≠0:=by intro h;simp[h] at hz
  have h1:HasDerivAt (fun w:ℂ=>w-t) 1 z:=(hasDerivAt_id z).sub_const _
  have h2:HasDerivAt (fun w:ℂ=>1-conj t*w) (-conj t) z:=((hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).const_mul _)).congr_deriv (by ring)
  have H:=h1.div h2 hD
  convert H using 1
  · rfl
  · rw[←diskH_poisson_boundary ht hz]
    unfold diskBlaschkeFactor diskH diskHReverse
    field_simp [hD,hN,hn]
    ring

theorem diskBlaschkeProd_hasDerivAt {α:Multiset ℂ}(hα:∀t∈α,‖t‖<1){z:ℂ}(hz:‖z‖=1):
    HasDerivAt (fun w:ℂ=>(α.map fun t=>diskBlaschkeFactor t w).prod)
      ((diskPoissonSum α z:ℂ)/z*(α.map fun t=>diskBlaschkeFactor t z).prod) z:=by
  induction α using Multiset.induction_on with
  | empty=>simpa[diskPoissonSum] using (hasDerivAt_const z (1:ℂ))
  | cons t α ih=>
    have htail:∀u∈α,‖u‖<1:=fun u hu=>hα u (Multiset.mem_cons_of_mem hu)
    have H:=(diskBlaschkeFactor_hasDerivAt (hα t (Multiset.mem_cons_self _ _)) hz).mul (ih htail)
    simp only[Multiset.map_cons,Multiset.prod_cons]
    convert H using 1
    simp only[diskPoissonSum,Multiset.map_cons,Multiset.sum_cons,Complex.ofReal_add]
    ring

theorem diskBlaschke_hasDerivAt {α:Multiset ℂ}(hα:∀t∈α,‖t‖<1){z:ℂ}(hz:‖z‖=1):
    HasDerivAt (diskBlaschke α) ((1+(diskPoissonSum α z:ℂ))/z*diskBlaschke α z) z:=by
  have hn:z≠0:=by intro h;simp[h] at hz
  have H:=(hasDerivAt_id z).mul (diskBlaschkeProd_hasDerivAt hα hz)
  rw[show diskBlaschke α=(fun z:ℂ=>z*(α.map fun t=>diskBlaschkeFactor t z).prod) by funext z;exact diskBlaschke_product α z]
  convert H using 1
  · rfl
  · simp only[id_eq,one_mul]
    field_simp[hn] <;> ring

theorem diskBlaschke_analytic {α:Multiset ℂ}(hα:∀t∈α,‖t‖<1):
    AnalyticOnNhd ℂ (diskBlaschke α) (Metric.closedBall 0 1):=by
  intro z hz
  have hZ:‖z‖≤1:=by simpa[Metric.mem_closedBall,dist_zero_right] using hz
  let B:Polynomial ℂ:=(α.map fun t=>X-Polynomial.C t).prod
  have hB(w:ℂ):B.eval w=(α.map fun t=>w-t).prod:=by simp[B,eval_multiset_prod,Multiset.map_map]
  have he:diskBlaschke α=(fun w:ℂ=>w*B.eval w/(diskFactorPolynomial α).eval w):=by funext w;rw[diskBlaschke,hB]
  rw[he]
  exact (analyticAt_id.mul ((AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) B) z (mem_univ z))).div
    ((AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) (diskFactorPolynomial α)) z (mem_univ z)) (diskFactorPolynomial_nonzero hα hZ)
end R552
