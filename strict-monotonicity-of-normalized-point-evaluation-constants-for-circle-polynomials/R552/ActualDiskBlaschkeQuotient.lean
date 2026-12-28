module
public import R552.ActualDiskExactDivisor
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def diskBlaschke (α:Multiset ℂ)(z:ℂ):ℂ:=
    (z*(α.map fun t=>z-t).prod)/(diskFactorPolynomial α).eval z

def diskThetaExtended (M:ℂ→ℂ)(z:ℂ):ℂ:=1-(M z)⁻¹

theorem diskFactorPolynomial_nonzero {α:Multiset ℂ}(hα:∀t∈α,‖t‖<1){z:ℂ}(hz:‖z‖≤1):
    (diskFactorPolynomial α).eval z≠0:=by
  rw[diskFactorPolynomial_eval]
  apply Multiset.prod_ne_zero
  intro he
  obtain ⟨t,ht,h⟩:=Multiset.mem_map.mp he
  have H:=diskFactor_re_pos ((mul_le_of_le_one_right (norm_nonneg t) hz).trans_lt (hα t ht))
  rw[h,Complex.zero_re] at H
  linarith

theorem diskBlaschke_norm_one {α:Multiset ℂ}(hα:∀t∈α,‖t‖<1){z:ℂ}(hz:‖z‖=1):
    ‖diskBlaschke α z‖=1:=by
  have he:‖(α.map fun t=>z-t).prod‖=‖(α.map fun t=>1-conj t*z).prod‖:=by
    induction α using Multiset.induction_on with
    | empty=>simp
    | cons t α ih=>
      rw[Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,norm_mul,norm_mul,
        reflected_factor_boundary_norm hz,ih (fun s hs=>hα s (Multiset.mem_cons_of_mem hs))]
  rw[diskBlaschke,norm_div,norm_mul,hz,one_mul,he,←diskFactorPolynomial_eval,
    div_self (norm_ne_zero_iff.mpr (diskFactorPolynomial_nonzero hα hz.le))]

/-- Actual analytic quotient factorization, formed from the analytic residual
and the genuine zero divisor, with all exterior factors retained in the
zero-free residual on the closed unit disk. -/
theorem actual_disk_factor_residual {f:ℂ→ℂ}{R:ℝ}(hR:1<R)
    (hf:AnalyticOnNhd ℂ f (Metric.closedBall 0 R))(hn:∃z∈Metric.closedBall (0:ℂ) R,f z≠0)
    (β:Multiset ℂ)(hβ:∀t∈β,‖t‖<1)
    (hOrder:∀z:ℂ,‖z‖≤1→analyticOrderAt f z=(β.count z:ℕ∞)):
    ∃g:ℂ→ℂ,AnalyticOnNhd ℂ g (Metric.closedBall 0 1) ∧
      (∀z:ℂ,‖z‖≤1→g z≠0) ∧
      ∀ z:ℂ,‖z‖≤1→f z=g z*(β.map fun t=>z-t).prod:=by
  classical
  obtain ⟨S,m,h,hS,ho,hOut,ha,hN,hEq⟩:=actual_analytic_disk_zeros (zero_lt_one.trans hR) hf hn
  let U:=S.filter fun t=>‖t‖≤1
  let V:=S.filter fun t=>¬‖t‖≤1
  let g(z:ℂ):ℂ:=h z*∏t∈V,(z-t)^m t
  have hC(z:ℂ)(hz:‖z‖≤1):z∈Metric.closedBall (0:ℂ) R:=by
    rw[Metric.mem_closedBall,dist_zero_right];exact hz.trans hR.le
  have hM(z:ℂ)(hz:‖z‖≤1):m z=β.count z:=by
    have H:=(ho z (hC z hz)).symm.trans (hOrder z hz)
    exact ENat.natCast_inj.mp H
  have hU:U=β.toFinset:=by
    ext t
    rw[Finset.mem_filter,Multiset.mem_toFinset]
    constructor
    · rintro ⟨ht,hZ⟩
      exact Multiset.count_pos.mp ((hM t hZ) ▸ (hS t ht).2)
    · intro ht
      have hZ:‖t‖≤1:=(hβ t ht).le
      refine ⟨?_,hZ⟩
      by_contra! he
      have HH:=hM t hZ
      rw[hOut t he] at HH
      have H:=Multiset.count_pos.mpr ht
      omega
  refine ⟨g,?_,?_,?_⟩
  · intro z hz
    have hZ:‖z‖≤1:=by simpa[Metric.mem_closedBall,dist_zero_right] using hz
    exact (ha z (hC z hZ)).mul (Finset.analyticAt_fun_prod V fun t ht=>(analyticAt_id.sub analyticAt_const).pow _)
  · intro z hz
    apply mul_ne_zero (hN z (hC z hz))
    apply Finset.prod_ne_zero_iff.mpr
    intro t ht
    apply pow_ne_zero
    intro he
    exact (Finset.mem_filter.mp ht).2 (sub_eq_zero.mp he ▸ hz)
  · intro z hz
    have hP:∏t∈U,(z-t)^m t=(β.map fun t=>z-t).prod:=by
      rw[hU,Finset.prod_multiset_map_count]
      apply Finset.prod_congr rfl
      intro u hu
      rw[hM u (hβ u (Multiset.mem_toFinset.mp hu)).le]
    rw[hEq (hC z hz)]
    change h z*(∏t∈S,(z-t)^m t)=g z*(β.map fun t=>z-t).prod
    rw[←hP,←Finset.prod_filter_mul_prod_filter_not S (fun t:ℂ=>‖t‖≤1) (fun t=>(z-t)^m t)]
    change h z*((∏t∈U,(z-t)^m t)*(∏t∈V,(z-t)^m t))=_
    unfold g
    ring

theorem diskThetaExtended_nonzero_den {M:ℂ→ℂ}{α:Multiset ℂ}{p r I:ℝ}
    (hI:0<I)(hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1)
    (hMass:(∫x:CirclePoint,(diskBoundaryDensity α p r I (circleCoord x):ℂ)∂circleProbability)=1)
    (hM:AnalyticOnNhd ℂ M (Metric.closedBall 0 1))(hEq:∀w:ℂ,‖w‖<1→M w=diskCauchyTransform α p r I w):
    (∀z:ℂ,‖z‖≤1→1/2<(M z).re) ∧
    (∀z:ℂ,‖z‖≤1→M z≠0) ∧ (∀z:ℂ,‖z‖≤1→‖diskThetaExtended M z‖<1):=by
  have hRe(z:ℂ)(hz:‖z‖≤1):1/2<(M z).re:=by
    rcases lt_or_eq_of_le hz with h|h
    · rw[hEq z h]
      exact diskCauchyTransform_re_gt_half α p r I hI hα hr0 hr1 h
    · have H:=(actual_disk_extended_transform_boundary hMass hα hr0 hr1 hM hEq).2 z h
      linarith[diskBoundaryDensity_pos α p r I hI z]
  have hDen(z:ℂ)(hz:‖z‖≤1):M z≠0:=by
    intro h
    have H:=hRe z hz
    rw[h,Complex.zero_re] at H
    linarith
  refine ⟨hRe,hDen,fun z hz=>?_⟩
  have hh:‖M z-1‖^2<‖M z‖^2:=by
    simp only[←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero]
    nlinarith[hRe z hz]
  have hh':‖M z-1‖<‖M z‖:=by nlinarith[norm_nonneg (M z-1),norm_nonneg (M z)]
  rw[diskThetaExtended,show 1-(M z)⁻¹=(M z-1)/M z by field_simp[hDen z hz],norm_div,div_lt_one (norm_pos_iff.mpr (hDen z hz))]
  exact hh'

/-- The exact analytic J=Θ/W, genuinely zero-free even at every old zero. -/
theorem actual_disk_J_exists {M:ℂ→ℂ}{R:ℝ}(hR:1<R)
    (hM:AnalyticOnNhd ℂ M (Metric.closedBall 0 R))
    (hn:∃z∈Metric.closedBall (0:ℂ) R,M z-1≠0)
    {α:Multiset ℂ}(hα:∀t∈α,‖t‖<1)(hDen:∀z:ℂ,‖z‖≤1→M z≠0)
    (hΘ:∀z:ℂ,‖z‖≤1→‖diskThetaExtended M z‖<1)
    (hOrder:∀z:ℂ,‖z‖≤1→analyticOrderAt (fun w=>M w-1) z=(((0:ℂ)::ₘα).count z:ℕ∞)):
    ∃J:ℂ→ℂ,AnalyticOnNhd ℂ J (Metric.closedBall 0 1) ∧ (∀z:ℂ,‖z‖≤1→J z≠0) ∧
      (∀z:ℂ,‖z‖≤1→diskThetaExtended M z=J z*diskBlaschke α z) ∧
      (∀z:ℂ,‖z‖=1→‖J z‖=‖diskThetaExtended M z‖):=by
  let β:Multiset ℂ:=(0:ℂ)::ₘα
  have hβ(t:ℂ)(ht:t∈β):‖t‖<1:=by
    rcases Multiset.mem_cons.mp ht with h|h
    · simp[h]
    · exact hα t h
  obtain ⟨g,hg,hgn,hF⟩:=actual_disk_factor_residual hR (fun z hz=>(hM z hz).sub analyticAt_const) hn β hβ hOrder
  let J(z:ℂ):ℂ:=g z*(diskFactorPolynomial α).eval z/M z
  have hJ:AnalyticOnNhd ℂ J (Metric.closedBall 0 1):=by
    intro z hz
    have hZ:‖z‖≤1:=by simpa[Metric.mem_closedBall,dist_zero_right] using hz
    have hRZ:z∈Metric.closedBall (0:ℂ) R:=by rw[Metric.mem_closedBall,dist_zero_right];exact hZ.trans hR.le
    exact ((hg z hz).mul ((AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) (diskFactorPolynomial α)) z (mem_univ z))).div (hM z hRZ) (hDen z hZ)
  have hJn(z:ℂ)(hz:‖z‖≤1):J z≠0:=div_ne_zero (mul_ne_zero (hgn z hz) (diskFactorPolynomial_nonzero hα hz)) (hDen z hz)
  have hW(z:ℂ)(hz:‖z‖≤1):diskThetaExtended M z=J z*diskBlaschke α z:=by
    have H:=hF z hz
    change M z-1=g z*(β.map fun t=>z-t).prod at H
    simp only[β,Multiset.map_cons,Multiset.prod_cons,sub_zero] at H
    rw[diskThetaExtended,show 1-(M z)⁻¹=(M z-1)/M z by field_simp[hDen z hz],H]
    unfold J diskBlaschke
    field_simp [hDen z hz,diskFactorPolynomial_nonzero hα hz]
  exact ⟨J,hJ,hJn,hW,fun z hz=>by rw[hW z hz.le,norm_mul,diskBlaschke_norm_one hα hz,mul_one]⟩
end R552
