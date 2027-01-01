module
public import R604.ActualLemma52Uniform

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_finite_fiber_active_atom {n:ℕ}(A:SAExpr (n+1))(y:Ambient n)(t:ℝ)
    (hT:A.holds (concatAmbient y (scalarPoint t)))
    (hFin:Set.Finite {s:ℝ|A.holds (concatAmbient y (scalarPoint s))}):
    ∃p∈A.atoms,parameterPolynomialSpecialize (splitLastPolynomial p) y≠0∧
      (parameterPolynomialSpecialize (splitLastPolynomial p) y).eval t=0:=by
  let b:=trueFiberExpr A y
  have ht:b.holds (scalarPoint t):=(trueFiberExpr_evaluation A y t).mpr hT
  have hNo:scalarPoint t∉interior b.denotation:=by
    intro H
    have hN:b.denotation∈𝓝 (scalarPoint t):=mem_interior_iff_mem_nhds.mp H
    have hC:ContinuousAt scalarPoint t:=by
      unfold scalarPoint
      exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 1=>ℝ)).symm.continuous.comp (continuous_pi (fun _=>continuous_id))).continuousAt
    have hS: {s:ℝ|A.holds (concatAmbient y (scalarPoint s))}∈𝓝 t:=by
      have H:=hC.tendsto.eventually hN
      exact H.mono (fun u hu=>(trueFiberExpr_evaluation A y u).mp hu)
    obtain ⟨ε,hε,hSub⟩:=Metric.mem_nhds_iff.mp hS
    have hI:Ioo (t-ε) (t+ε)⊆{s:ℝ|A.holds (concatAmbient y (scalarPoint s))}:=by
      intro s hs
      apply hSub
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith [hs.1,hs.2]
    exact (Set.Ioo_infinite (show t-ε<t+ε by linarith)) (hFin.subset hI)
  have h0:=b.cutPolynomial_boundary (scalarPoint t) ht hNo
  unfold SAExpr.cutPolynomial saEval at h0
  rw [map_prod] at h0
  obtain ⟨r,hr,hrz⟩:=Finset.prod_eq_zero_iff.mp h0
  obtain ⟨hrA,hrNZ⟩:=Finset.mem_filter.mp hr
  change r∈(A.subst (scalarFiberPolynomials (m:=1) y)).atoms at hrA
  rw [SAExpr.atoms_subst_actual] at hrA
  obtain ⟨p,hpa,rfl⟩:=Finset.mem_image.mp hrA
  have hP:=splitLastPolynomial_specialization p y
  have hpNZ:parameterPolynomialSpecialize (splitLastPolynomial p) y≠0:=by
    rw [hP];exact mvToUnivariate_ne_zero hrNZ
  refine ⟨p,hpa,hpNZ,?_⟩
  rw [hP,mvToUnivariate_eval]
  exact hrz

end
end R604
