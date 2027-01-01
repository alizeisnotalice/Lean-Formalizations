module
public import R604.ActualParameterizedCoefficientCut

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_prepared_parameterized_logder {n D:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ)(hp:p.totalDegree≤D)(y:Ambient n)
    (g:ℝ→ℝ){a c:ℝ}(hAc:a<c)(hC:ContinuousOn g (Ioo a c))
    (hRoot:∀t∈Ioo a c,saEval p (cadTuplePoint y ![t,g t])=0)
    (hSimple:∀t∈Ioo a c,saEval (cadGraphDZ p) (cadTuplePoint y ![t,g t])≠0)
    (hg0:∀t∈Ioo a c,g t≠0)
    (hA:CommonWeakSign (fun t=>saEval (cadGraphDT p) (cadTuplePoint y ![t,g t])) (Ioo a c))
    (hB:CommonWeakSign (fun t=>saEval (cadGraphLogDen p) (cadTuplePoint y ![t,g t])) (Ioo a c))
    (hDz:CommonWeakSign (fun t=>saEval (cadGraphDZ p) (cadTuplePoint y ![t,g t])) (Ioo a c))
    (hN:CommonWeakSign (fun t=>saEval (cadGraphLogNumer p) (cadTuplePoint y ![t,g t])) (Ioo a c))
    (hNo:∀t∈Ioo a c,t∉cadParameterizedCoefficientCut p D y):
    (∀t∈Ioo a c,AnalyticAt ℝ g t)∧∀t∈Ioo a c,
      |deriv g t/g t|≤20*((D:ℝ)+1)^4/markerDistance a c t:=by
  have hAnalytic:=actual_parameterized_simple_branch_analytic p y g hC hRoot
    (fun t ht=>by rw [←cadGraphDZ_last_eval];exact hSimple t ht)
  refine ⟨hAnalytic,?_⟩
  have hMon:=actual_parameterized_log_monotone p y g hAnalytic hRoot hSimple hg0 hA hB hDz hN
  let P:=cadFixedBivariate p y
  have hDP:bivariateDegreeLE P D:=cadFixedBivariate_degree p hp y
  have hP:P≠0:=by
    intro h
    let t:ℝ:=(a+c)/2
    have ht:t∈Ioo a c:=⟨by dsimp [t];linarith,by dsimp [t];linarith⟩
    have hZ:=cadGraphDZ_last_eval p y t (g t)
    rw [←cadFixedBivariate_DY_eval] at hZ
    change saEval (cadGraphDZ p) (cadTuplePoint y ![t,g t])=bivariateEval (bivariateDY P) t (g t) at hZ
    rw [h] at hZ
    simp [bivariateDY,bivariateEval,bivariateAt] at hZ
    exact hSimple t ht hZ
  intro t ht
  let d:=markerDistance a c t
  have hd:0<d:=markerDistance_pos ht
  have hNo':∀z∈Ioo a c,z∉bivariateCoeffCut P D:=by
    intro z hz
    rw [←cadParameterizedCoefficientCut_exact]
    exact hNo z hz
  have hCoef:=bivariateCoeffCut_dist ht hNo'
  let R:=d/(10*((D:ℝ)+1))
  have hR:R<d:=by unfold R;exact div_lt_self hd (by linarith [Nat.cast_nonneg (α:=ℝ) D])
  have hSub:Icc (t-R) (t+R)⊆Ioo a c:=by
    intro u hu
    have h₁:d≤t-a:=min_le_left _ _
    have h₂:d≤c-t:=min_le_right _ _
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have H:=actual_root_log_derivative (fun i:Fin (D+1)=>P.coeff i.val)
    (fun i=>hDP.2 i.val) hd hCoef (bivariateCoeff_nonzero hP hDP) g (deriv g)
    (fun u hu=>(hAnalytic u (hSub hu)).differentiableAt.hasDerivAt)
    (fun u hu=>hg0 u (hSub hu))
    (fun u hu=>by rw [←bivariateEval_coeff_sum hDP,cadFixedBivariate_eval];exact hRoot u (hSub hu))
    (hMon.imp (fun h=>h.mono hSub) (fun h=>h.mono hSub))
  convert H using 1
  push_cast
  ring

end
end R604
