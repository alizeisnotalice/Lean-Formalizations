module
public import R604.ActualParameterizedLogRatio

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_parameterized_log_monotone {n:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ)(y:Ambient n)(g:ℝ→ℝ){l r:ℝ}
    (hg:∀t∈Ioo l r,AnalyticAt ℝ g t)(hRoot:∀t∈Ioo l r,saEval p (cadTuplePoint y ![t,g t])=0)
    (hSimple:∀t∈Ioo l r,saEval (cadGraphDZ p) (cadTuplePoint y ![t,g t])≠0)
    (hg0:∀t∈Ioo l r,g t≠0)
    (hA:CommonWeakSign (fun t=>saEval (cadGraphDT p) (cadTuplePoint y ![t,g t])) (Ioo l r))
    (hB:CommonWeakSign (fun t=>saEval (cadGraphLogDen p) (cadTuplePoint y ![t,g t])) (Ioo l r))
    (hC:CommonWeakSign (fun t=>saEval (cadGraphDZ p) (cadTuplePoint y ![t,g t])) (Ioo l r))
    (hN:CommonWeakSign (fun t=>saEval (cadGraphLogNumer p) (cadTuplePoint y ![t,g t])) (Ioo l r)):
    MonotoneOn (fun t=>|deriv g t/g t|) (Ioo l r)∨AntitoneOn (fun t=>|deriv g t/g t|) (Ioo l r):=by
  let A:=fun t=>saEval (cadGraphDT p) (cadTuplePoint y ![t,g t])
  let B:=fun t=>saEval (cadGraphLogDen p) (cadTuplePoint y ![t,g t])
  let C:=fun t=>saEval (cadGraphDZ p) (cadTuplePoint y ![t,g t])
  let N:=fun t=>saEval (cadGraphLogNumer p) (cadTuplePoint y ![t,g t])
  let F:=fun t=> -A t/B t
  have hEq:∀t∈Ioo l r,deriv g t/g t=F t:=by
    intro t ht
    have hE:=cadGraphImplicitDerivative p y g t (deriv g t) (hg t ht).differentiableAt.hasDerivAt
      (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu;exact hRoot u hu) (hSimple t ht)
    unfold F A B
    rw [cadGraphLogDen_eval,hE]
    ring
  have hDer:∀t∈Ioo l r,HasDerivAt F (N t/(C t*(B t)^2)) t:=by
    intro t ht
    exact cadGraphLogRatio_deriv p y g t (deriv g t) (hg t ht).differentiableAt.hasDerivAt
      (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu;exact hRoot u hu) (hSimple t ht) (hg0 t ht)
  have hFSign:CommonWeakSign F (Ioo l r):=commonWeakSign_div (commonWeakSign_neg hA) hB
  have hDSign:CommonWeakSign (fun t=>N t/(C t*(B t)^2)) (Ioo l r):=
    commonWeakSign_div hN (commonWeakSign_mul hC (Or.inl fun _ _=>sq_nonneg _))
  have hFC:ContinuousOn F (Ioo l r):=fun t ht=>(hDer t ht).continuousAt.continuousWithinAt
  have hFD:DifferentiableOn ℝ F (interior (Ioo l r)):=fun t ht=>(hDer t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hMon:MonotoneOn F (Ioo l r)∨AntitoneOn F (Ioo l r):=by
    rcases hDSign with h|h
    · left;exact monotoneOn_of_deriv_nonneg (convex_Ioo l r) hFC hFD (fun t ht=>by rw [(hDer t (interior_subset ht)).deriv];exact h t (interior_subset ht))
    · right;exact antitoneOn_of_deriv_nonpos (convex_Ioo l r) hFC hFD (fun t ht=>by rw [(hDer t (interior_subset ht)).deriv];exact h t (interior_subset ht))
  rcases hFSign with hS|hS <;> rcases hMon with hM|hM
  · left;intro t ht u hu htu;change |deriv g t/g t|≤|deriv g u/g u|;rw [hEq t ht,hEq u hu,abs_of_nonneg (hS t ht),abs_of_nonneg (hS u hu)];exact hM ht hu htu
  · right;intro t ht u hu htu;change |deriv g u/g u|≤|deriv g t/g t|;rw [hEq t ht,hEq u hu,abs_of_nonneg (hS t ht),abs_of_nonneg (hS u hu)];exact hM ht hu htu
  · right;intro t ht u hu htu;change |deriv g u/g u|≤|deriv g t/g t|;rw [hEq t ht,hEq u hu,abs_of_nonpos (hS t ht),abs_of_nonpos (hS u hu)];exact neg_le_neg (hM ht hu htu)
  · left;intro t ht u hu htu;change |deriv g t/g t|≤|deriv g u/g u|;rw [hEq t ht,hEq u hu,abs_of_nonpos (hS t ht),abs_of_nonpos (hS u hu)];exact neg_le_neg (hM ht hu htu)

end
end R604
