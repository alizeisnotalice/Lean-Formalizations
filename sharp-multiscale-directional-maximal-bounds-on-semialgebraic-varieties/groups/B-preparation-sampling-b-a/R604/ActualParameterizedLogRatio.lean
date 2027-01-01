module
public import R604.ActualParameterizedPolynomialPath

@[expose] public section
namespace R604
open Set Filter MvPolynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def cadGraphLogDen {n:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ):MvPolynomial (Fin (n+2)) ℝ:=
  cadTupleVar (n:=n) (k:=2) 1 * cadGraphDZ p

def cadGraphLogNumer {n:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ):MvPolynomial (Fin (n+2)) ℝ:=
  let A:=cadGraphDT p
  let B:=cadGraphLogDen p
  (A*cadGraphDT B-B*cadGraphDT A)*cadGraphDZ p-A*(A*cadGraphDZ B-B*cadGraphDZ A)

theorem cadGraphLogDen_degree {n D:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ)(hp:p.totalDegree≤D):
    (cadGraphLogDen p).totalDegree≤D+1:=by
  exact (MvPolynomial.totalDegree_mul _ _).trans (by have h:=(cadGraphDZ_degree p).trans hp;have h1:=cadTupleVar_degree (n:=n) (k:=2) 1;omega)

theorem cadGraphLogNumer_degree {n D:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ)(hp:p.totalDegree≤D):
    (cadGraphLogNumer p).totalDegree≤3*D+1:=by
  let A:=cadGraphDT p
  let B:=cadGraphLogDen p
  have hA:A.totalDegree≤D:=(cadGraphDT_degree p).trans hp
  have hB:B.totalDegree≤D+1:=cadGraphLogDen_degree p hp
  have hP:∀q:MvPolynomial (Fin (n+2)) ℝ,(A*cadGraphDT q-q*cadGraphDT A).totalDegree≤D+q.totalDegree:=by
    intro q
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hA (cadGraphDT_degree q)))
      ((MvPolynomial.totalDegree_mul _ _).trans (by have H:=(cadGraphDT_degree A).trans hA;omega)))
  have hQ:∀q:MvPolynomial (Fin (n+2)) ℝ,(A*cadGraphDZ q-q*cadGraphDZ A).totalDegree≤D+q.totalDegree:=by
    intro q
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hA (cadGraphDZ_degree q)))
      ((MvPolynomial.totalDegree_mul _ _).trans (by have H:=(cadGraphDZ_degree A).trans hA;omega)))
  unfold cadGraphLogNumer
  change ((A*cadGraphDT B-B*cadGraphDT A)*cadGraphDZ p-A*(A*cadGraphDZ B-B*cadGraphDZ A)).totalDegree≤_
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by have H:=hP B;have HC:=(cadGraphDZ_degree p).trans hp;omega)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by have H:=hQ B;omega)

theorem cadGraphImplicitDerivative {n:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ)(y:Ambient n)(g:ℝ→ℝ)(t h:ℝ)
    (hg:HasDerivAt g h t)(hZero:∀ᶠs in 𝓝 t,saEval p (cadTuplePoint y ![s,g s])=0)
    (hSimple:saEval (cadGraphDZ p) (cadTuplePoint y ![t,g t])≠0):
    h= -saEval (cadGraphDT p) (cadTuplePoint y ![t,g t])/saEval (cadGraphDZ p) (cadTuplePoint y ![t,g t]):=by
  have H:=cadGraphPolynomial_hasDerivAt p y g t h hg
  have hE:(fun s=>saEval p (cadTuplePoint y ![s,g s]))=ᶠ[𝓝 t](fun _=>0):=hZero
  have hC:= (H.congr_of_eventuallyEq hE.symm).unique (hasDerivAt_const t 0)
  apply (eq_div_iff hSimple).mpr
  linarith

theorem cadGraphLogDen_eval {n:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ)(y:Ambient n)(t z:ℝ):
    saEval (cadGraphLogDen p) (cadTuplePoint y ![t,z])=z*saEval (cadGraphDZ p) (cadTuplePoint y ![t,z]):=by
  unfold cadGraphLogDen
  change MvPolynomial.eval _ _=_
  rw [map_mul]
  change saEval (cadTupleVar (n:=n) (k:=2) 1) _ * _ = _
  rw [cadTupleVar_eval]
  rfl

theorem cadGraphLogRatio_deriv {n:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ)(y:Ambient n)(g:ℝ→ℝ)(t h:ℝ)
    (hg:HasDerivAt g h t)(hZero:∀ᶠs in 𝓝 t,saEval p (cadTuplePoint y ![s,g s])=0)
    (hSimple:saEval (cadGraphDZ p) (cadTuplePoint y ![t,g t])≠0)(hg0:g t≠0):
    HasDerivAt (fun s=> -saEval (cadGraphDT p) (cadTuplePoint y ![s,g s])/saEval (cadGraphLogDen p) (cadTuplePoint y ![s,g s]))
      (saEval (cadGraphLogNumer p) (cadTuplePoint y ![t,g t])/
        (saEval (cadGraphDZ p) (cadTuplePoint y ![t,g t])*(saEval (cadGraphLogDen p) (cadTuplePoint y ![t,g t]))^2)) t:=by
  let x:=cadTuplePoint y ![t,g t]
  let A:=cadGraphDT p
  let B:=cadGraphLogDen p
  have hB:saEval B x≠0:=by unfold B x;rw [cadGraphLogDen_eval];exact mul_ne_zero hg0 hSimple
  have H:= (cadGraphPolynomial_hasDerivAt A y g t h hg).neg.div (cadGraphPolynomial_hasDerivAt B y g t h hg) hB
  have he:=cadGraphImplicitDerivative p y g t h hg hZero hSimple
  convert H using 1
  unfold cadGraphLogNumer
  change saEval ((A*cadGraphDT B-B*cadGraphDT A)*cadGraphDZ p-A*(A*cadGraphDZ B-B*cadGraphDZ A)) x / (saEval (cadGraphDZ p) x*(saEval B x)^2)=_
  unfold saEval
  simp only [map_sub,map_mul]
  change ( (saEval A x*saEval (cadGraphDT B) x-saEval B x*saEval (cadGraphDT A) x)*saEval (cadGraphDZ p) x-
    saEval A x*(saEval A x*saEval (cadGraphDZ B) x-saEval B x*saEval (cadGraphDZ A) x))/(saEval (cadGraphDZ p) x*(saEval B x)^2)=_
  change ( (saEval A x*saEval (cadGraphDT B) x-saEval B x*saEval (cadGraphDT A) x)*saEval (cadGraphDZ p) x-
    saEval A x*(saEval A x*saEval (cadGraphDZ B) x-saEval B x*saEval (cadGraphDZ A) x))/(saEval (cadGraphDZ p) x*(saEval B x)^2)=
    (-(saEval (cadGraphDT A) x+h*saEval (cadGraphDZ A) x)*saEval B x-(-saEval A x)*(saEval (cadGraphDT B) x+h*saEval (cadGraphDZ B) x))/(saEval B x)^2
  change h= -saEval A x/saEval (cadGraphDZ p) x at he
  rw [he]
  have hC:saEval (cadGraphDZ p) x≠0:=hSimple
  field_simp [hB,hC]
  ring

end
end R604
