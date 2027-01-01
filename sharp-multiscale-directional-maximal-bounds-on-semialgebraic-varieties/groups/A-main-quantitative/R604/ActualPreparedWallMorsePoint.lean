module
public import R604.ActualChartWallPreparation

@[expose] public section
namespace R604
open Set Filter MvPolynomial MeasureTheory
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def CADFreeChart.barrierWall {n:ℕ}{S:Set (Ambient n)}(A:CADFreeChart S)
    (b:SAExpr A.m)(Q:MvPolynomial (Fin n) ℝ):MvPolynomial (Fin n) ℝ:=
  Q*cadCoordinateLiftPolynomial A.e b.cutPolynomial

theorem CADFreeChart.barrierWall_eval {n:ℕ}{S:Set (Ambient n)}(A:CADFreeChart S)
    (b:SAExpr A.m)(Q:MvPolynomial (Fin n) ℝ)(x:Ambient n):
    saEval (A.barrierWall b Q) x=saEval Q x*saEval b.cutPolynomial (coordinateProjection A.e x):=by
  unfold CADFreeChart.barrierWall
  change MvPolynomial.eval _ _=_
  rw [map_mul]
  change saEval Q x*saEval (cadCoordinateLiftPolynomial A.e b.cutPolynomial) x=_
  rw [cadCoordinateLiftPolynomial_eval]

theorem CADFreeChart.barrierWall_degree {n B L:ℕ}{S:Set (Ambient n)}(A:CADFreeChart S)
    (b:SAExpr A.m)(hB:b.size≤B)(hD:b.degree≤B)(Q:MvPolynomial (Fin n) ℝ)(hQ:Q.totalDegree≤L):
    (A.barrierWall b Q).totalDegree≤L+B^2:=
  (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hQ
    ((cadCoordinateLiftPolynomial_degree _ _).trans
      (b.cutPolynomial_degree.trans (by rw [pow_two];exact Nat.mul_le_mul hB hD))))

/-- For a genuine prepared chart and a selected original complement
component, a coercive polynomial cost with the free-domain boundary
wall, perturbed by a sufficiently small linear function of the free
coordinates, attains an interior critical point of the chart cost. -/
theorem actual_prepared_wall_component_morse_point {n L:ℕ}{S:Set (Ambient n)}
    (A:CADFreeChart S)(b:SAExpr A.m)(hb:b.denotation=A.U)
    (Q:MvPolynomial (Fin n) ℝ)(hP:(A.barrierWall b Q).totalDegree≤L)
    (ε R η:ℝ)(hε:0<ε)(hR:1≤R)(hη:0<η)
    (hDom:(polynomialAbsCoeffSum (A.barrierWall b Q))^2<ε*R^2)
    (ell:Ambient A.m)
    (hSmall:∀z∈criticalClosedBox n R,|innerSL ℝ ell (coordinateProjection A.e z)|<η)
    (x:Ambient A.m)(hx:x∈A.U)(hxQ:saEval Q (A.f x)≠0)
    (hxBox:A.f x∈criticalClosedBox n R)
    (hxPos:2*η<saEval (penalizedWallPolynomial (A.barrierWall b Q) L ε) (A.f x)):
    let U:={y∈A.U|saEval Q (A.f y)≠0}
    let f:Ambient A.m→ℝ:=fun y=>saEval (penalizedWallPolynomial (A.barrierWall b Q) L ε) (A.f y)
    ∃y∈connectedComponentIn U x,actualFreeGradient f y=ell:=by
  let U: Set (Ambient A.m):={y∈A.U|saEval Q (A.f y)≠0}
  let C:=connectedComponentIn U x
  let P:=A.barrierWall b Q
  let F:=saEval (penalizedWallPolynomial P L ε)
  let Φ:Ambient n→ℝ:=fun z=>F z-innerSL ℝ ell (coordinateProjection A.e z)
  let K:=criticalClosedBox n R∩closure (A.f '' C)
  have hUOpen:IsOpen U:=A.wall_domain_open Q
  have hxU:x∈U:=⟨hx,hxQ⟩
  have hCsub:C⊆A.U:=fun y hy=>(connectedComponentIn_subset U x hy).1
  have hxC:x∈C:=mem_connectedComponentIn hxU
  have hK:IsCompact K:=(criticalClosedBox_compact n R).inter_right isClosed_closure
  have hxK:A.f x∈K:=⟨hxBox,subset_closure ⟨x,hxC,rfl⟩⟩
  have hF:Continuous F:=saEval_continuous _
  have hPhi:Continuous Φ:=hF.sub ((innerSL ℝ ell).continuous.comp (cadFreeCoordinateCLM A.e).continuous)
  obtain ⟨z,hz,hMax⟩:=hK.exists_isMaxOn ⟨A.f x,hxK⟩ hPhi.continuousOn
  have hxBig:η<Φ (A.f x):=by
    have H:=abs_lt.mp (hSmall (A.f x) hxBox)
    unfold Φ F P
    linarith
  have hBig:η<Φ z:=hxBig.trans_le (hMax hxK)
  have hPos:0<F z:=by
    have H:=abs_lt.mp (hSmall z hz.1)
    unfold Φ at hBig
    linarith
  have hzOpen:z∈criticalOpenBox n R:=by
    by_contra h
    exact (not_lt_of_ge hPos.le) (critical_penalty_boundary_negative P hP ε R hε hR hDom z hz.1 h)
  have hPnz:saEval P z≠0:=by
    intro h
    unfold F at hPos
    rw [penalizedWallPolynomial_eval,h,zero_pow (by decide),zero_sub] at hPos
    exact (not_lt_of_ge (neg_nonpos.mpr (mul_nonneg hε.le (pureEvenPenalty_nonneg L z)))) hPos
  have hQnz:saEval Q z≠0∧saEval b.cutPolynomial (coordinateProjection A.e z)≠0:=by
    unfold P at hPnz
    rw [A.barrierWall_eval,mul_ne_zero_iff] at hPnz
    exact hPnz
  let y:=coordinateProjection A.e z
  have hyClosure:y∈closure C:=A.graph_closure_projection hCsub hz.2
  have hyU:y∈A.U:=by
    by_contra h
    have h1:y∈closure A.U:=closure_mono hCsub hyClosure
    have h2:y∈closure b.denotation:=Eq.mpr (congrArg (fun T:Set (Ambient A.m)=>y∈closure T) hb) h1
    have h3:y∉b.denotation:=fun hh=>h (hb ▸ hh)
    exact hQnz.2 (b.cutPolynomial_closure_frontier y h2 h3)
  have hzEq:A.f y=z:=A.graph_closure_of_internal hCsub hz.2 hyU
  have hyWall:y∈U:=⟨hyU,hzEq.symm ▸ hQnz.1⟩
  have hyC:y∈C:=actualClosureComponent_mem hxU hyWall hyClosure
  let f:Ambient A.m→ℝ:=fun y=>F (A.f y)
  have hLocal:IsLocalMax (fun w=>f w-innerSL ℝ ell w) y:=by
    have hCO:IsOpen C:=hUOpen.connectedComponentIn
    have hACont:ContinuousAt A.f y:=(A.continuousOn _ hyU).continuousAt (A.openU.mem_nhds hyU)
    have hN:∀ᶠw in 𝓝 y,A.f w∈criticalOpenBox n R:=
      hACont.tendsto.eventually ((criticalOpenBox_open n R).mem_nhds (hzEq.symm ▸ hzOpen))
    filter_upwards [hN,hCO.mem_nhds hyC] with w hw hwC
    have hwK:A.f w∈K:=⟨criticalOpenBox_subset n R hw,subset_closure ⟨w,hwC,rfl⟩⟩
    have H:=hMax hwK
    change Φ (A.f w)≤Φ z at H
    unfold Φ at H
    rw [A.inverse_coordinates w (hCsub hwC),←hzEq,A.inverse_coordinates y hyU] at H
    exact H
  have hf:AnalyticAt ℝ f y:=
    (analytic_saEval_of_coord A.f y (A.analytic_coordinates y hyU) _)
  exact ⟨y,hyC,actual_gradient_of_linearPerturb_max f ell y hf hLocal⟩

end
end R604
