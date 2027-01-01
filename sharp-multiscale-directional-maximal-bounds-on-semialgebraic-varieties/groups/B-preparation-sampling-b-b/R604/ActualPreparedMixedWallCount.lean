module
public import R604.ActualPreparedMixedDegreeProduct

@[expose] public section
namespace R604
open Set Filter MvPolynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def preparedMixedWallBudget (n B L m:ℕ):ℕ:=
  (2*L+2+n*cadFrameDegreeStep n B+1)^m*(cadFrameDegreeStep n B+1)^(n+1)

theorem actual_prepared_mixed_wall_finite_subset_bound {n B L:ℕ}{S:Set (Ambient n)}
    (A:CADTriangularChart S B)(b:SAExpr A.chart.m)(hb:b.denotation=A.chart.U)
    (Q:MvPolynomial (Fin n) ℝ)(hP:(A.chart.barrierWall b Q).totalDegree≤L)
    (T:Set (actualTopologicalComponents {y∈A.chart.U|saEval Q (A.chart.f y)≠0}))[Fintype T]:
    Fintype.card T≤preparedMixedWallBudget n B L A.chart.m:=by
  obtain ⟨ε,hε,ell,g,hInject,hG⟩:=actual_prepared_wall_morse_roster A.chart b hb Q hP T
  let C:=penalizedWallPolynomial (A.chart.barrierWall b Q) L ε
  let P:=cadMixedCriticalSystem A.chart.e A.eqn C ell
  have hC:=penalizedWallPolynomial_degree _ hP ε
  let d:=cadMixedCriticalDegree A.chart.e B (2*L+2)
  have hCount:=actual_mixed_regular_polynomial_roots P d (cadMixedCriticalSystem_degree A.chart.e A.eqn A.degree_bound C hC ell)
  have hRoot:∀x:T,A.liftPoint (g x)∈actualRegularPolynomialRoots P:=by
    intro x
    obtain ⟨hx,hGrad,E,hE⟩:=hG x
    exact A.mixedCritical_regular_root C ell (g x) hx hGrad E hE
  let f:T→actualRegularPolynomialRoots P:=fun x=>⟨A.liftPoint (g x),hRoot x⟩
  have hf:Function.Injective f:=by
    intro x x' he
    apply hInject
    have H:=congrArg (fun z:actualRegularPolynomialRoots P=>coordinateProjection (A.chart.e.trans Fin.castSuccEmb) z.val) he
    change coordinateProjection (A.chart.e.trans Fin.castSuccEmb) (A.liftPoint (g x))=
        coordinateProjection (A.chart.e.trans Fin.castSuccEmb) (A.liftPoint (g x')) at H
    rw [A.liftPoint_free _ (hG x).1,A.liftPoint_free _ (hG x').1] at H
    exact H
  haveI:Finite (actualRegularPolynomialRoots P):=hCount.1
  have HC:Nat.card T≤Nat.card (actualRegularPolynomialRoots P):=Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card] at HC
  exact HC.trans (hCount.2.trans (cadMixedCriticalDegree_product_le A.chart.e B (2*L+2)))

/-- Actual prepared chart complement bound, with exactly the free-coordinate
exponent, using no external mixed-degree component estimate. -/
theorem actual_prepared_mixed_wall_bound {n B L:ℕ}{S:Set (Ambient n)}
    (A:CADTriangularChart S B)(b:SAExpr A.chart.m)(hb:b.denotation=A.chart.U)
    (Q:MvPolynomial (Fin n) ℝ)(hP:(A.chart.barrierWall b Q).totalDegree≤L):
    Finite (actualTopologicalComponents {x∈S|saEval Q x≠0})∧
    Nat.card (actualTopologicalComponents {x∈S|saEval Q x≠0})≤preparedMixedWallBudget n B L A.chart.m:=by
  let U:={y∈A.chart.U|saEval Q (A.chart.f y)≠0}
  let K:=actualTopologicalComponents U
  let M:=preparedMixedWallBudget n B L A.chart.m
  have hFin:(Set.univ:Set K).Finite:=by
    by_contra h
    have hInf:(Set.univ:Set K).Infinite:=h
    obtain ⟨T,_,hT,hC⟩:=hInf.exists_subset_ncard_eq (M+1)
    letI:Fintype T:=hT.fintype
    have H:=actual_prepared_mixed_wall_finite_subset_bound A b hb Q hP T
    rw [←Nat.card_eq_fintype_card] at H
    change T.ncard≤M at H
    omega
  haveI:Finite (Set.univ:Set K):=hFin.to_subtype
  haveI:Finite K:=Finite.of_injective (fun x:K=>(⟨x,Set.mem_univ x⟩:(Set.univ:Set K)))
    (fun _ _ h=>congrArg Subtype.val h)
  letI:Fintype K:=Fintype.ofFinite K
  letI:Fintype (Set.univ:Set K):=hFin.fintype
  have H:=actual_prepared_mixed_wall_finite_subset_bound A b hb Q hP (Set.univ:Set K)
  have hK:Nat.card K≤M:=by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_congr (Equiv.Set.univ K)).symm.le.trans H
  have Himg:=actual_continuousOn_image_components_le A.chart.f U
    (A.chart.continuousOn.mono (fun _ h=>h.1)) (inferInstance:Finite K)
  rw [A.chart.wall_projection_image Q] at Himg
  exact ⟨Himg.1,Himg.2.trans hK⟩
end
end R604
