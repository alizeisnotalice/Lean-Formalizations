module
public import R604.ActualCADSemialgebraicPartition

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def cadPrefixBefore {n:ℕ}(j:Fin n)(x:Ambient n):Ambient j.val:=
  WithLp.toLp 2 (fun i=>x ⟨i.val,i.isLt.trans j.isLt⟩)

theorem cadPrefixBefore_castSucc {n:ℕ}(j:Fin n)(x:Ambient (n+1)):
    cadPrefixBefore j.castSucc x=cadPrefixBefore j (parameterBase x):=by
  ext i
  rfl

theorem cadPrefixBefore_last {n:ℕ}(x:Ambient (n+1)):
    cadPrefixBefore (Fin.last n) x=parameterBase x:=by
  ext i
  rfl

def cadEquationFiber {n:ℕ}(j:Fin n)(p:MvPolynomial (Fin (j.val+1)) ℝ)(x:Ambient n):ℝ[X]:=
  parameterPolynomialSpecialize (splitLastPolynomial p) (cadPrefixBefore j x)

def cadEquationSimpleAt {n:ℕ}(j:Fin n)(p:MvPolynomial (Fin (j.val+1)) ℝ)(x:Ambient n):Prop:=
  (cadEquationFiber j p x).eval (x j)=0 ∧ (cadEquationFiber j p x).derivative.eval (x j)≠0

theorem cadEquationSimpleAt_castSucc {n:ℕ}(j:Fin n)(p:MvPolynomial (Fin (j.val+1)) ℝ)
    (x:Ambient (n+1)):
    cadEquationSimpleAt j.castSucc p x↔cadEquationSimpleAt j p (parameterBase x):=by
  unfold cadEquationSimpleAt cadEquationFiber
  rw [cadPrefixBefore_castSucc]
  rfl

theorem cadDerivativeAtomPolynomial_specialize {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (i:CADDerivativeIndex s D)(x:Ambient n):
    parameterPolynomialSpecialize (splitLastPolynomial (cadDerivativeAtomPolynomial F i)) x=
      cadSpecializedRealPolynomial F i x:=by
  apply Polynomial.funext
  intro t
  rw [splitLastPolynomial_eval,cadDerivativeAtomPolynomial_eval F hF]

theorem cadStackSet_base {n s D:ℕ}(F:Fin s→MvPolynomial (Fin (n+1)) ℝ)
    (C:Set (Ambient n))(k:ℕ)(b:Bool){z:Ambient (n+1)}(hz:z∈cadStackSet (D:=D) F C k b):
    parameterBase z∈C∧z (Fin.last n)∈
      cadFiberStackSet (cadRealRootUnion (D:=D) F (parameterBase z)) k b:=by
  obtain ⟨u,t,ht,he⟩:=Set.mem_iUnion.mp hz
  rw [←he,parameterBase_concat,concatAmbient_last]
  exact ⟨u.property,ht⟩

/-- Triangular algebraic preparation carries an actual bounded-degree
non-nullifying simple dependent equation at every nonfree coordinate,
depending only on that coordinate and its predecessors. -/
structure CADTriangularChart {n:ℕ}(S:Set (Ambient n))(B:ℕ) where
  chart:CADFreeChart S
  eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ
  degree_bound:∀j,(eqn j).totalDegree≤B
  simple_owned:∀j,j∉Set.range chart.e→∀x∈S,cadEquationSimpleAt j (eqn j) x

def CADTriangularChart.weaken {n B B':ℕ}{S:Set (Ambient n)}
    (A:CADTriangularChart S B)(h:B≤B'):CADTriangularChart S B' where
  chart:=A.chart
  eqn:=A.eqn
  degree_bound:=fun j=>(A.degree_bound j).trans h
  simple_owned:=A.simple_owned

/-- Lift the triangular equation roster by adding the actual derivative
equation at the new dependent root coordinate. -/
def actual_cad_triangular_root_lift {n s D N B:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (C:Set (Ambient n))(hC:∀x∈C,∀y∈C,CADSameProjectionZeroPattern (D:=D) F x y)
    (hN:∀x:C,(cadRealRootUnion (D:=D) F x.val).card=N)(hConn:IsPreconnected C)
    (A:CADTriangularChart C B)(k:ℕ)(hk:k<N):
    CADTriangularChart (cadStackSet (D:=D) F C k true) (max B (2*D)):=by
  let rootChart:=actual_cad_root_chart_lift F hF C hC hN hConn A.chart k hk
  have hNon:C.Nonempty:=by
    obtain ⟨x,hx⟩:=A.chart.nonemptyU
    exact ⟨A.chart.f x,A.chart.mapsTo hx⟩
  have hK:∀x:C,k<(cadRealRootUnion (D:=D) F x.val).card:=fun y=>by rw [hN y];exact hk
  let i:=Classical.choose (actual_cad_simple_root_equation F hF C hC hConn hNon k hK)
  have hi:∀x:C,_:= (Classical.choose_spec (actual_cad_simple_root_equation F hF C hC hConn hNon k hK)).2
  let Q:=cadDerivativeAtomPolynomial F i
  let R:(j:Fin (n+1))→MvPolynomial (Fin (j.val+1)) ℝ:=
    Fin.lastCases Q A.eqn
  refine {chart:=rootChart,eqn:=R,degree_bound:=?_,simple_owned:=?_}
  · intro j
    induction j using Fin.lastCases with
    | last=>
      simp [R]
      exact Or.inr (cadDerivativeAtomPolynomial_degree F hF i)
    | cast j=>
      simp [R]
      exact Or.inl (A.degree_bound j)
  · intro j hj z hz
    have H:=cadStackSet_base F C k true hz
    induction j using Fin.lastCases with
    | cast j=>
      have hj':j∉Set.range A.chart.e:=by
        rintro ⟨q,hq⟩
        apply hj
        exact ⟨q,congrArg Fin.castSucc hq⟩
      simp only [R,Fin.lastCases_castSucc]
      exact (cadEquationSimpleAt_castSucc j (A.eqn j) z).mpr (A.simple_owned j hj' _ H.1)
    | last=>
      have hzRoot:z (Fin.last n)=cadRankedSection (D:=D) F k (parameterBase z):=
        (cadFiberStackSet_root (hK ⟨parameterBase z,H.1⟩) _).mp H.2
      simp only [R,Fin.lastCases_last,cadEquationSimpleAt,cadEquationFiber,cadPrefixBefore_last]
      rw [cadDerivativeAtomPolynomial_specialize F hF i,hzRoot]
      exact hi ⟨parameterBase z,H.1⟩

def actual_cad_triangular_sector_lift {n s D N B:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (C:Set (Ambient n))(hC:∀x∈C,∀y∈C,CADSameProjectionZeroPattern (D:=D) F x y)
    (hN:∀x:C,(cadRealRootUnion (D:=D) F x.val).card=N)
    (A:CADTriangularChart C B)(k:ℕ)(hk:k≤N):
    CADTriangularChart (cadStackSet (D:=D) F C k false) (max B (2*D)):=by
  let sectorChart:=actual_cad_sector_chart_lift F hF C hC hN A.chart k hk
  let R:(j:Fin (n+1))→MvPolynomial (Fin (j.val+1)) ℝ:=Fin.lastCases 0 A.eqn
  refine {chart:=sectorChart,eqn:=R,degree_bound:=?_,simple_owned:=?_}
  · intro j
    induction j using Fin.lastCases with
    | last=>simp [R]
    | cast j=>
      simp [R]
      exact Or.inl (A.degree_bound j)
  · intro j hj z hz
    have H:=cadStackSet_base F C k false hz
    induction j using Fin.lastCases with
    | cast j=>
      have hj':j∉Set.range A.chart.e:=by
        rintro ⟨q,hq⟩
        apply hj
        exact ⟨q.castSucc,(appendLastCoordinate_cast A.chart.e q).trans (congrArg Fin.castSucc hq)⟩
      simp only [R,Fin.lastCases_castSucc]
      exact (cadEquationSimpleAt_castSucc j (A.eqn j) z).mpr (A.simple_owned j hj' _ H.1)
    | last=>
      exact False.elim (hj ⟨Fin.last A.chart.m,appendLastCoordinate_last A.chart.e⟩)

end
end R604
