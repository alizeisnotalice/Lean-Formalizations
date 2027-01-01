module
public import R604.HelperParamJointCut
public import R604.HelperParamPreparedCell
public import R604.HelperParamCutCarrier

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def paramLabelBase {m:ℕ}(z:Ambient (m+1)):Ambient m:=wallPrefix z
def paramLabelLast {m:ℕ}(z:Ambient (m+1)):ℝ:=z (Fin.natAdd m (0:Fin 1))

theorem paramLabelTuple {m:ℕ}(z:Ambient (m+1)):cadTuplePoint (paramLabelBase z) ![paramLabelLast z]=z:=by
  ext i
  induction i using Fin.addCases with
  | left i=>simp [cadTuplePoint_base,paramLabelBase,wallPrefix]
  | right i=>fin_cases i;rw [cadTuplePoint_suffix];rfl

def paramJointRootBudget (m n s D:ℕ):ℕ:=
  (cadFiniteFiberGraphBudgetPoly m).eval (paramJointTreeWidth m n s D)

structure ParamJointRoster {m n s D:ℕ}{S:Set (Ambient (m+1))}{V:Ambient (m+1)→Fin s→Ambient n}{R:ℝ}
    (T:ParamJointTree m n s D S V R) where
  roots:Finset (SAExpr (m+1))
  count_le:roots.card≤paramJointRootBudget m n s D
  graph:∀A∈roots,lastCoordinateGraph A.denotation
  size_le:∀A∈roots,A.size≤paramJointRootBudget m n s D
  degree_le:∀A∈roots,A.degree≤paramJointRootBudget m n s D
  cover:∀y t,t∈T.cut.cuts y→∃A∈roots,A.holds (cadTuplePoint y ![t])

theorem actual_param_joint_roster {m n s D:ℕ}{S:Set (Ambient (m+1))}{V:Ambient (m+1)→Fin s→Ambient n}{R:ℝ}
    (T:ParamJointTree m n s D S V R):Nonempty (ParamJointRoster T):=by
  obtain ⟨L,hL,hProps,hCover⟩:=actual_quantitative_finite_fiber_root_graphs T.cut.expr T.cut.size_le T.cut.degree_le
  refine ⟨⟨L,hL,fun A hA=>(hProps A hA).1,fun A hA=>(hProps A hA).2.2.1,fun A hA=>(hProps A hA).2.2.2,?_⟩⟩
  intro y t ht
  have hFinite:Set.Finite {u:ℝ|T.cut.expr.holds (concatAmbient y (scalarPoint u))}:=by
    apply (T.cut.cuts y).finite_toSet.subset
    intro u hu
    change T.cut.expr.holds (concatAmbient y (scalarPoint u)) at hu
    rw [←paramTuple_one] at hu
    exact (T.cut.exact_at y u).mp hu
  have hT:T.cut.expr.holds (concatAmbient y (scalarPoint t)):=by
    rw [←paramTuple_one]
    exact (T.cut.exact_at y t).mpr ht
  obtain ⟨A,hA,hAt⟩:=hCover y hFinite t hT
  exact ⟨A,hA,by rw [paramTuple_one];exact hAt⟩

def paramLabelRadius {m:ℕ}(E:Finset (Ambient (m+1))):ℝ:=1+∑z∈E,|paramLabelLast z|

theorem paramLabelRadius_bound {m:ℕ}(E:Finset (Ambient (m+1)))(z:Ambient (m+1))(hz:z∈E):
    paramLabelLast z∈Ioo (-paramLabelRadius E) (paramLabelRadius E):=by
  have h:|paramLabelLast z|≤∑v∈E,|paramLabelLast v|:=
    Finset.single_le_sum (f:=fun v=>|paramLabelLast v|) (fun v hv=>abs_nonneg _) hz
  unfold paramLabelRadius
  exact ⟨by linarith [neg_abs_le (paramLabelLast z)],by linarith [le_abs_self (paramLabelLast z)]⟩

theorem paramJointRoster_interval {m n s D:ℕ}{S:Set (Ambient (m+1))}{V:Ambient (m+1)→Fin s→Ambient n}{R:ℝ}
    (T:ParamJointTree m n s D S V R)(L:ParamJointRoster T)(z:Ambient (m+1))(hz:z∈S)
    (ht:paramLabelLast z∈Ioo (-R) R)(hNo:z∉T.cut.expr.denotation):
    ∃A∈L.roots,∃B∈L.roots,∃a c,
      A.holds (cadTuplePoint (paramLabelBase z) ![a])∧
      B.holds (cadTuplePoint (paramLabelBase z) ![c])∧paramLabelLast z∈Ioo a c∧
      ∀i,∃U∈T.leaves i,Ioo a c⊆paramFiber U.P.S (paramLabelBase z):=by
  let y:=paramLabelBase z
  let t:=paramLabelLast z
  have he:cadTuplePoint y ![t]=z:=paramLabelTuple z
  have htNo:t∉T.cut.cuts y:=by
    intro hh
    apply hNo
    rw [←he]
    exact (T.cut.exact_at y t).mpr hh
  obtain ⟨a,ha,c,hc,hac,hcut⟩:=paramCut_adjacent_interval (T.cut.cuts y) (T.left_cut y) (T.right_cut y) ht.1 ht.2 htNo
  obtain ⟨A,hA,hAa⟩:=L.cover y a ha
  obtain ⟨B,hB,hBc⟩:=L.cover y c hc
  have hts:t∈paramFiber S y:=by change cadTuplePoint y ![t]∈S;rw [he];exact hz
  exact ⟨A,hA,B,hB,a,c,hAa,hBc,hac,T.cover y a c t hac hts hcut⟩

end
end R604
