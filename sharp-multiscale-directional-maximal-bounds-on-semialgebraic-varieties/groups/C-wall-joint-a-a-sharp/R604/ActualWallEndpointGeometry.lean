module
public import R604.ActualWallGraphOrthogonality
public import R604.ActualFiberSturmExistence

@[expose] public section
namespace R604
open Set
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def maximalWallInterval (S:Set ℝ)(a c:ℝ):Prop:=
  a<c∧Ioo a c⊆S∧a∉S∧c∉S

theorem maximalWallInterval_component {S:Set ℝ}{a c t:ℝ}
    (h:maximalWallInterval S a c)(ht:t∈Ioo a c):connectedComponentIn S t=Ioo a c:=by
  have H:=isPreconnected_Ioo.subset_connectedComponentIn ht h.2.1
  apply Subset.antisymm _ H
  intro v hv
  have hVC:=(isPreconnected_connectedComponentIn (x:=t) (F:=S)).ordConnected
  have hVs:=connectedComponentIn_subset S t hv
  have htC:=mem_connectedComponentIn (h.2.1 ht)
  refine ⟨?_,?_⟩
  · by_contra! hV
    exact h.2.2.1 (connectedComponentIn_subset _ _ (hVC.out hv htC ⟨hV,ht.1.le⟩))
  · by_contra! hV
    exact h.2.2.2 (connectedComponentIn_subset _ _ (hVC.out htC hv ⟨ht.2.le,hV⟩))

theorem maximalWallInterval_exists {S:Set ℝ}{a c t:ℝ}
    (hOpen:IsOpen S)(hS:S⊆Ioo a c)(ht:t∈S):
    ∃l r,maximalWallInterval S l r∧t∈Ioo l r∧a≤l∧r≤c:=by
  obtain ⟨l,r,hl,hr,hlt,htr,hEq,hlN,hrN,hLC,hRC⟩:=
    actual_bounded_open_component_interval S hOpen hS ht
  refine ⟨l,r,⟨hlt.trans htr,?_,hlN,hrN⟩,⟨hlt,htr⟩,hl,hr⟩
  rw [←hEq]
  exact connectedComponentIn_subset _ _

def wallIntervalPairs (S:Set ℝ):Set (Ambient 2):=
  {w|maximalWallInterval S (w 0) (w 1)}

theorem actual_wall_fiber_intervals_finite (b:SAExpr 1):
    Set.Finite (wallIntervalPairs b.scalarSet):=by
  let T:=wallIntervalPairs b.scalarSet
  let mid:T→ℝ:=fun w=>(w.val 0+w.val 1)/2
  have hMid:∀w:T,mid w∈Ioo (w.val 0) (w.val 1):=by
    intro w
    have H:=w.property.1
    exact ⟨by dsimp [mid];linarith,by dsimp [mid];linarith⟩
  let f:T→actualRealComponents b.scalarSet:=fun w=>
    ⟨connectedComponentIn b.scalarSet (mid w),mid w,w.property.2.1 (hMid w),rfl⟩
  have hf:Function.Injective f:=by
    intro u v huv
    have hEq:connectedComponentIn b.scalarSet (mid u)=connectedComponentIn b.scalarSet (mid v):=
      congrArg Subtype.val huv
    rw [maximalWallInterval_component u.property (hMid u),maximalWallInterval_component v.property (hMid v)] at hEq
    have huc:=u.property.1
    have hvc:=v.property.1
    have hClose:=congrArg closure hEq
    rw [closure_Ioo huc.ne,closure_Ioo hvc.ne] at hClose
    have h0:u.val 0=v.val 0:=by
      have H1:u.val 0∈Icc (v.val 0) (v.val 1):=hClose▸⟨le_rfl,huc.le⟩
      have H2:v.val 0∈Icc (u.val 0) (u.val 1):=hClose.symm▸⟨le_rfl,hvc.le⟩
      exact le_antisymm H2.1 H1.1
    have h1:u.val 1=v.val 1:=by
      have H1:u.val 1∈Icc (v.val 0) (v.val 1):=hClose▸⟨huc.le,le_rfl⟩
      have H2:v.val 1∈Icc (u.val 0) (u.val 1):=hClose.symm▸⟨hvc.le,le_rfl⟩
      exact le_antisymm H1.2 H2.2
    apply Subtype.ext
    ext i
    fin_cases i <;> assumption
  letI:Finite (actualRealComponents b.scalarSet):=(actual_univariate_component_bound b).1
  haveI:Finite T:=Finite.of_injective f hf
  exact Set.toFinite T

theorem actual_wall_parameter_intervals_finite {m:ℕ}(A:SAExpr (m+1))(y:Ambient m):
    Set.Finite (wallIntervalPairs {t|A.holds (concatAmbient y (scalarPoint t))}):=by
  have he:(trueFiberExpr A y).scalarSet={t|A.holds (concatAmbient y (scalarPoint t))}:=by
    ext t
    exact trueFiberExpr_evaluation A y t
  rw [←he]
  exact actual_wall_fiber_intervals_finite _

end
end R604
