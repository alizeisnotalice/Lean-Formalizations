module
public import R604.ActualCADFreeChart
public import R604.ActualCADStackOpenSector

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def appendLastCoordinate {m n:ℕ}(e:Fin m↪Fin n):Fin (m+1)↪Fin (n+1):=
  ⟨Fin.lastCases (Fin.last n) (fun i=>(e i).castSucc),by
    intro i j h
    induction i using Fin.lastCases with
    | last=>
      induction j using Fin.lastCases with
      | last=>rfl
      | cast j=>
        have H:=congrArg Fin.val h
        simp at H
        omega
    | cast i=>
      induction j using Fin.lastCases with
      | last=>
        have H:=congrArg Fin.val h
        simp at H
        omega
      | cast j=>
        have H:e i=e j:=Fin.ext (by simpa using congrArg Fin.val h)
        rw [e.injective H]⟩

theorem appendLastCoordinate_last {m n:ℕ}(e:Fin m↪Fin n):
    appendLastCoordinate e (Fin.last m)=Fin.last n:=by simp [appendLastCoordinate]

theorem appendLastCoordinate_cast {m n:ℕ}(e:Fin m↪Fin n)(i:Fin m):
    appendLastCoordinate e i.castSucc=(e i).castSucc:=by simp [appendLastCoordinate]

theorem concatAmbient_cast {n:ℕ}(y:Ambient n)(t:ℝ)(i:Fin n):
    concatAmbient y (scalarPoint t) i.castSucc=y i:=by
  simp [concatAmbient,show i.castSucc=Fin.castAdd 1 i from rfl]

theorem concatAmbient_last {n:ℕ}(y:Ambient n)(t:ℝ):
    concatAmbient y (scalarPoint t) (Fin.last n)=t:=by
  simp [concatAmbient,scalarPoint,show Fin.last n=Fin.natAdd n (0:Fin 1) from rfl]

theorem parameterBase_concat {n:ℕ}(y:Ambient n)(t:ℝ):
    parameterBase (concatAmbient y (scalarPoint t))=y:=by
  ext i
  exact concatAmbient_cast y t i

/-- Root lift of an actual open free-coordinate chart: retain the same
free coordinates and adjoin the genuine analytic ranked root section. -/
def actual_cad_root_chart_lift {n s D N:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (C:Set (Ambient n))(hC:∀x∈C,∀y∈C,CADSameProjectionZeroPattern (D:=D) F x y)
    (hN:∀x:C,(cadRealRootUnion (D:=D) F x.val).card=N)(hConn:IsPreconnected C)
    (A:CADFreeChart C)(k:ℕ)(hk:k<N):
    CADFreeChart (cadStackSet (D:=D) F C k true) where
  m:=A.m
  e:=A.e.trans (Fin.castSuccEmb)
  U:=A.U
  openU:=A.openU
  nonemptyU:=A.nonemptyU
  f:=fun y=>concatAmbient (A.f y) (scalarPoint (cadRankedSection (D:=D) F k (A.f y)))
  range_eq:=by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      apply Set.mem_iUnion.mpr
      let y:C:=⟨A.f x,A.mapsTo hx⟩
      refine ⟨y,cadRankedSection (D:=D) F k y.val,?_,rfl⟩
      exact (cadFiberStackSet_root (by rw [hN y];exact hk) _).mpr rfl
    · intro hz
      obtain ⟨y,t,ht,rfl⟩:=Set.mem_iUnion.mp hz
      have hT:t=cadRankedSection (D:=D) F k y.val:=
        (cadFiberStackSet_root (by rw [hN y];exact hk) t).mp ht
      have hy:y.val∈A.f '' A.U:=Eq.mpr (congrArg (fun S:Set (Ambient n)=>y.val∈S) A.range_eq) y.property
      obtain ⟨x,hx,he⟩:=hy
      exact ⟨x,hx,by dsimp only;rw [he,hT]⟩
  inverse_coordinates:=by
    intro x hx
    ext i
    change concatAmbient (A.f x) (scalarPoint (cadRankedSection (D:=D) F k (A.f x))) (A.e i).castSucc=x i
    rw [concatAmbient_cast]
    exact congrArg (fun z:Ambient A.m=>z i) (A.inverse_coordinates x hx)
  analytic_coordinates:=by
    intro x hx j
    induction j using Fin.lastCases with
    | cast i=>
      simp_rw [concatAmbient_cast]
      exact A.analytic_coordinates x hx i
    | last=>
      simp_rw [concatAmbient_last]
      exact actual_cad_ranked_root_analytic_chart F hF C hC hConn k
        (fun y=>by rw [hN y];exact hk) A.U A.openU A.f A.mapsTo A.continuousOn x hx
        (A.analytic_coordinates x hx)

/-- Open-sector lift adds one new free coordinate, preserving the original
ordered base coordinates and every actual vertical sector (including
unbounded sectors). -/
def actual_cad_sector_chart_lift {n s D N:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (C:Set (Ambient n))(hC:∀x∈C,∀y∈C,CADSameProjectionZeroPattern (D:=D) F x y)
    (hN:∀x:C,(cadRealRootUnion (D:=D) F x.val).card=N)
    (A:CADFreeChart C)(k:ℕ)(hk:k≤N):
    CADFreeChart (cadStackSet (D:=D) F C k false) where
  m:=A.m+1
  e:=appendLastCoordinate A.e
  U:={w|parameterBase w∈A.U∧w (Fin.last A.m)∈
    cadFiberStackSet (cadRealRootUnion (D:=D) F (A.f (parameterBase w))) k false}
  openU:=by
    let S: Set (Ambient A.m×ℝ):={z|z.1∈A.U∧z.2∈
      cadFiberStackSet (cadRealRootUnion (D:=D) F (A.f z.1)) k false}
    have hS:IsOpen S:=actual_cad_sector_open_product F hF C hC hN A.U A.openU A.f A.mapsTo A.continuousOn k hk
    have hB:Continuous (parameterBase (n:=A.m)):=continuous_iff_continuousAt.mpr
      (fun x=>(parameterBase_analytic x).continuousAt)
    exact hS.preimage (hB.prodMk (ambientCoordCLM (Fin.last A.m)).continuous)
  nonemptyU:=by
    obtain ⟨x,hx⟩:=A.nonemptyU
    let y:C:=⟨A.f x,A.mapsTo hx⟩
    let T:=cadRealRootUnion (D:=D) F y.val
    let t:=cadFiberStackSample T k false
    refine ⟨concatAmbient x (scalarPoint t),?_⟩
    change parameterBase (concatAmbient x (scalarPoint t))∈A.U∧
      concatAmbient x (scalarPoint t) (Fin.last A.m)∈cadFiberStackSet
        (cadRealRootUnion (D:=D) F (A.f (parameterBase (concatAmbient x (scalarPoint t))))) k false
    rw [parameterBase_concat,concatAmbient_last]
    refine ⟨hx,?_⟩
    exact cadFiberStackSet_sample_mem T k false ⟨by rw [show T.card=N from hN y];exact hk,by simp⟩
  f:=fun w=>concatAmbient (A.f (parameterBase w)) (scalarPoint (w (Fin.last A.m)))
  range_eq:=by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      apply Set.mem_iUnion.mpr
      let y:C:=⟨A.f (parameterBase w),A.mapsTo hw.1⟩
      exact ⟨y,w (Fin.last A.m),hw.2,rfl⟩
    · intro hz
      obtain ⟨y,t,ht,rfl⟩:=Set.mem_iUnion.mp hz
      have hy:y.val∈A.f '' A.U:=Eq.mpr (congrArg (fun S:Set (Ambient n)=>y.val∈S) A.range_eq) y.property
      obtain ⟨x,hx,he⟩:=hy
      refine ⟨concatAmbient x (scalarPoint t),?_,?_⟩
      · change parameterBase (concatAmbient x (scalarPoint t))∈A.U∧
          concatAmbient x (scalarPoint t) (Fin.last A.m)∈cadFiberStackSet
            (cadRealRootUnion (D:=D) F (A.f (parameterBase (concatAmbient x (scalarPoint t))))) k false
        rw [parameterBase_concat,concatAmbient_last,he]
        exact ⟨hx,ht⟩
      · dsimp only
        rw [parameterBase_concat,concatAmbient_last,he]
  inverse_coordinates:=by
    intro w hw
    ext i
    induction i using Fin.lastCases with
    | last=>
      change concatAmbient (A.f (parameterBase w)) (scalarPoint (w (Fin.last A.m)))
        (appendLastCoordinate A.e (Fin.last A.m))=w (Fin.last A.m)
      rw [appendLastCoordinate_last,concatAmbient_last]
    | cast i=>
      change concatAmbient (A.f (parameterBase w)) (scalarPoint (w (Fin.last A.m)))
        (appendLastCoordinate A.e i.castSucc)=w i.castSucc
      rw [appendLastCoordinate_cast,concatAmbient_cast]
      exact congrArg (fun z:Ambient A.m=>z i) (A.inverse_coordinates _ hw.1)
  analytic_coordinates:=by
    intro w hw j
    induction j using Fin.lastCases with
    | last=>
      simp_rw [concatAmbient_last]
      exact ambientCoordinate_analytic (Fin.last A.m) w
    | cast i=>
      simp_rw [concatAmbient_cast]
      exact (A.analytic_coordinates (parameterBase w) hw.1 i).comp (parameterBase_analytic w)

end
end R604
