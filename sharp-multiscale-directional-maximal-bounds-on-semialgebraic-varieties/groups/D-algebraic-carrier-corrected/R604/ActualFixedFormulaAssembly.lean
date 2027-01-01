module
public import R604.ActualUniversalAffineQE
public import R604.ActualParameterizedCutBranches

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem SAExpr.andList_size_bound {n D:ℕ}(F:List (SAExpr n))(hF:∀a∈F,a.size≤D):
    (SAExpr.andList F).size≤1+F.length*(D+1):=by
  induction F with
  | nil=>simp [SAExpr.andList,SAExpr.size]
  | cons a as ih=>
    simp only [SAExpr.andList,SAExpr.size,List.length_cons,Nat.add_mul]
    have H:=ih (fun b hb=>hF b (List.mem_cons_of_mem _ hb))
    have ha:=hF a (List.mem_cons_self ..)
    omega

theorem SAExpr.andList_degree_bound {n D:ℕ}(F:List (SAExpr n))(hF:∀a∈F,a.degree≤D):
    (SAExpr.andList F).degree≤D:=by
  induction F with
  | nil=>simp [SAExpr.andList,SAExpr.degree]
  | cons a as ih=>
    simp only [SAExpr.andList,SAExpr.degree,max_le_iff]
    exact ⟨hF a (List.mem_cons_self ..),ih (fun b hb=>hF b (List.mem_cons_of_mem _ hb))⟩

def SAExpr.fixedAll {n:ℕ}{ι:Type*}[Fintype ι](F:ι→SAExpr n):SAExpr n:=
  SAExpr.andList (Finset.univ.toList.map F)

theorem SAExpr.fixedAll_exact {n:ℕ}{ι:Type*}[Fintype ι](F:ι→SAExpr n)(x:Ambient n):
    (SAExpr.fixedAll F).holds x↔∀i,F i |>.holds x:=by
  simp [SAExpr.fixedAll,SAExpr.andList_exact]

theorem SAExpr.fixedAll_bound {n D:ℕ}{ι:Type*}[Fintype ι](F:ι→SAExpr n)
    (hF:∀i,(F i).size≤D∧(F i).degree≤D):
    (SAExpr.fixedAll F).size≤1+Fintype.card ι*(D+1)∧(SAExpr.fixedAll F).degree≤D:=by
  constructor
  · unfold SAExpr.fixedAll
    have H:=SAExpr.andList_size_bound (Finset.univ.toList.map F) (D:=D) (by
      intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha;exact (hF i).1)
    simpa using H
  · apply SAExpr.andList_degree_bound
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    exact (hF i).2

def namedCoordinate {m:ℕ}{ι:Type*}[Fintype ι](i:ι):MvPolynomial (Fin (m+Fintype.card ι)) ℝ:=
  MvPolynomial.X (Fin.natAdd m ((Fintype.equivFin ι) i))

def namedPoint {ι:Type*}[Fintype ι](v:ι→ℝ):Ambient (Fintype.card ι):=
  WithLp.toLp 2 (fun k=>v ((Fintype.equivFin ι).symm k))

def namedRead {ι:Type*}[Fintype ι](v:Ambient (Fintype.card ι))(i:ι):ℝ:=
  v ((Fintype.equivFin ι) i)

theorem namedPoint_read {ι:Type*}[Fintype ι](v:Ambient (Fintype.card ι)):namedPoint (namedRead v)=v:=by
  ext i
  simp [namedPoint,namedRead]

theorem namedRead_point {ι:Type*}[Fintype ι](v:ι→ℝ)(i:ι):namedRead (namedPoint v) i=v i:=by
  simp [namedRead,namedPoint]

theorem namedCoordinate_degree {m:ℕ}{ι:Type*}[Fintype ι](i:ι):
    (namedCoordinate (m:=m) i).totalDegree≤1:=by simp [namedCoordinate]

theorem namedCoordinate_eval {m:ℕ}{ι:Type*}[Fintype ι](y:Ambient m)(v:ι→ℝ)(i:ι):
    saEval (namedCoordinate (m:=m) i) (concatAmbient y (namedPoint v))=v i:=by
  simp [namedCoordinate,saEval,concatAmbient,namedPoint]

end
end R604
