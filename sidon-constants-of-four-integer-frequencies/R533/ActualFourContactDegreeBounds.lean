module
public import R533.ActualContactClearSyntaxDegree
public import R533.ActualContactFourExpression
public import R533.ActualContactFaces

@[expose] public section
namespace R533.Actual
open Finset
open scoped BigOperators
noncomputable section
namespace ContactExpr

variable {F R U:Type*}[Field F]

theorem syntaxDegree_natPower (r:R→ℕ)(u v:U→ℕ)(p:ContactExpr F R U)(n:ℕ):
    syntaxDegree r u v (natPower p n)=n*syntaxDegree r u v p:=by
  induction n with
  | zero=>simp[natPower,syntaxDegree]
  | succ n ih=>simp[natPower,syntaxDegree,ih,Nat.succ_mul]

theorem syntaxDegree_listExprSum_le {J:Type*}(r:R→ℕ)(u v:U→ℕ)
    (p:J→ContactExpr F R U)(l:List J)(D:ℕ)(h:∀j∈l,syntaxDegree r u v (p j)≤D):
    syntaxDegree r u v (listExprSum p l)≤D:=by
  induction l with
  | nil=>simp[listExprSum,syntaxDegree]
  | cons j l ih=>
    simp only[listExprSum,syntaxDegree,max_le_iff]
    exact ⟨h j (List.mem_cons_self),ih (fun i hi=>h i (List.mem_cons_of_mem _ hi))⟩

theorem syntaxDegree_finiteExprSum_le {J:Type*}[Fintype J](r:R→ℕ)(u v:U→ℕ)
    (p:J→ContactExpr F R U)(D:ℕ)(h:∀j,syntaxDegree r u v (p j)≤D):
    syntaxDegree r u v (finiteExprSum p)≤D:=
  syntaxDegree_listExprSum_le r u v p _ D fun j _=>h j

end ContactExpr
open ContactExpr

theorem fourContactWeight_syntax (r:Fin 3→ℕ)(u v:Option (Fin 2)→ℕ)(B:ℕ)
    (h:∀i,r i≤B)(i:Fin 4):
    syntaxDegree r u v (fourContactWeight i)≤B:=by
  refine Fin.cases ?_ (fun j=>?_) i
  · unfold fourContactWeight
    simp only[Fin.cases_zero,syntaxDegree,zero_add,max_le_iff,Nat.zero_le,true_and]
    exact syntaxDegree_finiteExprSum_le r u v ContactExpr.realVar B h
  · simpa[fourContactWeight,syntaxDegree] using h j

theorem fourContactPhase_syntax (r:Fin 3→ℕ)(u v:Option (Fin 2)→ℕ)(B:ℕ)
    (hu:∀i,u (some i)≤B)(hv:∀i,v (some i)≤B)(i:Fin 4)(inv:Bool):
    syntaxDegree r u v (fourContactPhase i inv)≤B:=by
  fin_cases i <;> cases inv <;> simp[fourContactPhase,syntaxDegree,hu,hv]

theorem contactZ_syntax (r:Fin 3→ℕ)(u v:Option (Fin 2)→ℕ)(B H:ℕ)
    (hu:u none≤B)(hv:v none≤B)(n:ℤ)(hn:n.natAbs≤H):
    syntaxDegree r u v (intUnitPower none n:FourContactExpr)≤H*B:=by
  cases n with
  | ofNat n=>
    rw[intUnitPower,syntaxDegree_natPower]
    exact Nat.mul_le_mul (by simpa using hn) hu
  | negSucc n=>
    rw[intUnitPower,syntaxDegree_natPower]
    exact Nat.mul_le_mul (by simpa using hn) hv

theorem fourContactE_syntax_bound (n:Fin 4→ℤ)(H:ℕ)
    (hn:∀i j,(n i-n j).natAbs≤H)
    (r:Fin 3→ℕ)(u v:Option (Fin 2)→ℕ)(B C:ℕ)
    (hr:∀i,r i≤B)(hu:∀i,u (some i)≤B)(hv:∀i,v (some i)≤B)
    (huz:u none≤C)(hvz:v none≤C):
    syntaxDegree r u v (fourContactE n)≤4*B+H*C:=by
  unfold fourContactE
  apply syntaxDegree_finiteExprSum_le r u v _ _
  intro i
  apply syntaxDegree_finiteExprSum_le r u v _ _
  intro j
  simp only[syntaxDegree]
  have h1:=fourContactWeight_syntax r u v B hr i
  have h2:=fourContactWeight_syntax r u v B hr j
  have h3:=fourContactPhase_syntax r u v B hu hv i false
  have h4:=fourContactPhase_syntax r u v B hu hv j true
  have h5:=contactZ_syntax r u v C H huz hvz (n i-n j) (hn i j)
  omega

theorem fourContactE_clearBounds (n:Fin 4→ℤ)(H:ℕ)(hn:∀i j,(n i-n j).natAbs≤H):
    (fourContactE n).clearNeg≤H∧(fourContactE n).clearPos≤H∧(fourContactE n).clearBase≤4:=by
  constructor
  · unfold clearNeg
    simpa using fourContactE_syntax_bound n H hn (fun _=>0) (fun _=>0) (fun i=>i.elim 1 (fun _=>0)) 0 1
      (by simp) (by simp) (by simp) (by simp) (by simp)
  constructor
  · unfold clearPos
    simpa using fourContactE_syntax_bound n H hn (fun _=>0) (fun i=>i.elim 1 (fun _=>0)) (fun _=>0) 0 1
      (by simp) (by simp) (by simp) (by simp) (by simp)
  · unfold clearBase
    simpa using fourContactE_syntax_bound n H hn (fun _=>1) (fun i=>i.elim 0 (fun _=>1)) (fun i=>i.elim 0 (fun _=>1)) 1 0
      (by simp) (by simp) (by simp) (by simp) (by simp)

theorem fourTuple_contact_complexity {A B H:ℕ}(hn:normalizedTuple A B H):
    (fourContactE (fourTuple A B H)).clearNeg≤H∧(fourContactE (fourTuple A B H)).clearPos≤H∧
    (fourContactE (fourTuple A B H)).clearBase≤4:=by
  apply fourContactE_clearBounds
  intro i j
  have hB(i:Fin 4):0≤fourTuple A B H i∧fourTuple A B H i≤(H:ℤ):=by
    have hAB:=hn.2.1
    have hBH:=hn.2.2.1
    fin_cases i <;> simp[fourTuple] <;> omega
  have hi:=hB i
  have hj:=hB j
  omega
end
end R533.Actual
