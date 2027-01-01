module
public import R604.ActualPlaneFrameFormula

@[expose] public section
namespace R604
open Set MvPolynomial
open scoped Classical
noncomputable section

def planeCompareFrameSubst (n d:ℕ):Fin (n*n+d*n)→MvPolynomial (Fin ((n*n+d*n)+d*n)) ℝ:=
  Fin.addCases (fun i=>MvPolynomial.X (Fin.castAdd (d*n) (Fin.castAdd (d*n) i)))
    (fun j=>MvPolynomial.X (Fin.natAdd (n*n+d*n) j))

theorem planeCompareFrameSubst_eval {n d:ℕ}(x:Ambient (n*n))(w u:Ambient (d*n)):
    saPolynomialMap (planeCompareFrameSubst n d) (concatAmbient (concatAmbient x w) u)=concatAmbient x u:=by
  ext i
  induction i using Fin.addCases <;> simp [saPolynomialMap,planeCompareFrameSubst,saEval,concatAmbient]

def planeCompareOldVar (n d:ℕ)(j:Fin (d*n)):MvPolynomial (Fin ((n*n+d*n)+d*n)) ℝ:=
  MvPolynomial.X (Fin.castAdd (d*n) (Fin.natAdd (n*n) j))

def planeCompareNewVar (n d:ℕ)(j:Fin (d*n)):MvPolynomial (Fin ((n*n+d*n)+d*n)) ℝ:=
  MvPolynomial.X (Fin.natAdd (n*n+d*n) j)

theorem planeCompareOldVar_eval {n d:ℕ}(x:Ambient (n*n))(w u:Ambient (d*n))(j:Fin (d*n)):
    saEval (planeCompareOldVar n d j) (concatAmbient (concatAmbient x w) u)=w j:=by
  simp [planeCompareOldVar,saEval,concatAmbient]

theorem planeCompareNewVar_eval {n d:ℕ}(x:Ambient (n*n))(w u:Ambient (d*n))(j:Fin (d*n)):
    saEval (planeCompareNewVar n d j) (concatAmbient (concatAmbient x w) u)=u j:=by
  simp [planeCompareNewVar,saEval,concatAmbient]

def planeEarlierFrameAt (n d:ℕ)(j:Fin (d*n)):SAExpr ((n*n+d*n)+d*n):=
  .conj
    (SAExpr.fixedAll (fun i:Fin (d*n)=>if i<j then
      .eqZero (planeCompareNewVar n d i-planeCompareOldVar n d i) else .truth))
    (.gtZero (planeCompareOldVar n d j-planeCompareNewVar n d j))

def planeEarlierFrameFormula (n d:ℕ):SAExpr ((n*n+d*n)+d*n):=
  SAExpr.orList (Finset.univ.toList.map (planeEarlierFrameAt n d))

theorem planeEarlierFrameAt_exact {n d:ℕ}(x:Ambient (n*n))(w u:Ambient (d*n))(j:Fin (d*n)):
    (planeEarlierFrameAt n d j).holds (concatAmbient (concatAmbient x w) u)↔
      (∀i:Fin (d*n),i<j→u i=w i)∧u j<w j:=by
  unfold planeEarlierFrameAt
  change (SAExpr.fixedAll _).holds _∧0<saEval _ _↔_
  rw [SAExpr.fixedAll_exact,planeEval_sub,planeCompareOldVar_eval,planeCompareNewVar_eval,sub_pos]
  constructor
  · rintro ⟨h,hj⟩
    refine ⟨fun i hi=>?_,hj⟩
    have H:=h i
    rw [if_pos hi] at H
    change saEval _ _=0 at H
    simpa only [planeEval_sub,planeCompareOldVar_eval,planeCompareNewVar_eval,sub_eq_zero] using H
  · rintro ⟨h,hj⟩
    refine ⟨fun i=>?_,hj⟩
    by_cases hi:i<j
    · rw [if_pos hi]
      change saEval _ _=0
      simpa only [planeEval_sub,planeCompareOldVar_eval,planeCompareNewVar_eval,sub_eq_zero] using h i hi
    · rw [if_neg hi];trivial

theorem planeEarlierFrameFormula_exact {n d:ℕ}(x:Ambient (n*n))(w u:Ambient (d*n)):
    (planeEarlierFrameFormula n d).holds (concatAmbient (concatAmbient x w) u)↔ambientLexLess u w:=by
  unfold planeEarlierFrameFormula ambientLexLess
  rw [SAExpr.orList_exact]
  constructor
  · rintro ⟨_,h,hH⟩
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp h
    exact ⟨j,(planeEarlierFrameAt_exact _ _ _ _).mp hH⟩
  · rintro ⟨j,h⟩
    exact ⟨planeEarlierFrameAt n d j,List.mem_map.mpr ⟨j,by simp,rfl⟩,
      (planeEarlierFrameAt_exact _ _ _ _).mpr h⟩

def planeBadFrameChoice (n d:ℕ):SAExpr ((n*n+d*n)+d*n):=
  .conj ((actualPlaneFrameFormula n d).subst (planeCompareFrameSubst n d)) (planeEarlierFrameFormula n d)

theorem planeBadFrameChoice_exact {n d:ℕ}(x:Ambient (n*n))(w u:Ambient (d*n)):
    (planeBadFrameChoice n d).holds (concatAmbient (concatAmbient x w) u)↔
      u∈actualPlaneFrameSet (unflattenPlane x)∧ambientLexLess u w:=by
  unfold planeBadFrameChoice
  change ((actualPlaneFrameFormula n d).subst _).holds _∧_ ↔_
  rw [SAExpr.subst_holds,planeCompareFrameSubst_eval,actualPlaneFrameFormula_exact,planeEarlierFrameFormula_exact]

/-- A single Boolean formula depending only on ambient n and d
selects the unique lex-min actual orthonormal plane frame. No
input-carrier complexity or arbitrary non-semialgebraic choice. -/
theorem actual_plane_frame_choice_formula (n d:ℕ):
    ∃F:SAExpr (n*n+d*n),∀x:Ambient (n*n),∀w:Ambient (d*n),F.holds (concatAmbient x w)↔
      w∈actualPlaneFrameSet (unflattenPlane x)∧
      ∀u∈actualPlaneFrameSet (unflattenPlane x),¬ambientLexLess u w:=by
  let A:=planeBadFrameChoice n d
  obtain ⟨B,hBS,hBD,hB⟩:=actual_cad_quantitative_block_existential A (M:=max A.size A.degree) (le_max_left _ _) (le_max_right _ _)
  refine ⟨.conj (actualPlaneFrameFormula n d) (.neg B),?_⟩
  intro x w
  change (actualPlaneFrameFormula n d).holds _∧¬B.holds _↔_
  rw [actualPlaneFrameFormula_exact,hB]
  simp only [A,planeBadFrameChoice_exact,not_exists,not_and]

end
end R604
