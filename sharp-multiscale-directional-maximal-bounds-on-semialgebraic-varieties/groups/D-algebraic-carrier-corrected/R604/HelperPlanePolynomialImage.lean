module
public import R604.HelperPlaneZariskiClosure
public import R604.ActualPlaneSlopeCarrierDimension
@[expose] public section
namespace R604
open Set MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def actualPolynomialImageGraphFormula {m n:ℕ}(F:Fin n→MvPolynomial (Fin m) ℝ)(A:SAExpr m):SAExpr (m+n):=
  .conj (A.subst (fun i=>X (Fin.castAdd n i)))
    (SAExpr.fixedAll (fun j:Fin n=>SAExpr.eqZero (X (Fin.natAdd m j)-MvPolynomial.rename (Fin.castAdd n) (F j))))

theorem actualPolynomialImageGraphFormula_exact {m n:ℕ}(F:Fin n→MvPolynomial (Fin m) ℝ)(A:SAExpr m)
    (x:Ambient m)(y:Ambient n):
    (actualPolynomialImageGraphFormula F A).holds (concatAmbient x y)↔A.holds x∧y=saPolynomialMap F x:=by
  unfold actualPolynomialImageGraphFormula
  rw [SAExpr.holds,SAExpr.subst_holds,SAExpr.fixedAll_exact]
  have hx:saPolynomialMap (fun i:Fin m=>X (Fin.castAdd n i)) (concatAmbient x y)=x:=by
    ext i; simp [saPolynomialMap,saEval,concatAmbient]
  rw [hx]
  apply and_congr_right
  intro _
  have hEval:∀j:Fin n, saEval (X (Fin.natAdd m j)-MvPolynomial.rename (Fin.castAdd n) (F j)) (concatAmbient x y)=y j-saEval (F j) x:=by
    intro j
    simp [saEval,MvPolynomial.eval_rename,Function.comp_def,concatAmbient]
  constructor
  · intro h
    ext i
    have hi:saEval (X (Fin.natAdd m i)-MvPolynomial.rename (Fin.castAdd n) (F i)) (concatAmbient x y)=0:=h i
    rw [hEval] at hi
    exact sub_eq_zero.mp hi
  · intro h i
    change saEval _ _=0
    rw [hEval,h]
    simp [saPolynomialMap]

theorem actualPolynomial_image_dim_complexity {m n D k:ℕ}(F:Fin n→MvPolynomial (Fin m) ℝ)
    {S:Set (Ambient m)}(hS:SemialgebraicComplexity D S)(hDim:realDimensionLE S k):
    (∃E:ℕ,SemialgebraicComplexity E (saPolynomialMap F '' S)) ∧ realDimensionLE (saPolynomialMap F '' S) k:=by
  obtain ⟨A,hAS,hAD,rfl⟩:=hS
  let B:=actualPolynomialImageGraphFormula F A
  have hGraph:coordinateProjection (Fin.natAddEmb m (m:=n)) '' B.denotation=saPolynomialMap F '' A.denotation:=by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨x,u,rfl⟩:=actual_concat_decomp (a:=m) (b:=n) z
      obtain ⟨hx,hu⟩:=(actualPolynomialImageGraphFormula_exact F A x u).mp hz
      exact ⟨x,hx,by rw [actual_concat_suffix,hu]⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨concatAmbient x (saPolynomialMap F x),?_,actual_concat_suffix _ _⟩
      exact (actualPolynomialImageGraphFormula_exact F A _ _).mpr ⟨hx,rfl⟩
  have hFin:∀x:Ambient m,Set.Finite {z∈B.denotation|wallPrefix z=x}:=by
    intro x
    apply Set.Subsingleton.finite
    intro z hz w hw
    obtain ⟨x',y,rfl⟩:=actual_concat_decomp (a:=m) (b:=n) z
    obtain ⟨x'',y',rfl⟩:=actual_concat_decomp (a:=m) (b:=n) w
    have h1:x'=x:=(actual_concat_prefix x' y).symm.trans hz.2
    have h2:x''=x:=(actual_concat_prefix x'' y').symm.trans hw.2
    subst x';subst x''
    rw [((actualPolynomialImageGraphFormula_exact F A x y).mp hz.1).2,
      ((actualPolynomialImageGraphFormula_exact F A x y').mp hw.1).2]
  have hBase:wallPrefix '' B.denotation⊆A.denotation:=by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,y,rfl⟩:=actual_concat_decomp (a:=m) (b:=n) z
    rw [actual_concat_prefix]
    exact ((actualPolynomialImageGraphFormula_exact F A x y).mp hz).1
  obtain ⟨C,hC,hCD,hEq⟩:=actual_cad_coordinate_quantitative_qe B (D:=max B.size B.degree)
    (le_max_left _ _) (le_max_right _ _) (Fin.natAddEmb m (m:=n))
  refine ⟨⟨max C.size C.degree,C,le_max_left _ _,le_max_right _ _,hEq.trans hGraph⟩,?_⟩
  rw [←hGraph]
  exact actual_sa_finite_fiber_suffix_dimension
    (D:=max B.size B.degree) ⟨B,le_max_left _ _,le_max_right _ _,rfl⟩ hFin hBase hDim

end
end R604
