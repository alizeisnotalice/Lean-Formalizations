module
public import R604.ActualPlanarDimensionOneBranch

@[expose] public section
namespace R604
open Set
noncomputable section

def scalarCoordinate (i:Fin 2):Fin 1↪Fin 2:=
  ⟨fun _=>i,fun _ _ _=>Subsingleton.elim _ _⟩

theorem scalarCoordinate_eval (i:Fin 2)(z:Ambient 2):
    coordinateProjection (scalarCoordinate i) z=scalarPoint (z i):=by
  ext j
  rfl

theorem scalarGraphPoint_coordinates (z:Ambient 2):
    z=scalarGraphPoint (z 0) (z 1):=by
  ext j
  fin_cases j <;> rfl

def swapScalarVariables (i:Fin 2):MvPolynomial (Fin 2) ℝ:=
  MvPolynomial.X (if i=0 then 1 else 0)

theorem swapScalarVariables_degree (i:Fin 2):(swapScalarVariables i).totalDegree≤1:=by
  simp [swapScalarVariables]

theorem swapScalarVariables_map (t y:ℝ):
    saPolynomialMap swapScalarVariables (scalarGraphPoint t y)=scalarGraphPoint y t:=by
  ext i
  fin_cases i <;> simp [saPolynomialMap,swapScalarVariables,saEval,scalarGraphPoint]

def bivariateQEBudget (D:ℕ):ℕ:=1+4*(factorRootContinuationBudget (D^2+D) D+1)^2

theorem actual_planar_coordinate_quantitative_qe (a:SAExpr 2)(D:ℕ)
    (hSize:a.size≤D)(hDeg:a.degree≤D)(i:Fin 2):
    ∃b:SAExpr 1,b.size≤bivariateQEBudget D∧b.degree≤1∧
      b.denotation=coordinateProjection (scalarCoordinate i) '' a.denotation:=by
  classical
  fin_cases i
  · obtain ⟨b,hb,hbd,hE⟩:=actual_bivariate_quantitative_existential a D hSize hDeg
    refine ⟨b,hb,hbd,?_⟩
    ext w
    have hw:w=scalarPoint (w 0):=by
      ext j
      have hj:j=0:=Subsingleton.elim _ _
      subst j;rfl
    rw [hw]
    change b.holds (scalarPoint (w 0))↔scalarPoint (w 0)∈_
    rw [hE]
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨scalarGraphPoint (w 0) y,hy,by rw [scalarCoordinate_eval];rfl⟩
    · rintro ⟨z,hz,he⟩
      have H:z 0=w 0:=by
        rw [scalarCoordinate_eval] at he
        exact congrArg (fun z:Ambient 1=>z 0) he
      exact ⟨z 1,by rw [←H,←scalarGraphPoint_coordinates z];exact hz⟩
  · let a':=a.subst swapScalarVariables
    have hSize':a'.size≤D:=by simpa [a',SAExpr.subst_size] using hSize
    have hDeg':a'.degree≤D:=by
      have H:=SAExpr.subst_degree swapScalarVariables swapScalarVariables_degree a
      exact (by simpa [a'] using H.trans (show a.degree*1≤D by simpa using hDeg))
    obtain ⟨b,hb,hbd,hE⟩:=actual_bivariate_quantitative_existential a' D hSize' hDeg'
    refine ⟨b,hb,hbd,?_⟩
    ext w
    have hw:w=scalarPoint (w 0):=by
      ext j
      have hj:j=0:=Subsingleton.elim _ _
      subst j;rfl
    rw [hw]
    change b.holds (scalarPoint (w 0))↔scalarPoint (w 0)∈_
    rw [hE]
    constructor
    · rintro ⟨y,hy⟩
      have H:a.holds (scalarGraphPoint y (w 0)):=by
        rw [show a'=a.subst swapScalarVariables from rfl,SAExpr.subst_holds,swapScalarVariables_map] at hy
        exact hy
      exact ⟨scalarGraphPoint y (w 0),H,by rw [scalarCoordinate_eval];rfl⟩
    · rintro ⟨z,hz,he⟩
      have H:z 1=w 0:=by
        rw [scalarCoordinate_eval] at he
        exact congrArg (fun z:Ambient 1=>z 0) he
      refine ⟨z 0,?_⟩
      rw [show a'=a.subst swapScalarVariables from rfl,SAExpr.subst_holds,swapScalarVariables_map,
        ←H,←scalarGraphPoint_coordinates z]
      exact hz

end
end R604
