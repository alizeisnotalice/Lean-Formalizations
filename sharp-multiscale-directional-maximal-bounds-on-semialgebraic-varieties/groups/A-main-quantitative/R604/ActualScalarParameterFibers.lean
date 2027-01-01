module
public import R604.ActualScalarTranslation

@[expose] public section
namespace R604
open Set Filter
open scoped Topology
noncomputable section

def concatAmbient {n m:ℕ}(y:Ambient n)(x:Ambient m):Ambient (n+m):=
  WithLp.toLp 2 (Fin.addCases (fun i=>y i) (fun i=>x i))

def scalarFiberPolynomials {n m:ℕ}(y:Ambient n):Fin (n+m)→MvPolynomial (Fin m) ℝ:=
  Fin.addCases (fun i=>MvPolynomial.C (y i)) (fun i=>MvPolynomial.X i)

theorem scalarFiberPolynomials_degree {n m:ℕ}(y:Ambient n)(i:Fin (n+m)):
    (scalarFiberPolynomials (m:=m) y i).totalDegree≤1:=by
  induction i using Fin.addCases <;> simp [scalarFiberPolynomials]

theorem scalarFiberPolynomials_map {n m:ℕ}(y:Ambient n)(x:Ambient m):
    saPolynomialMap (scalarFiberPolynomials y) x=concatAmbient y x:=by
  ext i
  induction i using Fin.addCases <;>
    simp [saPolynomialMap,scalarFiberPolynomials,concatAmbient,saEval]

theorem concatAmbient_injective_pair {n m:ℕ}{y y':Ambient n}{x x':Ambient m}
    (h:concatAmbient y x=concatAmbient y' x'):y=y' ∧ x=x':=by
  constructor
  · ext i
    have H:=congrArg (fun z:Ambient (n+m)=>z (Fin.castAdd m i)) h
    simpa [concatAmbient] using H
  · ext i
    have H:=congrArg (fun z:Ambient (n+m)=>z (Fin.natAdd n i)) h
    simpa [concatAmbient] using H

/-- The actual quantified-free Boolean complexity of every fixed
parameter section is at most that of the original set, even when
polynomial atoms vanish identically after specialization. -/
theorem actual_semialgebraic_section {n m D:ℕ}{S:Set (Ambient (n+m))}
    (hS:SemialgebraicComplexity D S)(y:Ambient n):
    SemialgebraicComplexity D ((concatAmbient (m:=m) y) ⁻¹' S):=by
  have H:=semialgebraic_polynomial_preimage (scalarFiberPolynomials (m:=m) y)
    (scalarFiberPolynomials_degree y) hS
  have hEq:saPolynomialMap (scalarFiberPolynomials (m:=m) y)=concatAmbient (m:=m) y:=
    funext (scalarFiberPolynomials_map y)
  simpa [hEq] using H

def parameterizedScalarGraph {n:ℕ}(V:Set (Ambient n))(a c:Ambient n→ℝ)
    (g:Ambient n→ℝ→ℝ):Set (Ambient (n+2)):=
  {z|∃y∈V,∃t∈Ioo (a y) (c y),z=concatAmbient y (scalarGraphPoint t (g y t))}

theorem parameterizedScalarGraph_section {n:ℕ}{V:Set (Ambient n)}{a c:Ambient n→ℝ}
    {g:Ambient n→ℝ→ℝ}{y:Ambient n}(hy:y∈V):
    (concatAmbient (m:=2) y) ⁻¹' parameterizedScalarGraph V a c g=
      scalarGraphOn (g y) (Ioo (a y) (c y)):=by
  ext x
  constructor
  · rintro ⟨y',_,t,ht,he⟩
    obtain ⟨rfl,rfl⟩:=concatAmbient_injective_pair he
    exact ⟨t,ht,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨y,hy,t,ht,rfl⟩

/-- Uniform in genuine fixed-dimensional graph parameters: all
scalar numerical relative derivative estimates on the actual
fiber follow with an unchanged complexity budget. This does not
claim joint semialgebraicity of the chosen cuts. -/
theorem actual_parameterized_scalar_logder {n D:ℕ}{V:Set (Ambient n)}
    {a c:Ambient n→ℝ}{g:Ambient n→ℝ→ℝ}
    (hS:SemialgebraicComplexity D (parameterizedScalarGraph V a c g)):
    ∀y∈V,let M:=D^2
      ∃T:Finset ℝ,T.card≤algebraicLogCutBudget M ∧
        ∀u v:ℝ,u<v→Ioo u v⊆Ioo (a y) (c y)→(∀t∈Ioo u v,t∉T)→∀g':ℝ→ℝ,
        (∀t∈Ioo u v,HasDerivAt (g y) (g' t) t)→
        (∀t∈Ioo u v,g y t=0)∨
        ((∀t∈Ioo u v,g y t≠0)∧∀t∈Ioo u v,
          |g' t/g y t|≤20*((M:ℝ)+1)^4/markerDistance u v t):=by
  intro y hy
  have hSection:=actual_semialgebraic_section hS y
  rw [parameterizedScalarGraph_section hy] at hSection
  exact actual_semialgebraic_scalar_logder hSection

/-- Uniform in the arbitrary original y-dependent interval, scalar
translation holds with the same explicit polynomial budget and
constant for each actual prescribed semialgebraic graph fiber.
The finite real choices need not be chosen jointly semialgebraically
by this theorem. -/
theorem actual_parameterized_scalar_translation {n D:ℕ}{V:Set (Ambient n)}
    {l r a c:Ambient n→ℝ}{g dg:Ambient n→ℝ→ℝ}
    (hS:SemialgebraicComplexity D (parameterizedScalarGraph V a c g))
    (hac:∀y∈V,a y<c y)
    (hSub:∀y∈V,Ioo (a y) (c y)⊆Ioo (l y) (r y))
    (hg:∀y∈V,∀t∈Ioo (a y) (c y),HasDerivAt (g y) (dg y t) t):
    ∀y∈V,let M:=D^2
      ∃Q:Finset ℝ,Q.card≤algebraicTranslationBudget M ∧
        ∀t∈Ioo (a y) (c y),∃q∈Q,
          |g y t-q|≤20*((M:ℝ)+1)^4*markerDistance (l y) (r y) t*|dg y t|:=by
  intro y hy
  have hSection:=actual_semialgebraic_section hS y
  rw [parameterizedScalarGraph_section hy] at hSection
  exact actual_semialgebraic_scalar_translation (hac y hy) (hSub y hy) hSection (hg y hy)

end
end R604
