module
public import R604.ActualCADCoordinateQE
public import R604.ActualPlaneSlopeFormula
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.RingTheory.Polynomial.Basic
@[expose] public section
namespace R604
open Set MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def actualAffineZariskiClosure {n:ℕ}(S:Set (Ambient n)):Set (Ambient n):=
  {x|∀p:MvPolynomial (Fin n) ℝ,(∀y∈S,saEval p y=0)→saEval p x=0}

theorem actualAffineZariskiClosure_contains {n:ℕ}(S:Set (Ambient n)):
    S⊆actualAffineZariskiClosure S:=fun _ hx _ h=>h _ hx

def actualVanishingIdeal {n:ℕ}(S:Set (Ambient n)):Ideal (MvPolynomial (Fin n) ℝ):=
  ⨅ x:S, RingHom.ker (MvPolynomial.eval (fun i=>x.val i))

theorem actualVanishingIdeal_mem {n:ℕ}(S:Set (Ambient n))(p:MvPolynomial (Fin n) ℝ):
    p∈actualVanishingIdeal S↔∀x∈S,saEval p x=0:=by
  simp [actualVanishingIdeal,saEval,Ideal.mem_iInf,RingHom.mem_ker]

theorem actualAffineZariskiClosure_finite {n:ℕ}(S:Set (Ambient n)):
    ∃F:Finset (MvPolynomial (Fin n) ℝ),
    actualAffineZariskiClosure S={x|∀p∈F,saEval p x=0}:=by
  let I:=actualVanishingIdeal S
  obtain ⟨F,hF⟩:=Ideal.fg_of_isNoetherianRing I
  refine ⟨F,?_⟩
  ext x
  constructor
  · intro hx p hp
    apply hx p
    apply (actualVanishingIdeal_mem S p).mp
    change p∈I
    rw [←hF]
    exact Ideal.subset_span hp
  · intro hx p hp
    have hI:p∈I:=(actualVanishingIdeal_mem S p).mpr hp
    have hsub:Ideal.span (↑F:Set (MvPolynomial (Fin n) ℝ))≤RingHom.ker (MvPolynomial.eval (fun i=>x i)):=by
      rw [Ideal.span_le]
      exact fun q hq=>hx q hq
    exact hsub (by rwa [hF])

theorem actualAffineZariskiClosure_complexity {n:ℕ}(S:Set (Ambient n)):
    ∃D:ℕ,SemialgebraicComplexity D (actualAffineZariskiClosure S):=by
  obtain ⟨F,hF⟩:=actualAffineZariskiClosure_finite S
  let A:=SAExpr.fixedAll (fun p:↥F=>SAExpr.eqZero p.val)
  refine ⟨max A.size A.degree,A,le_max_left _ _,le_max_right _ _,?_⟩
  rw [hF]
  ext x
  change A.holds x↔_
  rw [SAExpr.fixedAll_exact]
  simp [SAExpr.holds,saEval]

theorem actualPolynomial_zero_emptyInterior {n:ℕ}(p:MvPolynomial (Fin n) ℝ)(hp:p≠0):
    interior {x:Ambient n|saEval p x=0}=∅:=by
  by_contra! H
  obtain ⟨x,hx⟩:=H
  let U:Set (Fin n→ℝ):=(WithLp.toLp 2) ⁻¹' interior {x:Ambient n|saEval p x=0}
  have hU:IsOpen U:=isOpen_interior.preimage (PiLp.continuous_toLp 2 (fun _:Fin n=>ℝ))
  have hxU:(fun i=>x i)∈U:=by simpa [U] using hx
  obtain ⟨V,hV,hSub⟩:=isOpen_pi_iff'.mp hU _ hxU
  have hInf:∀i:Fin n,(V i).Infinite:=by
    intro i
    obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp (hV i).1 _ (hV i).2
    refine (Set.Ioo_infinite (show x i-r<x i+r by linarith)).mono ?_
    intro y hy
    apply hball
    rw [Metric.mem_ball,Real.dist_eq]
    exact abs_lt.mpr (by constructor <;> linarith [hy.1,hy.2])
  apply hp
  apply MvPolynomial.funext_set V hInf
  intro y hy
  have hY':WithLp.toLp 2 y∈interior {x:Ambient n|saEval p x=0}:=hSub hy
  simpa [saEval] using (interior_subset hY':saEval p (WithLp.toLp 2 y)=0)

theorem actualAffineZariskiClosure_dimension {n D k:ℕ}{S:Set (Ambient n)}
    (hS:SemialgebraicComplexity D S)(hDim:realDimensionLE S k):
    realDimensionLE (actualAffineZariskiClosure S) k:=by
  intro j hj
  rintro ⟨e,he⟩
  obtain ⟨a,ha,hdeg,rfl⟩:=hS
  obtain ⟨b,hb,hbd,hB⟩:=actual_cad_coordinate_quantitative_qe a ha hdeg e
  have hEmpty:interior b.denotation=∅:=by
    rw [hB]
    exact Set.not_nonempty_iff_eq_empty.mp (fun h=>hDim j hj ⟨e,h⟩)
  obtain ⟨p,hp,_,hvan⟩:=actual_semialgebraic_emptyInterior_polynomial
    (D:=max b.size b.degree) ⟨b,le_max_left _ _,le_max_right _ _,rfl⟩ hEmpty
  have hs:coordinateProjection e '' actualAffineZariskiClosure a.denotation⊆{x|saEval p x=0}:=by
    rintro _ ⟨x,hx,rfl⟩
    have hEval:∀y:Ambient n,saEval (MvPolynomial.rename e p) y=saEval p (coordinateProjection e y):=by
      intro y; simp [saEval,MvPolynomial.eval_rename,coordinateProjection,Function.comp_def]
    change saEval p (coordinateProjection e x)=0
    rw [←hEval]
    apply hx
    intro y hy
    rw [hEval]
    exact hvan _ (hB.symm ▸ Set.mem_image_of_mem _ hy)
  have hI:=he.mono (interior_mono hs)
  rw [actualPolynomial_zero_emptyInterior p hp] at hI
  exact Set.not_nonempty_empty hI

end
end R604
