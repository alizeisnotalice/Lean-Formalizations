module
public import R604.PublicPaperVocabulary
public import R604.HelperPlanePluckerCoordinates
public import R604.HelperPlanePolynomialImage
public import R604.HelperPlaneProjectiveSlice
@[expose] public section
namespace R604
open Set MvPolynomial Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

-- Source declaration relocated unchanged to PublicPaperVocabulary: pluckerCount

-- Source declaration relocated unchanged to PublicPaperVocabulary: pluckerIndex

-- Source declaration relocated unchanged to PublicPaperVocabulary: actualPluckerVector

theorem actualPluckerVector_coord {n d:ℕ}(J:Matrix (Fin n) (Fin d) ℝ)(b:Fin d→Fin n):
    actualPluckerVector J (pluckerIndex n d b)=actualPlucker J b:=by
  simp [actualPluckerVector]

-- Source declaration relocated unchanged to PublicPaperVocabulary: actualSlopePluckerCone

theorem actualSlopePluckerCone_cone {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n):
    actualRealCone (actualSlopePluckerCone e s):=by
  rintro p ⟨z,hz,r,rfl⟩ c
  exact ⟨z,hz,c*r,(mul_smul _ _ _).symm⟩

def actualSlopePluckerConeMap {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    (q:Fin (pluckerCount n d)):MvPolynomial (Fin (1+k)) ℝ:=
  X (Fin.castAdd k (0:Fin 1))*MvPolynomial.rename (Fin.natAdd 1)
    (actualSlopePluckerPolynomial e s ((pluckerIndex n d).symm q))

theorem actualSlopePluckerConeMap_eval {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    (r:ℝ)(z:Ambient k):
    saPolynomialMap (actualSlopePluckerConeMap e s) (concatAmbient (scalarPoint r) z)=
      r•actualPluckerVector (actualSlopeMatrix e s z):=by
  ext i
  simp only [saPolynomialMap,PiLp.toLp_apply,PiLp.smul_apply,smul_eq_mul]
  change saEval (actualSlopePluckerConeMap e s i) _=r*actualPlucker (actualSlopeMatrix e s z) _
  rw [←actualSlopePluckerPolynomial_eval e s z]
  unfold actualSlopePluckerConeMap
  simp [saEval,concatAmbient,scalarPoint,MvPolynomial.eval_rename,Function.comp_def]

theorem actualSlopePluckerCone_image {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n):
    saPolynomialMap (actualSlopePluckerConeMap e s) '' (actualSlopeCubeFormula 1 k).denotation=
      actualSlopePluckerCone e s:=by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨y,z,rfl⟩:=actual_concat_decomp (a:=1) (b:=k) x
    have hy:y=scalarPoint (y 0):=by ext i; fin_cases i; rfl
    have hz: z∈actualSlopeCube k:=(actualSlopeCubeFormula_exact y z).mp hx
    refine ⟨z,hz,y 0,?_⟩
    rw [←actualSlopePluckerConeMap_eval e s,←hy]
  · rintro ⟨z,hz,r,rfl⟩
    exact ⟨concatAmbient (scalarPoint r) z,(actualSlopeCubeFormula_exact _ _).mpr hz,
      actualSlopePluckerConeMap_eval e s r z⟩

theorem actualSlopePluckerCone_complexity_dimension {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n):
    (∃D:ℕ,SemialgebraicComplexity D (actualSlopePluckerCone e s))∧
      realDimensionLE (actualSlopePluckerCone e s) (k+1):=by
  rw [←actualSlopePluckerCone_image e s]
  let A:=actualSlopeCubeFormula 1 k
  exact actualPolynomial_image_dim_complexity (actualSlopePluckerConeMap e s)
    (D:=max A.size A.degree) ⟨A,le_max_left _ _,le_max_right _ _,rfl⟩ (by
      rw [Nat.add_comm k 1]
      exact realDimensionLE_ambient _ _)

-- Source declaration relocated unchanged to PublicPaperVocabulary: actualSlopeProjectiveZariski

theorem actualSlopeProjectiveZariski_spec {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n):
    (∃D:ℕ,SemialgebraicComplexity D (actualSlopeProjectiveZariski e s)) ∧
    actualRealCone (actualSlopeProjectiveZariski e s) ∧
    realDimensionLE (actualSlopeProjectiveZariski e s) (k+1):=by
  unfold actualSlopeProjectiveZariski
  rw [actualProjectiveZariskiCone_eq (actualSlopePluckerCone_cone e s)]
  obtain ⟨⟨D,hD⟩,hDim⟩:=actualSlopePluckerCone_complexity_dimension e s
  exact ⟨actualAffineZariskiClosure_complexity _,actualAffineZariskiClosure_cone (actualSlopePluckerCone_cone e s),
    actualAffineZariskiClosure_dimension hD hDim⟩

theorem actualSlopeProjectiveZariski_contains {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    {z:Ambient k}(hz:z∈actualSlopeCube k):
    actualPluckerVector (actualSlopeMatrix e s z)∈actualSlopeProjectiveZariski e s:=by
  unfold actualSlopeProjectiveZariski
  rw [actualProjectiveZariskiCone_eq (actualSlopePluckerCone_cone e s)]
  exact actualAffineZariskiClosure_contains _ ⟨z,hz,1,(one_smul ℝ _).symm⟩

end
end R604
