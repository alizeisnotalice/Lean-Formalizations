module
public import R604.PublicPaperVocabulary
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.MvPolynomial.Degrees

@[expose] public section
namespace R604
open Set
noncomputable section

-- Source declaration relocated unchanged to PublicPaperVocabulary: Ambient

-- Source declaration relocated unchanged to PublicPaperVocabulary: SAExpr

-- Source declaration relocated unchanged to PublicPaperVocabulary: SAExpr.holds

-- Source declaration relocated unchanged to PublicPaperVocabulary: SAExpr.denotation

-- Source declaration relocated unchanged to PublicPaperVocabulary: SAExpr.size

-- Source declaration relocated unchanged to PublicPaperVocabulary: SAExpr.degree

-- Source declaration relocated unchanged to PublicPaperVocabulary: SemialgebraicComplexity

-- Source declaration relocated unchanged to PublicPaperVocabulary: coordinateProjection

def hasCoordinateInterior {n:ℕ} (S:Set (Ambient n)) (k:ℕ):Prop :=
  ∃e:Fin k ↪ Fin n,(interior (coordinateProjection e '' S)).Nonempty

def realDimensionLE {n:ℕ} (S:Set (Ambient n)) (k:ℕ):Prop :=
  ∀j:ℕ,k < j → ¬hasCoordinateInterior S j

def realDimensionEq {n:ℕ} (S:Set (Ambient n)) (k:ℕ):Prop :=
  hasCoordinateInterior S k ∧ realDimensionLE S k

/-- Canonical projective representative: divide by the first
greatest-magnitude coordinate, including its sign, so that coordinate
equals one. This encodes each unoriented nonzero line uniquely. -/
def IsProjectiveRep {n:ℕ} (v:Ambient n):Prop :=
  ∃i:Fin n,v i=1 ∧ (∀j:Fin n, |v j|≤1) ∧ (∀j:Fin n,j < i → |v j| < 1)

def ProjectiveCarrier {n:ℕ} (D k:ℕ) (Z:Set (Ambient n)):Prop :=
  Z.Nonempty ∧ (∀v∈Z,IsProjectiveRep v) ∧ SemialgebraicComplexity D Z ∧ realDimensionEq Z k

/-- Exact cardinal scale from the original paper for N≥1, including
the constant and logarithmic dimensions without any artificial cutoff. -/
def directionalPhi (k N:ℕ):ℝ :=
  if k=0 then 1 else if k=1 then Real.log (2+(N:ℝ))
  else (N:ℝ)^(((k:ℝ)-1)/(2*(k:ℝ)))

end
end R604
