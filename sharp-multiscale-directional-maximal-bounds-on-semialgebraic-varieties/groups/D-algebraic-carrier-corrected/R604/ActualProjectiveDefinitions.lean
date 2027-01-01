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

-- Source declaration relocated unchanged to PublicPaperVocabulary: hasCoordinateInterior

-- Source declaration relocated unchanged to PublicPaperVocabulary: realDimensionLE

-- Source declaration relocated unchanged to PublicPaperVocabulary: realDimensionEq

/-- Canonical projective representative: divide by the first
greatest-magnitude coordinate, including its sign, so that coordinate
equals one. This encodes each unoriented nonzero line uniquely. -/
def IsProjectiveRep {n:ℕ} (v:Ambient n):Prop :=
  ∃i:Fin n,v i=1 ∧ (∀j:Fin n, |v j|≤1) ∧ (∀j:Fin n,j < i → |v j| < 1)

def ProjectiveCarrier {n:ℕ} (D k:ℕ) (Z:Set (Ambient n)):Prop :=
  Z.Nonempty ∧ (∀v∈Z,IsProjectiveRep v) ∧ SemialgebraicComplexity D Z ∧ realDimensionEq Z k

-- Source declaration relocated unchanged to PublicPaperVocabulary: directionalPhi

end
end R604
