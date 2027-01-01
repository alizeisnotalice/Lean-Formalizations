module
public import R604.PublicPaperVocabulary
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.MvPolynomial.Degrees

@[expose] public section
namespace R604
open Set
noncomputable section

-- Source declaration relocated unchanged to PublicPaperVocabulary: Ambient

/-- Quantifier-free real polynomial Boolean syntax. Keep the actual
polynomials, their total degrees, and Boolean formula length. -/
inductive SAExpr (n:ℕ)
  | truth
  | falsity
  | eqZero (p:MvPolynomial (Fin n) ℝ)
  | gtZero (p:MvPolynomial (Fin n) ℝ)
  | conj (a b:SAExpr n)
  | disj (a b:SAExpr n)
  | neg (a:SAExpr n)

def SAExpr.holds {n:ℕ} (x:Ambient n):SAExpr n→Prop
  | .truth=>True
  | .falsity=>False
  | .eqZero p=>MvPolynomial.eval (fun i=>x i) p=0
  | .gtZero p=>0<MvPolynomial.eval (fun i=>x i) p
  | .conj a b=>a.holds x ∧ b.holds x
  | .disj a b=>a.holds x ∨ b.holds x
  | .neg a=>¬a.holds x

def SAExpr.denotation {n:ℕ} (a:SAExpr n):Set (Ambient n):={x|a.holds x}

def SAExpr.size {n:ℕ}:SAExpr n→ℕ
  | .truth|.falsity|.eqZero _|.gtZero _=>1
  | .conj a b|.disj a b=>1+a.size+b.size
  | .neg a=>1+a.size

def SAExpr.degree {n:ℕ}:SAExpr n→ℕ
  | .truth|.falsity=>0
  | .eqZero p|.gtZero p=>p.totalDegree
  | .conj a b|.disj a b=>max a.degree b.degree
  | .neg a=>a.degree

/-- Complexity bounds both expression length (hence the number of
polynomial occurrences) and every describing polynomial's total degree. -/
def SemialgebraicComplexity {n:ℕ} (D:ℕ) (S:Set (Ambient n)):Prop :=
  ∃ a:SAExpr n,a.size≤D ∧ a.degree≤D ∧ a.denotation=S

/-- The actual coordinate-projection characterization of real
semialgebraic dimension. No abstract dimension oracle is stipulated. -/
def coordinateProjection {n k:ℕ} (e:Fin k ↪ Fin n) (x:Ambient n):Ambient k :=
  WithLp.toLp 2 (fun j=>x (e j))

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
