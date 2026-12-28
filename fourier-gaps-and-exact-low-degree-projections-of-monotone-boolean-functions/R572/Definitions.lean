module
public import Mathlib
@[expose] public section

noncomputable section
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

abbrev Cube (n : ℕ) := Fin n → Bool
abbrev BoolFunction (n : ℕ) := Cube n → Bool

def boolVal (b : Bool) : ℝ := if b then 1 else 0
def sigma {n : ℕ} (i : Fin n) (x : Cube n) : ℝ := 2*boolVal (x i)-1
def walsh {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ := ∏ i ∈ S, sigma i x
def weight {n : ℕ} (x : Cube n) : ℕ := (Finset.univ.filter fun i => x i = true).card
def cubeMean {n : ℕ} (f : Cube n → ℝ) : ℝ := (∑ x : Cube n, f x)/(2:ℝ)^n
def coeff {n : ℕ} (f : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  cubeMean (fun x=>f x*walsh S x)
def project {n : ℕ} (d : ℕ) (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ S : Finset (Fin n), if S.card≤d then coeff f S*walsh S x else 0
def degreeLE {n : ℕ} (d : ℕ) (f : Cube n → ℝ) : Prop := project d f=f
def cubeL2 {n : ℕ} (f : Cube n → ℝ) : ℝ := Real.sqrt (cubeMean (fun x=>f x^2))
def affine {n : ℕ} (b s : ℝ) (x : Cube n) : ℝ :=
  b+s*((weight x:ℝ)-(n:ℝ)/2)
def monomial {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i ∈ S, boolVal (x i)
def moment {n : ℕ} (f : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ x : Cube n, f x*monomial S x
def integerMoments {n : ℕ} (d : ℕ) (f : Cube n → ℝ) : Prop :=
  ∀ S : Finset (Fin n), S.card≤d → ∃ z : ℤ, moment f S=(z:ℝ)
def boolReal {n : ℕ} (f : BoolFunction n) : Cube n → ℝ := fun x=>boolVal (f x)
def signReal {n : ℕ} (f : BoolFunction n) : Cube n → ℝ := fun x=>2*boolReal f x-1
def flipCoord {n : ℕ} (i : Fin n) (x : Cube n) : Cube n := Function.update x i (!(x i))
def influence {n : ℕ} (f : BoolFunction n) (i : Fin n) : ℝ :=
  cubeMean (fun x=>if f x≠f (flipCoord i x) then 1 else 0)
def totalInfluence {n : ℕ} (f : BoolFunction n) : ℝ := ∑ i : Fin n, influence f i
def dependsAll {n : ℕ} (f : BoolFunction n) : Prop :=
  ∀ i : Fin n, ∃ x : Cube n, f x≠f (flipCoord i x)
def gap {n : ℕ} (f : BoolFunction n) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), 2≤S.card → S.card≤d → coeff (signReal f) S=0
def gapWitness (n d : ℕ) : Prop :=
  ∃ f : BoolFunction n, Monotone f ∧ dependsAll f ∧ gap f d
def gapLength (n : ℕ) : ℕ := sSup {d : ℕ | gapWitness n d}
def balanced {n : ℕ} (f : BoolFunction n) : Prop := cubeMean (boolReal f)=1/2
def equalInfluence {n : ℕ} (f : BoolFunction n) (J : ℝ) : Prop :=
  ∀ i : Fin n, influence f i=J/n

def feasible (C : ℝ) (n d : ℕ) (J : ℝ) : Prop :=
  C*((d:ℝ)+Real.log n)≤J ∧ C*(d:ℝ)≤(n:ℝ)/J^2

def realizationCount {n : ℕ} (d : ℕ) (Q : Cube n → ℝ) : ℕ :=
  Nat.card {f : BoolFunction n // Monotone f ∧ project d (boolReal f)=Q}

def equalGapCount (n d : ℕ) (J : ℝ) : ℕ :=
  Nat.card {f : BoolFunction n // Monotone f ∧ balanced f ∧ equalInfluence f J ∧ totalInfluence f=J ∧ gap f d}

def isAntichain {n : ℕ} (P : Finset (Cube n)) : Prop :=
  ∀ x∈P, ∀ y∈P, x≠y → ¬x≤y ∧ ¬y≤x

def incomparableFamilies {n : ℕ} (A P : Finset (Cube n)) : Prop :=
  ∀ x∈A, ∀ y∈P, ¬x≤y ∧ ¬y≤x

def comparableRegion {n : ℕ} (P : Finset (Cube n)) : Finset (Cube n) :=
  Finset.univ.filter (fun x=>∃ y∈P, x≤y ∨ y≤x)
def regionFraction {n : ℕ} (P : Finset (Cube n)) : ℝ := (P.card:ℝ)/(2:ℝ)^n

def freelyFillable {n : ℕ} (f : Cube n → ℝ) (A : Finset (Cube n)) : Prop :=
  ∀ h : Cube n → ℝ, (∀ x∈A,h x∈Icc (0:ℝ) 1) →
    (∀ x∉A,h x=f x) → Monotone h

def reserveProperty {n : ℕ} (d : ℕ) (P : Finset (Cube n)) (preset : Cube n → Bool) : Prop :=
  isAntichain P ∧ P.Nonempty ∧
  ∀ (A : Finset (Cube n)) (f : Cube n → ℝ),
    isAntichain A → incomparableFamilies A P → Monotone f →
    (∀ x,f x∈Icc (0:ℝ) 1) →
    (∀ x∈P,f x=boolVal (preset x)) →
    (∀ x,∀ y∈P,x<y→f x=0) →
    (∀ x,∀ y∈P,y<x→f x=1) →
    (∀ x∉A∪P,f x=0∨f x=1) →
    freelyFillable f A → integerMoments d f →
      ∃ h : BoolFunction n, Monotone h ∧
        (∀ x∉A∪P,boolReal h x=f x) ∧
        (∀ S : Finset (Fin n), S.card≤d → moment (boolReal h) S=moment f S)

end R572
