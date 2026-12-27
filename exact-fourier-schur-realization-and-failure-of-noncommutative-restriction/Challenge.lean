module

public import Mathlib

/-! # Exact Fourier–Schur realization and failure of noncommutative restriction
Statement targets for Hexagon 2612.07739v1. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Classical ENNReal Topology Matrix.Norms.Elementwise ContDiff

namespace PalomarR407

/-- A real square matrix, with its entrywise Borel structure. -/
abbrev V (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- The determinant-one real matrix group. -/
abbrev SL (d : ℕ) := Matrix.SpecialLinearGroup (Fin d) ℝ

/-- Borel sets of determinant-one matrices, inherited by their subgroups. -/
local instance slMeasurable (d : ℕ) : MeasurableSpace (SL d) := borel (SL d)

/-- Entrywise Lebesgue measure with no scaling factor. -/
def dx (d : ℕ) : Measure (V d) :=
  Measure.map (fun a : Fin d → Fin d → ℝ => Matrix.of a) (volume : Measure (Fin d → Fin d → ℝ))

variable {d : ℕ}

/-- The semidirect product in its product coordinates. -/
abbrev G (Γ : Subgroup (SL d)) := V d × Γ

/-- Matrix multiplication on the left acts on every column of the second matrix. -/
def mulG {Γ : Subgroup (SL d)} (x y : G Γ) : G Γ :=
  (x.1 + (x.2.val : V d) * y.1, x.2 * y.2)

/-- Inversion in the semidirect product. -/
def invG {Γ : Subgroup (SL d)} (x : G Γ) : G Γ :=
  (-(((x.2⁻¹).val : V d) * x.1), x.2⁻¹)

/-- Haar measure is Lebesgue measure times counting measure. -/
def haar (Γ : Subgroup (SL d)) : Measure (G Γ) :=
  (dx d).prod Measure.count

/-- The regular representation data needed to evaluate convolution integrals. -/
structure Regular (H : Type) [MeasurableSpace H] where
  /-- Haar measure in the specified coordinates. -/
  μ : Measure H
  /-- Product of two group elements. -/
  mul : H → H → H
  /-- The inverse coordinate map. -/
  inv : H → H

/-- The regular representation data of the ambient group. -/
def ambient (Γ : Subgroup (SL d)) : Regular (G Γ) := ⟨haar Γ, mulG, invG⟩

/-- The regular representation data on the discrete subgroup itself. -/
def discrete (Γ : Subgroup (SL d)) : Regular Γ := ⟨Measure.count, (· * ·), Inv.inv⟩

/-- The positive square root of a positive Hilbert space operator. -/
def positiveRoot {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) := CFC.sqrt T

/-- The p-th power of the operator modulus. -/
def modulusPower {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (p : ℝ) := CFC.rpow T.abs p

section Operator

variable {H : Type} [MeasurableSpace H]

/-- The amplified measure, with counting measure on the matrix index. -/
def ampMeasure (μ : Measure H) (k : ℕ) : Measure (H × Fin k) :=
  μ.prod Measure.count

/-- The Hilbert space carrying the k-fold amplified regular representation. -/
abbrev Hilbert (μ : Measure H) (k : ℕ) := Lp ℂ 2 (ampMeasure μ k)

/-- All bounded operators on the amplified Hilbert space. -/
abbrev Op (μ : Measure H) (k : ℕ) := Hilbert μ k →L[ℂ] Hilbert μ k

/-- A matrix of scalar convolution kernels. -/
abbrev Kernels (H : Type) (k : ℕ) := Fin k → Fin k → H → ℂ

variable {k : ℕ}

/-- Matrix left convolution expressed on L² vectors, with equality almost everywhere. -/
def Convolution (R : Regular H) (f : Kernels H k) (A : Op R.μ k) : Prop :=
  ∀ u : Hilbert R.μ k, ∀ᵐ z ∂ampMeasure R.μ k,
    A u z = ∑ j : Fin k, ∫ y, f z.2 j y * u (R.mul (R.inv y) z.1, j) ∂R.μ

/-- The amplified group von Neumann algebra as the commutant of right translations. -/
def InVN (R : Regular H) (A : Op R.μ k) : Prop :=
  ∀ (g : H) (u v : Hilbert R.μ k),
    (∀ᵐ z ∂ampMeasure R.μ k, v z = u (R.mul z.1 g, z.2)) →
    ∀ᵐ z ∂ampMeasure R.μ k, A v z = A u (R.mul z.1 g, z.2)

/-- The Plancherel weight on a positive operator. Its square root must be left
convolution by an L² matrix kernel for the weight to be finite. -/
def plancherel (R : Regular H) (A : Op R.μ k) : ℝ≥0∞ :=
  ⨅ f : Kernels H k, ⨅ _ : (∀ i j, MemLp (f i j) 2 R.μ) ∧
      Convolution R f (positiveRoot A),
    ∑ i, ∑ j, (eLpNorm (f i j) 2 R.μ) ^ 2

/-- The tracial Lᵖ norm of a bounded operator, with infinite values allowed. -/
def lp (R : Regular H) (p : ℝ) (A : Op R.μ k) : ℝ≥0∞ :=
  plancherel R (modulusPower A p) ^ (1 / p)

/-- Norm of a matrix convolution vector in the group Lᵖ space. -/
def kernelNorm (R : Regular H) (p : ℝ) (f : Kernels H k) : ℝ≥0∞ :=
  ⨅ A : Op R.μ k, ⨅ _ : Convolution R f A, lp R p A

variable [TopologicalSpace H]

/-- Optimal Lᵖ bound for multiplication of compactly supported continuous
convolution kernels on their finite-norm domain at matrix level k. -/
def fourier (R : Regular H) (p : ℝ) (M : H → ℂ) (k : ℕ) : ℝ≥0∞ :=
  ⨅ C : ℝ≥0∞, ⨅ _ : (∀ f : Kernels H k,
    (∀ i j, Continuous (f i j) ∧ HasCompactSupport (f i j)) →
    kernelNorm R p f < ⊤ →
    kernelNorm R p (fun i j x => M x * f i j x) ≤ C * kernelNorm R p f), C

/-- Completely bounded Fourier norm using every positive matrix size. -/
def fourierCB (R : Regular H) (p : ℝ) (M : H → ℂ) : ℝ≥0∞ :=
  ⨆ k : ℕ, fourier R p M (k + 1)

/-- Bounded continuous symbols on the underlying group. -/
def Symbol (M : H → ℂ) : Prop :=
  Continuous M ∧ ∃ C : ℝ, ∀ x, ‖M x‖ ≤ C

end Operator

/-- Schatten norm of a finite matrix with unnormalized trace. -/
def schatten {ι : Type} [Fintype ι] (p : ℝ) (A : Matrix ι ι ℂ) : ℝ :=
  (∑ i ∈ Finset.range (Fintype.card ι), (A.toEuclideanLin.singularValues i) ^ p) ^ (1 / p)

/-- Optimal Schur bound on all finite corners with k by k blocks. -/
def schur {Γ : Subgroup (SL d)} (p : ℝ) (m : Γ → ℂ) (k : ℕ) : ℝ≥0∞ :=
  ⨅ C : ℝ≥0∞, ⨅ _ : (∀ (F : Finset Γ)
      (A : Matrix (F × Fin k) (F × Fin k) ℂ),
      ENNReal.ofReal (schatten p (Matrix.of fun i j : F × Fin k =>
        m (i.1.val * j.1.val⁻¹) * A i j)) ≤ C * ENNReal.ofReal (schatten p A)), C

/-- Completely bounded Herz–Schur norm. -/
def schurCB {Γ : Subgroup (SL d)} (p : ℝ) (m : Γ → ℂ) : ℝ≥0∞ :=
  ⨆ k : ℕ, schur p m (k + 1)

/-- Extension constant in the normal matrix direction. -/
def extend {Γ : Subgroup (SL d)} (m : Γ → ℂ) (x : G Γ) : ℂ := m x.2

/-- Restriction to the embedded subgroup at matrix coordinate zero. -/
def restrictSymbol {Γ : Subgroup (SL d)} (M : G Γ → ℂ) (γ : Γ) : ℂ := M (0, γ)

/-- Theorem 1.1. Extension preserves ordinary and completely bounded norms.
The restriction image is exactly the Herz–Schur space with an attained quotient norm. -/
theorem exact_realization (hd : 2 ≤ d) (Γ : Subgroup (SL d))
    (hclosed : IsClosed (Γ : Set (SL d))) (hdisc : DiscreteTopology Γ)
    (p : ℝ) (hp : 1 < p) (m : Γ → ℂ) :
    (schur p m 1 < ⊤ →
      Symbol (extend m) ∧ fourier (ambient Γ) p (extend m) 1 = schur p m 1 ∧
      fourierCB (ambient Γ) p (extend m) = schurCB p m) ∧
    ((∃ M : G Γ → ℂ, Symbol M ∧ restrictSymbol M = m ∧ fourierCB (ambient Γ) p M < ⊤) ↔
      schurCB p m < ⊤) ∧
    (schurCB p m < ⊤ →
      Symbol (extend m) ∧ restrictSymbol (extend m) = m ∧
      fourierCB (ambient Γ) p (extend m) = schurCB p m ∧
      (⨅ M : G Γ → ℂ, ⨅ _ : Symbol M ∧ restrictSymbol M = m,
        fourierCB (ambient Γ) p M) = schurCB p m) := by
  sorry

/-- The upper triangular integral generator embedded in SL₂(ℝ). -/
def genA : SL 2 :=
  ⟨!![1, 2; 0, 1], by norm_num [Matrix.det_fin_two]⟩

/-- The lower triangular integral generator embedded in SL₂(ℝ). -/
def genB : SL 2 :=
  ⟨!![1, 0; 2, 1], by norm_num [Matrix.det_fin_two]⟩

/-- Evaluation of words in the indicated pair of integral generators. -/
def evaluateWord : FreeGroup Bool →* SL 2 :=
  FreeGroup.lift (fun b : Bool => if b then genA else genB)

/-- The subgroup generated by A and B, with its real matrix topology. -/
abbrev FreeSub := evaluateWord.range

/-- Reduced length in the indicated generating pair. -/
def wordLength (γ : FreeSub) : ℕ :=
  sInf {n | ∃ w : FreeGroup Bool, evaluateWord w = γ.val ∧ w.toWord.length = n}

/-- The single ambient phase used at all exponents. -/
def phase (x : G FreeSub) : ℂ := Complex.I ^ wordLength x.2

/-- The embedded copy at vector coordinate zero. -/
def embedded (γ : FreeSub) : G FreeSub := (0, γ)

/-- The group is a second-countable disjoint union of Euclidean charts. The
group operations are smooth in those charts, and Haar measure is two-sided. -/
def LieAndUnimodular (Γ : Subgroup (SL d)) : Prop :=
  DiscreteTopology Γ ∧ SecondCountableTopology (G Γ) ∧
  (∀ s t : Γ, ContDiff ℝ ∞ (fun x : V d × V d => (mulG (x.1, s) (x.2, t)).1)) ∧
  (∀ s : Γ, ContDiff ℝ ∞ (fun x : V d => (invG (x, s)).1)) ∧
  (∀ x : G Γ, MeasurePreserving (mulG x) (haar Γ) (haar Γ) ∧
    MeasurePreserving (fun y => mulG y x) (haar Γ) (haar Γ))

/-- Corollary 1.2. The explicit free pair gives a closed discrete copy in the
unimodular Lie group and one continuous symbol violating restriction for every p ≠ 2. -/
theorem failure :
    Function.Bijective evaluateWord.rangeRestrict ∧
    IsClosed (FreeSub : Set (SL 2)) ∧ LieAndUnimodular FreeSub ∧
    IsClosed (Set.range embedded) ∧ DiscreteTopology (Set.range embedded) ∧
    Function.Injective embedded ∧ (∀ s t, embedded (s * t) = mulG (embedded s) (embedded t)) ∧
    Symbol phase ∧ ∀ p : ℝ, 1 < p → p ≠ 2 →
      fourierCB (ambient FreeSub) p phase < ⊤ ∧
      fourier (discrete FreeSub) p (restrictSymbol phase) 1 = ⊤ := by
  sorry

/-- A symmetric relatively compact neighborhood basis, ordered by shrinking inclusion. -/
def LocalBasis (B : Set (Set (G FreeSub))) : Prop :=
  (∀ W ∈ B, W ∈ 𝓝 ((0, 1) : G FreeSub) ∧ MeasurableSet W ∧
    IsCompact (closure W) ∧ invG '' W = W) ∧
  (∀ U ∈ 𝓝 ((0, 1) : G FreeSub), ∃ W ∈ B, W ⊆ U)

/-- Proportion of a neighborhood remaining in the intersection of its conjugates. -/
def overlap (F : Set FreeSub) (W : Set (G FreeSub)) : ℝ :=
  let T := {x : G FreeSub | ∀ s ∈ F,
    mulG (embedded s⁻¹) (mulG x (embedded s)) ∈ W}
  (haar FreeSub T).toReal / (haar FreeSub W).toReal

/-- Supremum over neighborhood bases of the lower limit of the overlap ratios.
The inner supremum runs over eventual lower bounds for the shrinking sets. -/
def delta (F : Set FreeSub) : ℝ :=
  sSup {z | ∃ B, LocalBasis B ∧
    z = sSup {a : ℝ | ∃ U ∈ B, ∀ W ∈ B, W ⊆ U → a ≤ overlap F W}}

/-- Local restriction modulus on a set of group elements. -/
def modulus (U : Set FreeSub) : ℝ :=
  sInf {z | ∃ F : Set FreeSub, F.Finite ∧ F.Nonempty ∧ F ⊆ U ∧ z = Real.sqrt (delta F)}

/-- Proportion in the intersection of all left translates of a finite set. -/
def commonFraction (F U : Set FreeSub) : ℝ :=
  ({x : FreeSub | ∀ s ∈ F, s⁻¹ * x ∈ U}.ncard : ℝ) / U.ncard

/-- Growth ratio of a finite set under the inverse generating set. -/
def expansion (F U : Set FreeSub) : ℝ :=
  ({x : FreeSub | ∃ s ∈ F, s * x ∈ U}.ncard : ℝ) / U.ncard

/-- Closed word ball for the free generating pair. -/
def ball (R : ℕ) : Set FreeSub := {γ | wordLength γ ≤ R}

/-- Theorem 1.3. Both finite-set descriptions of the overlap agree, with
the exact ball values and the vanishing modulus for the entire free group. -/
theorem local_overlap :
    (∀ F : Set FreeSub, F.Finite → F.Nonempty →
      delta F = sSup {z | ∃ U : Set FreeSub, U.Finite ∧ U.Nonempty ∧ z = commonFraction F U} ∧
      delta F = (sInf {z | ∃ U : Set FreeSub, U.Finite ∧ U.Nonempty ∧ z = expansion F U})⁻¹) ∧
    (∀ R : ℕ, delta (ball R) = ((3 : ℝ) ^ R)⁻¹ ∧
      modulus (ball R) = (3 : ℝ) ^ (-(R : ℝ) / 2)) ∧ modulus Set.univ = 0 := by
  sorry

/-- The contragredient action on Fourier variables. -/
def beta {Γ : Subgroup (SL d)} (γ : Γ) (x : V d) : V d :=
  Matrix.transpose ((γ⁻¹).val : V d) * x

/-- The conull set of invertible real matrices. -/
def X (d : ℕ) : Set (V d) := {x | x.det ≠ 0}

/-- Lebesgue measure on a matrix subset viewed as a subtype. -/
def onSet (D : Set (V d)) : Measure D := (dx d).comap Subtype.val

/-- A positive Borel transversal with its exact orbit-coordinate measure isomorphism. -/
def Domain (Γ : Subgroup (SL d)) (D : Set (V d)) : Prop :=
  MeasurableSet D ∧ D ⊆ X d ∧ 0 < dx d D ∧ SigmaFinite (onSet D) ∧
  ∃ e : (D × Γ) ≃ᵐ (X d), (∀ x γ, (e (x, γ)).val = beta γ x.val) ∧
    MeasurePreserving e ((onSet D).prod (Measure.count : Measure Γ)) (onSet (X d))

/-- Lemma 2.1. The free dual action has a Borel fundamental domain of positive
sigma-finite measure with the prescribed measure-preserving parametrization. -/
theorem fundamental_domain (hd : 2 ≤ d) (Γ : Subgroup (SL d))
    (hclosed : IsClosed (Γ : Set (SL d))) (hdisc : DiscreteTopology Γ) :
    ∃ D, Domain Γ D := by
  sorry

section Fields

variable {Γ : Subgroup (SL d)} {D : Set (V d)} {k : ℕ}

/-- A fiber is the amplified Hilbert space over the counting measure on Γ. -/
abbrev FiberOp (Γ : Subgroup (SL d)) (k : ℕ) := Op (Measure.count : Measure Γ) k

/-- The coordinate unit vector in the amplified counting-measure fiber. -/
def unitVec (i : Γ × Fin k) : Hilbert (Measure.count : Measure Γ) k :=
  let u := fun j : Γ × Fin k => if j = i then (1 : ℂ) else 0
  if h : MemLp u 2 (ampMeasure (Measure.count : Measure Γ) k) then h.toLp u else 0

/-- Scalar matrix coefficient of a fiber operator in the canonical basis. -/
def entry (A : FiberOp Γ k) (i j : Γ × Fin k) : ℂ :=
  A (unitVec j) i

/-- Trace on the positive cone, summing over both group and matrix labels. -/
def traceFiber (A : FiberOp Γ k) : ℝ≥0∞ :=
  ∑' i : Γ × Fin k, ENNReal.ofReal (entry A i i).re

/-- Essentially bounded weakly measurable operator fields. -/
def BoundedField (D : Set (V d)) (F : D → FiberOp Γ k) : Prop :=
  (∀ i j, AEMeasurable (fun x => entry (F x) i j) (onSet D)) ∧
  ∃ C : ℝ, ∀ᵐ x ∂onSet D, ‖F x‖ ≤ C

/-- The integral of the p-th power of the unnormalized fiber Schatten norm,
raised to the reciprocal power. -/
def fieldNorm (D : Set (V d)) (p : ℝ) (F : D → FiberOp Γ k) : ℝ≥0∞ :=
  (∫⁻ x, traceFiber (modulusPower (F x) p) ∂onSet D) ^ (1 / p)

/-- The transformed coordinates (x,t,r), including the redundant representation label r. -/
def orbitMeasure (Γ : Subgroup (SL d)) (D : Set (V d)) : Measure (D × Γ × Γ) :=
  (onSet D).prod ((Measure.count : Measure Γ).prod (Measure.count : Measure Γ))

/-- A unitary identifying the regular representation space with the orbit coordinates. -/
abbrev OrbitUnitary (Γ : Subgroup (SL d)) (D : Set (V d)) (k : ℕ) :=
  Hilbert (haar Γ) k ≃ₗᵢ[ℂ] Hilbert (orbitMeasure Γ D) k

/-- The Fourier character with the trace pairing and the negative 2π convention. -/
def character (v ξ : V d) : ℂ :=
  Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * Complex.ofReal (Matrix.trace (Matrix.transpose v * ξ)))

/-- The specified partial Fourier transform in coordinates ξ = βₜx and η = tr.
Its action on continuous compactly supported representatives fixes the unitary. -/
def FourierCoordinates (U : OrbitUnitary Γ D k) : Prop :=
  ∀ (h : Hilbert (haar Γ) k) (f : G Γ × Fin k → ℂ),
    Continuous f → HasCompactSupport f → (h : G Γ × Fin k → ℂ) =ᵐ[ampMeasure (haar Γ) k] f →
    ∀ᵐ z ∂ampMeasure (orbitMeasure Γ D) k,
      U h z = ∫ v, character v (beta z.1.2.1 z.1.1.val) *
        f ((v, z.1.2.1 * z.1.2.2), z.2) ∂dx d

/-- The conjugated operator acts by the field on the t and matrix indices and
keeps the multiplicity label r fixed. -/
def Represents (U : OrbitUnitary Γ D k) (A : Op (haar Γ) k) (F : D → FiberOp Γ k) : Prop :=
  ∀ h : Hilbert (haar Γ) k, ∀ᵐ z ∂ampMeasure (orbitMeasure Γ D) k,
    U (A h) z = ∑' j : Γ × Fin k, entry (F z.1.1) (z.1.2.1, z.2) j *
      U h ((z.1.1, j.1, z.1.2.2), j.2)

/-- Surjective correspondence of bounded algebras under Fourier coordinates,
with exact positive traces and all finite-p norms before completion. -/
def TraceModel (U : OrbitUnitary Γ D k) : Prop :=
  FourierCoordinates U ∧
  (∀ A : Op (haar Γ) k, InVN (ambient Γ) A ↔
    ∃ F : D → FiberOp Γ k, BoundedField D F ∧ Represents U A F) ∧
  (∀ F : D → FiberOp Γ k, BoundedField D F →
    ∃ A : Op (haar Γ) k, InVN (ambient Γ) A ∧ Represents U A F) ∧
  ∀ (A : Op (haar Γ) k) (F : D → FiberOp Γ k),
    InVN (ambient Γ) A → BoundedField D F → Represents U A F →
      (A.IsPositive →
        plancherel (ambient Γ) A = ∫⁻ x, traceFiber (F x) ∂onSet D) ∧
      ∀ p : ℝ, 1 ≤ p → lp (ambient Γ) p A = fieldNorm D p F

/-- A Cauchy sequence of bounded finite-p elements of the amplified group algebra.
Such sequences modulo null differences give its tracial Lᵖ completion. -/
def GroupSequence (Γ : Subgroup (SL d)) (p : ℝ) (A : ℕ → Op (haar Γ) k) : Prop :=
  (∀ n, InVN (ambient Γ) (A n) ∧ lp (ambient Γ) p (A n) < ⊤) ∧
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
    lp (ambient Γ) p (A m - A n) < ENNReal.ofReal ε

/-- A Cauchy sequence in the dense bounded part of the Bochner Lᵖ space of
Schatten fields, using the integrated Schatten distance. -/
def FieldSequence (D : Set (V d)) (p : ℝ) (F : ℕ → D → FiberOp Γ k) : Prop :=
  (∀ n, BoundedField D (F n) ∧ fieldNorm D p (F n) < ⊤) ∧
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
    fieldNorm D p (F m - F n) < ENNReal.ofReal ε

/-- The map on completions, expressed on Cauchy representatives. It is onto
and preserves distances of arbitrary representatives, including zero distance. -/
def CompleteIsometry (U : OrbitUnitary Γ D k) (p : ℝ) : Prop :=
  (∀ A : ℕ → Op (haar Γ) k, GroupSequence Γ p A →
    ∃ F : ℕ → D → FiberOp Γ k, FieldSequence D p F ∧ ∀ n, Represents U (A n) (F n)) ∧
  (∀ F : ℕ → D → FiberOp Γ k, FieldSequence D p F →
    ∃ A : ℕ → Op (haar Γ) k, GroupSequence Γ p A ∧ ∀ n, Represents U (A n) (F n)) ∧
  ∀ (A B : ℕ → Op (haar Γ) k) (F J : ℕ → D → FiberOp Γ k),
    GroupSequence Γ p A → GroupSequence Γ p B → FieldSequence D p F → FieldSequence D p J →
    (∀ n, Represents U (A n) (F n)) → (∀ n, Represents U (B n) (J n)) →
    limUnder atTop (fun n => lp (ambient Γ) p (A n - B n)) =
      limUnder atTop (fun n => fieldNorm D p (F n - J n))

/-- Proposition 3.1. Every positive matrix amplification of the orbit isomorphism
preserves the Plancherel trace and identifies the complete Lᵖ spaces isometrically
for each finite real p at least one. -/
theorem trace_identification (hd : 2 ≤ d) (Γ : Subgroup (SL d))
    (hclosed : IsClosed (Γ : Set (SL d))) (hdisc : DiscreteTopology Γ)
    (D : Set (V d)) (hD : Domain Γ D) (k : ℕ) (hk : 1 ≤ k) :
    ∃ U : OrbitUnitary Γ D k, TraceModel U ∧ ∀ p : ℝ, 1 ≤ p → CompleteIsometry U p := by
  sorry

end Fields

/-- Finite nonnegative constants for completely bounded restriction to Γ. -/
def restrictionBounds (Γ : Subgroup (SL d)) (p : ℝ) : Set ℝ≥0∞ :=
  {C | C < ⊤ ∧ ∀ M : G Γ → ℂ, Symbol M → fourierCB (ambient Γ) p M < ⊤ →
    fourierCB (discrete Γ) p (restrictSymbol M) ≤ C * fourierCB (ambient Γ) p M}

/-- Finite nonnegative constants in the reverse Fourier–Schur estimate on Γ. -/
def reverseBounds (Γ : Subgroup (SL d)) (p : ℝ) : Set ℝ≥0∞ :=
  {C | C < ⊤ ∧ ∀ m : Γ → ℂ, schurCB p m < ⊤ →
    fourierCB (discrete Γ) p m ≤ C * schurCB p m}

/-- Remark 4.1. The two estimates have the same admissible and optimal constants
for the pairs of Theorem 1.1. -/
theorem remark_4_1 (hd : 2 ≤ d) (Γ : Subgroup (SL d))
    (hclosed : IsClosed (Γ : Set (SL d))) (hdisc : DiscreteTopology Γ)
    (p : ℝ) (hp : 1 < p) :
    restrictionBounds Γ p = reverseBounds Γ p ∧
      sInf (restrictionBounds Γ p) = sInf (reverseBounds Γ p) := by
  sorry

end PalomarR407
