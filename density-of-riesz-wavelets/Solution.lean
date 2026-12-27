module
public import Mathlib
public import R157.AllPublicV2Audit
public import R157.ActualActiveTranslateBound
@[expose] public section

/-! Independent mathematical comparison statements for Hexagon 2612.07145v2.
The operators below are defined using ordinary Hilbert spaces, the actual Fourier
transform, and the affine formula in the article. No proof library is imported. -/

namespace PalomarR157
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal lp BigOperators ComplexConjugate
noncomputable section

abbrev X (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev ZVec (d : ℕ) := Fin d → ℤ
abbrev Aut (d : ℕ) := X d ≃L[ℝ] X d
abbrev L2 (d : ℕ) := Lp ℂ 2 (volume : Measure (X d))
abbrev RealL2 (d : ℕ) := Lp ℝ 2 (volume : Measure (X d))
abbrev WaveIndex (d : ℕ) := ℤ × ZVec d
abbrev MultiIndex (d m : ℕ) := WaveIndex d × Fin m
abbrev CX (d : ℕ) := EuclideanSpace ℂ (Fin d)

def latticeVec {d : ℕ} (k : ZVec d) : X d :=
  WithLp.toLp 2 fun i => (k i : ℝ)

def detAbs {d : ℕ} (A : Aut d) : ℝ :=
  |LinearMap.det A.toLinearEquiv.toLinearMap|

def complexification {d : ℕ} (A : Aut d) : CX d →L[ℂ] CX d :=
  Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
    (((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm A.toContinuousLinearMap).map
      Complex.ofRealHom)

def Expansive {d : ℕ} (A : Aut d) : Prop :=
  ∀ lam ∈ spectrum ℂ (complexification A), 1 < ‖lam‖

def Fourier (d : ℕ) : L2 d ≃ₗᵢ[ℂ] L2 d :=
  MeasureTheory.Lp.fourierTransformₗᵢ (X d) ℂ

def RealValued {d : ℕ} (f : L2 d) : Prop :=
  ∀ᵐ x ∂(volume : Measure (X d)), conj (f x) = f x

def ConjugateSymmetric {d : ℕ} (f : X d → ℂ) : Prop :=
  ∀ x, f (-x) = conj (f x)

def CompactBoundedAnnulus {d : ℕ} (F : L2 d) : Prop :=
  ∃ f : X d → ℂ, Measurable f ∧ F =ᵐ[volume] f ∧
    ∃ a b M : ℝ, 0 < a ∧ (∀ x, ‖f x‖ ≤ M) ∧
      ∀ x, ¬ (a ≤ ‖x‖ ∧ ‖x‖ ≤ b) → f x = 0

/- Equality of an actual Hilbert-space atom with the prescribed affine formula. -/
def Atom {d : ℕ} (A M : Aut d) (j : ℤ) (k : ZVec d) (g h : L2 d) : Prop :=
  h =ᵐ[volume] (fun x => (Real.sqrt (detAbs A ^ j) : ℂ) *
    g ((A ^ j) x - M (latticeVec k)))

def RieszWavelet {d : ℕ} (A M : Aut d) (g : L2 d) : Prop :=
  ∃ S : ℓ²(WaveIndex d, ℂ) ≃L[ℂ] L2 d,
    ∀ v : WaveIndex d, Atom A M v.1 v.2 g (S (lp.single 2 v 1))

def RieszMultiwavelet {d m : ℕ} (A : Aut d) (g : Fin m → L2 d) : Prop :=
  ∃ S : ℓ²(MultiIndex d m, ℂ) ≃L[ℂ] L2 d,
    ∀ v : MultiIndex d m, Atom A 1 v.1.1 v.1.2 (g v.2) (S (lp.single 2 v 1))

/- Theorem 1.1: Riesz-wavelet generators are dense for each prescribed expansive
real dilation and each prescribed full lattice, with compact annular spectrum
and the real-valued option. -/

/- Theorem 4.2: all countably many weighted spectral Lp errors tend to zero
for the same sequence. The weight measures are locally finite densities. -/

structure Reference (d : ℕ) (A : Aut d) (m : ℕ) where
  ψ : Fin m → L2 d
  basis : HilbertBasis (MultiIndex d m) ℂ (L2 d)
  atom : ∀ v : MultiIndex d m, Atom A 1 v.1.1 v.1.2 (ψ v.2) (basis v)

def IntegerDilation {d : ℕ} (A : Aut d) (M : Matrix (Fin d) (Fin d) ℤ) : Prop :=
  ∀ x : X d, ∀ i : Fin d, A x i = ∑ j : Fin d, (M i j : ℝ) * x j

def PositiveDetail {d m : ℕ} {A : Aut d} (R : Reference d A m) (f : L2 d) : Prop :=
  ∀ v : MultiIndex d m, v.1.1 < 0 → R.basis.repr f v = 0

def FinitePositiveDetail {d m : ℕ} {A : Aut d} (R : Reference d A m)
    (l : ℕ) (f : L2 d) : Prop :=
  ∀ v : MultiIndex d m, ¬ (0 ≤ v.1.1 ∧ v.1.1 ≤ (l : ℤ)) → R.basis.repr f v = 0

def RealAtom {d : ℕ} (A : Aut d) (j : ℤ) (k : ZVec d) (g h : RealL2 d) : Prop :=
  h =ᵐ[volume] (fun x => Real.sqrt (detAbs A ^ j) * g ((A ^ j) x - latticeVec k))

def RealRieszMultiwavelet {d m : ℕ} (A : Aut d) (g : Fin m → RealL2 d) : Prop :=
  ∃ S : ℓ²(MultiIndex d m, ℝ) ≃L[ℝ] RealL2 d,
    ∀ v : MultiIndex d m, RealAtom A v.1.1 v.1.2 (g v.2) (S (lp.single 2 v 1))

/- The complexification relation between real and complex Hilbert L2 classes,
specified by pointwise equality almost everywhere rather than a supplied map. -/
def Complexifies {d : ℕ} (f : RealL2 d) (g : L2 d) : Prop :=
  g =ᵐ[volume] fun x => (f x : ℂ)

def RealPositiveDetail {d m : ℕ} {A : Aut d} (R : Reference d A m) (f : RealL2 d) : Prop :=
  ∃ g : L2 d, Complexifies f g ∧ PositiveDetail R g

def RealFinitePositiveDetail {d m : ℕ} {A : Aut d} (R : Reference d A m)
    (l : ℕ) (f : RealL2 d) : Prop :=
  ∃ g : L2 d, Complexifies f g ∧ FinitePositiveDetail R l g

/- Theorem 5.1, the complex Hilbert tuple formulation and finite-level variant. -/

/- Theorem 5.1, real-valued generators in genuine real Hilbert space. -/

abbrev Channel (m : ℕ) := EuclideanSpace ℂ (Fin m)
def columnUnit (m : ℕ) (i : Fin m) : Channel m := EuclideanSpace.basisFun (Fin m) ℂ i

/- H² matrix coefficient data are precisely square-summable columns. -/
structure MatrixH2 (m n : ℕ) where
  coeff : ℕ → Channel n →L[ℂ] Channel m
  summableEnergy : Summable (fun j => ∑ β : Fin n, ‖coeff j (columnUnit n β)‖ ^ 2)

def symbol {m n : ℕ} (P : MatrixH2 m n) (z : ℂ) : Channel n →L[ℂ] Channel m :=
  ∑' j : ℕ, z^j • P.coeff j

def symbolSup {m n : ℕ} (P : MatrixH2 m n) : ℝ :=
  sSup {v : ℝ | ∃ z : ℂ, ‖z‖ < 1 ∧ v = ‖symbol P z‖}

def determinant {m : ℕ} (P : MatrixH2 m m) (z : ℂ) : ℂ := (symbol P z).det

def columnMatrix {m n : ℕ} (B : Channel n →L[ℂ] Channel m) : Matrix (Fin m) (Fin n) ℂ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℂ).toBasis B.toLinearMap

def hardyDistance {m n : ℕ} (P Q : MatrixH2 m n) : ℝ :=
  Real.sqrt (∑' v : ℕ × Fin n, ‖(P.coeff v.1 - Q.coeff v.1) (columnUnit n v.2)‖^2)

def hardyNorm {m n : ℕ} (P : MatrixH2 m n) : ℝ :=
  Real.sqrt (∑' v : ℕ × Fin n, ‖P.coeff v.1 (columnUnit n v.2)‖^2)

def Polynomial {m n : ℕ} (P : MatrixH2 m n) : Prop := ∃ N : ℕ, ∀ j ≥ N, P.coeff j = 0

def Constant {m n : ℕ} (P : MatrixH2 m n) : Prop := ∀ j : ℕ, 0 < j → P.coeff j = 0

/- Literal zero-translation synthesis series of the reference affine basis. -/
def generator {d m n : ℕ} {A : Aut d} (R : Reference d A m)
    (P : MatrixH2 m n) (β : Fin n) : L2 d :=
  ∑' v : ℕ × Fin m, P.coeff v.1 (columnUnit n β) v.2 • R.basis ((v.1,0),v.2)

def HardyFrame {d m n : ℕ} {A : Aut d} (R : Reference d A m) (P : MatrixH2 m n) : Prop :=
  ∃ S : ℓ²(MultiIndex d n, ℂ) →L[ℂ] L2 d,
    (∀ v : MultiIndex d n, Atom A 1 v.1.1 v.1.2 (generator R P v.2) (S (lp.single 2 v 1))) ∧
    Function.Surjective S

def HardyParseval {d m n : ℕ} {A : Aut d} (R : Reference d A m) (P : MatrixH2 m n) : Prop :=
  ∃ S : ℓ²(MultiIndex d n, ℂ) →L[ℂ] L2 d,
    (∀ v : MultiIndex d n, Atom A 1 v.1.1 v.1.2 (generator R P v.2) (S (lp.single 2 v 1))) ∧
    ∀ y : L2 d, ‖S.adjoint y‖ = ‖y‖

def RowLower {m n : ℕ} (P : MatrixH2 m n) : Prop :=
  ∃ C lam : ℝ, 0 ≤ C ∧ 0 < lam ∧
    (∀ z : ℂ, ‖z‖ < 1 → ‖symbol P z‖ ≤ C) ∧
    ∀ z : ℂ, ‖z‖ < 1 → ((symbol P z).comp (symbol P z).adjoint -
      (lam : ℂ) • (1 : Channel m →L[ℂ] Channel m)).IsPositive

def BoundedInverse {m : ℕ} (P : MatrixH2 m m) : Prop :=
  ∃ Q : MatrixH2 m m, ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
    (∀ z : ℂ, ‖z‖ < 1 → ‖symbol P z‖ ≤ C) ∧
    (∀ z : ℂ, ‖z‖ < 1 → ‖symbol Q z‖ ≤ D) ∧
    ∀ z : ℂ, ‖z‖ < 1 → symbol P z * symbol Q z = 1 ∧ symbol Q z * symbol P z = 1

/- Theorem 6.1, arbitrary rectangular bounded frame criterion. -/

/- The square case includes bounded analytic inversion and actual Riesz synthesis. -/

/- The exact optimal squared bounds in the square Hardy criterion. -/

def DeterminantAllowed {m : ℕ} (P : MatrixH2 m m) : Prop :=
  EqOn (determinant P) 0 (ball 0 1) ∨ ∀ z ∈ ball (0:ℂ) 1, determinant P z ≠ 0

/- Theorem 6.2, square closure and polynomial density in the exact H² topology. -/

/- Theorem 6.2, every genuinely rectangular tuple with n>m. -/

/- Appending columns preserves every original coefficient, at all degrees.
The right columns represent the added generators. -/
def Appended {m n q : ℕ} (P : MatrixH2 m n) (Q : MatrixH2 m q)
    (B : MatrixH2 m (n+q)) : Prop :=
  (∀ j : ℕ, ∀ α : Fin n, B.coeff j (columnUnit (n+q) (α.castAdd q)) =
    P.coeff j (columnUnit n α)) ∧
  (∀ j : ℕ, ∀ α : Fin q, B.coeff j (columnUnit (n+q) (α.natAdd n)) =
    Q.coeff j (columnUnit q α))

def Defect {m n : ℕ} (P : MatrixH2 m n) (z : ℂ) : ℕ :=
  m - (columnMatrix (symbol P z)).rank

/- Proposition 6.3: ordinary completion has attained closed-disk defect,
and the added polynomial columns can be arbitrarily small. -/

/- Proposition 6.3, literal analytic extension near the closed disk. -/

/- Proposition 6.3, Parseval completion requires constant coefficients and a
positive semidefinite row defect; its optimal number is the residual rank. -/

abbrev ScalarH2 := ℓ²(ℕ, ℂ)
def scalarSymbol (a : ScalarH2) (z : ℂ) : ℂ := ∑' j : ℕ, z^j * a j
def ZeroFree (a : ScalarH2) : Prop := ∀ z ∈ ball (0 : ℂ) 1, scalarSymbol a z ≠ 0
def coeffSup (j : ℕ) : ℝ := sSup {v : ℝ | ∃ a : ScalarH2,
  ‖a‖ ≤ 1 ∧ ZeroFree a ∧ v = ‖a j‖}

/- Corollary 6.4, distance from the physical shifted reference generator. -/

/- Corollary 6.4, exact coefficient distance for each positive index and
the explicit first distance. -/

/- The tile construction is entirely on Euclidean frequency space.
Its two pieces are defined by a concrete countable set revelation. -/
def residue {d : ℕ} (x : X d) : X d :=
  x - latticeVec (fun i => ⌊x i + 1/2⌋)

def openCube (d : ℕ) : Set (X d) := {x | ∀ i, -1/2 < x i ∧ x i < 1/2}
def badBoundary (d : ℕ) : Set (X d) := ⋃ i : Fin d, ⋃ k : ℤ, {x | x i = (k:ℝ)/2}
abbrev FrequencyAction (d : ℕ) := Bool ⊕ (ZVec d ⊕ Unit)
def freqAction {d : ℕ} (B : Aut d) : FrequencyAction d → X d → X d
  | .inl true => B
  | .inl false => B.symm
  | .inr (.inl k) => fun x => x + latticeVec k
  | .inr (.inr _) => Neg.neg

def freqWord {d : ℕ} (B : Aut d) : List (FrequencyAction d) → X d → X d
  | [] => id
  | a::w => freqAction B a ∘ freqWord B w

def goodFrequency {d : ℕ} (B : Aut d) : Set (X d) :=
  ⋂ w : List (FrequencyAction d), (freqWord B w) ⁻¹' (badBoundary d)ᶜ

def goodCube {d : ℕ} (B : Aut d) : Set (X d) := goodFrequency B ∩ openCube d

structure Dilation (d : ℕ) where
  B : Aut (d+1)
  N : ℕ
  positive : 0 < N
  contracts : ∀ x : X (d+1), ‖((B⁻¹)^N) x‖ ≤ ‖x‖/2

def adaptedNorm {d : ℕ} (D : Dilation d) (x : X (d+1)) : ℝ :=
  ∑ i ∈ Finset.range D.N, ‖((D.B⁻¹)^i) x‖
def adaptedRate {d : ℕ} (D : Dilation d) : ℝ :=
  1 - 1 / (2 * ∑ i ∈ Finset.range D.N, ‖((D.B⁻¹)^i : Aut (d+1)).toContinuousLinearMap‖)
def shell {d : ℕ} (D : Dilation d) : Set (X (d+1)) :=
  {x | 1 ≤ adaptedNorm D x ∧ adaptedNorm D (D.B⁻¹ x) < 1}
def goodShell {d : ℕ} (D : Dilation d) : Set (X (d+1)) := goodFrequency D.B ∩ shell D

def farRepresentative {d : ℕ} (k : ZVec (d+1)) (x : X (d+1)) : X (d+1) :=
  if 0 < x 0 then x + latticeVec k else x + latticeVec (-k)

structure Tile (d : ℕ) (D : Dilation d) where
  p : ℕ
  r : ℕ
  p_pos : 0 < p
  r_pos : 0 < r
  k : ZVec (d+1)
  smallDiameter : ∀ x ∈ (D.B⁻¹ ^ r) '' shell D,
    ∀ y ∈ (D.B⁻¹ ^ r) '' shell D, dist x y < 1
  farPlacement : ∀ q ∈ goodCube D.B, farRepresentative k q ∈ (D.B ^ p) '' goodShell D

def lowMap {d : ℕ} {D : Dilation d} (T : Tile d D) (x : X (d+1)) : X (d+1) :=
  residue ((D.B⁻¹ ^ T.r) x)
def highMap {d : ℕ} {D : Dilation d} (T : Tile d D) (x : X (d+1)) : X (d+1) :=
  (D.B⁻¹ ^ T.p) (farRepresentative T.k x)
def lowStage {d : ℕ} {D : Dilation d} (T : Tile d D) : ℕ → Set (X (d+1))
  | 0 => goodShell D \ highMap T '' goodCube D.B
  | j+1 => highMap T '' (lowMap T '' lowStage T j)

def lowRegion {d : ℕ} {D : Dilation d} (T : Tile d D) : Set (X (d+1)) :=
  ⋃ j : ℕ, lowStage T j
def lowTile {d : ℕ} {D : Dilation d} (T : Tile d D) : Set (X (d+1)) :=
  (D.B⁻¹ ^ T.r) '' lowRegion T
def highTile {d : ℕ} {D : Dilation d} (T : Tile d D) : Set (X (d+1)) :=
  farRepresentative T.k '' (goodCube D.B \ lowMap T '' lowRegion T)
def waveletTile {d : ℕ} {D : Dilation d} (T : Tile d D) : Set (X (d+1)) :=
  lowTile T ∪ highTile T
def deletedFrequency {d : ℕ} {D : Dilation d} (T : Tile d D) : Set (X (d+1)) :=
  (⋃ q : ℕ, (D.B⁻¹ ^ (q+1)) '' waveletTile T) ∪
    residue ⁻¹' (residue '' lowTile T)

/- Lemma 2.1, genuine symmetric double tile, unique residue and dilation
representatives, escape at every nonnegative scale and actual small cut. -/

structure CutData {d : ℕ} {D : Dilation d} (T : Tile d D) where
  h : X (d+1) → ℂ
  hMeasurable : Measurable h
  K : Set (X (d+1))
  KMeasurable : MeasurableSet K
  R : ℝ
  M : ℝ
  Rpos : 0 < R
  Mnonneg : 0 ≤ M
  KBound : ∀ x ∈ K, ‖x‖ ≤ R
  hBound : ∀ x, ‖h x‖ ≤ M
  hSupport : ∀ x ∉ K, h x = 0
  n : ℕ
  N : ℕ
  nLarge : R + 1 ≤ n
  finiteLevels : ∀ l : ℕ, N < l → Disjoint ((D.B ^ l) '' lowTile T) K
  escape : ∀ j : ℕ, Disjoint ((D.B ^ j) '' highTile T) K
  negativeZero : ∀ q : ℕ, ∀ w ∈ waveletTile T, h ((D.B⁻¹ ^ (q+1)) w) = 0
  lowZero : ∀ w ∈ lowTile T, h w = 0
  residueZero : ∀ x, residue x ∈ residue '' lowTile T → h x = 0

/- The frequency-space affine atom, with normalized Jacobian and actual
characters on the unit torus. This is the Fourier form of translated dilations. -/
def FrequencyAtom {d : ℕ} (B : Aut d) (j : ℤ) (k : ZVec d) (F G : L2 d) : Prop :=
  G =ᵐ[volume] fun x => (Real.sqrt ((detAbs B)^(-j)) : ℂ) *
    F ((B ^ (-j)) x) *
      UnitAddTorus.mFourier k (fun i => (((B ^ (-j)) x i : ℝ) : UnitAddCircle))

def latticeBox (d n : ℕ) : Finset (ZVec d) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(n:ℤ)) (n:ℤ))

/- The manuscript's C_K counts exactly the integer translates of the
half-open fundamental cube that have nonempty intersection with K. The box
is merely a finite enumeration bound and contributes no unused translates. -/
def centeredCube (d : ℕ) : Set (X d) := {x | ∀ i, -1/2 ≤ x i ∧ x i < 1/2}
def meetingTranslations {d : ℕ} (K : Set (X d)) (n : ℕ) : Finset (ZVec d) := by
  classical
  exact (latticeBox d n).filter (fun k =>
    (K ∩ (fun x : X d => x+latticeVec k) '' centeredCube d).Nonempty)

/- The finite enumeration includes every and only the true meeting translates. -/

def lowerFactor (β δ : ℝ) : ℝ := (Real.sqrt (β^2 + 4*δ^2) - β)/2
def upperFactor (β δ : ℝ) : ℝ := (Real.sqrt (β^2 + 4*δ^2) + β)/2

abbrev Coefficients (d : ℕ) := ℓ²(WaveIndex d, ℂ)

/- The cut synthesis is represented in actual coefficient space by first
synthesizing the reference tile atoms with a unitary U. A bounded endomorphism
N of coefficient space synthesizes the edited h via U ∘ N. -/
def CutSynthesis {d : ℕ} {D : Dilation d} {T : Tile d D} (P : CutData T)
    (F Ψ : L2 (d+1)) (U : Coefficients (d+1) ≃ₗᵢ[ℂ] L2 (d+1))
    (N : Coefficients (d+1) →L[ℂ] Coefficients (d+1)) : Prop :=
  F =ᵐ[volume] P.h ∧ Ψ =ᵐ[volume] (waveletTile T).indicator (fun _ => (1:ℂ)) ∧
  (∀ v : WaveIndex (d+1), FrequencyAtom D.B v.1 v.2 Ψ (U (lp.single 2 v 1))) ∧
  (∀ v : WaveIndex (d+1), FrequencyAtom D.B v.1 v.2 F (U (N (lp.single 2 v 1))))

/- Proposition 3.1: true reference and cut synthesis, and actual nilpotence.
No existence of an abstract square-zero operator is assumed. -/

/- Proposition 4.1: exact optimal Riesz bounds and the annular bound for
the very same cut endomorphism. The nilpotence is again an output. -/

private lemma source_atom_iff {d : ℕ} (A M : Aut (d+1)) (j : ℤ) (k : ZVec (d+1))
    (f g : L2 (d+1)) :
    Atom A M j k f g ↔ g = R157.sourceLatticeAffine A M j k f := by
  constructor
  · intro H
    apply Lp.ext
    exact H.trans (R157.sourceLatticeAffine_ae A M j k f).symm
  · rintro rfl
    exact R157.sourceLatticeAffine_ae A M j k f

private lemma standard_atom_iff {d : ℕ} (A : Aut (d+1)) (j : ℤ) (k : ZVec (d+1))
    (f g : L2 (d+1)) :
    Atom A 1 j k f g ↔ g = R157.actualSpatialAffine A j (-k) f := by
  have H : Atom A 1 j k f (R157.actualSpatialAffine A j (-k) f) := by
    have hh := R157.actualSpatialAffine_ae A j (-k) f
    rw [R157.latticeVec_neg] at hh
    unfold Atom
    exact hh.trans (Filter.Eventually.of_forall fun x => by simp only [sub_eq_add_neg] <;> rfl)
  exact ⟨fun h=>Lp.ext (h.trans H.symm),fun h=>h.symm ▸ H⟩

private lemma wavelet_iff {d : ℕ} (A M : Aut (d+1)) (g : L2 (d+1)) :
    RieszWavelet A M g ↔ R157.SourceLatticeRieszWavelet A M g := by
  constructor <;> rintro ⟨S,hS⟩ <;> refine ⟨S,?_⟩
  · intro v
    exact (source_atom_iff A M v.1 v.2 g _).1 (hS v)
  · intro v
    exact (source_atom_iff A M v.1 v.2 g _).2 (hS v)

private lemma multiwavelet_iff {d m : ℕ} (A : Aut (d+1)) (g : Fin m → L2 (d+1)) :
    RieszMultiwavelet A g ↔ R157.SourceRieszMultiwavelet A g := by
  constructor <;> rintro ⟨S,hS⟩ <;> refine ⟨S,?_⟩
  · intro v
    exact (standard_atom_iff A v.1.1 v.1.2 (g v.2) _).1 (hS v)
  · intro v
    exact (standard_atom_iff A v.1.1 v.1.2 (g v.2) _).2 (hS v)

private lemma real_iff {d : ℕ} (g : L2 (d+1)) : RealValued g ↔ R157.realLp g :=
  (R157.realLp_iff_ae g).symm

private def sourceReference {d m : ℕ} {A : Aut (d+1)} (R : Reference (d+1) A m) :
    R157.SourceReferenceMultiwavelet A m where
  psi := R.ψ
  basis := R.basis
  atom := fun v => (standard_atom_iff A v.1.1 v.1.2 (R.ψ v.2) _).1 (R.atom v)

private lemma real_multiwavelet_iff {d m : ℕ} (A : Aut (d+1))
    (g : Fin m → RealL2 (d+1)) :
    RealRieszMultiwavelet A g ↔ R157.RealSourceRieszMultiwavelet A g := by
  have H (v : MultiIndex (d+1) m) :
      RealAtom A v.1.1 v.1.2 (g v.2) (R157.actualRealSpatialAffine A v.1.1 (-v.1.2) (g v.2)) := by
    have hh := R157.actualRealSpatialAffine_ae A v.1.1 (-v.1.2) (g v.2)
    rw [R157.latticeVec_neg] at hh
    unfold RealAtom
    exact hh.trans (Filter.Eventually.of_forall fun x => by simp only [sub_eq_add_neg] <;> rfl)
  constructor <;> rintro ⟨S,hS⟩ <;> refine ⟨S,?_⟩
  · intro v
    exact Lp.ext ((hS v).trans (H v).symm)
  · intro v
    rw [hS]
    exact H v

private lemma complexifies_iff {d : ℕ} (f : RealL2 (d+1)) (g : L2 (d+1)) :
    Complexifies f g ↔ g = R157.actualRealL2Embed (d+1) f :=
  ⟨fun H=>Lp.ext (H.trans (R157.actualRealL2Embed_ae f).symm),
   fun H=>H.symm ▸ R157.actualRealL2Embed_ae f⟩

private lemma real_detail_iff {d m : ℕ} {A : Aut (d+1)}
    (R : Reference (d+1) A m) (f : RealL2 (d+1)) :
    RealPositiveDetail R f ↔
    R157.sourcePositiveDetail (sourceReference R) (R157.actualRealL2Embed (d+1) f) := by
  constructor
  · rintro ⟨g,hg,hD⟩
    rw [←(complexifies_iff f g).1 hg]
    exact hD
  · intro H
    exact ⟨_,R157.actualRealL2Embed_ae f,H⟩

private lemma real_finite_iff {d m : ℕ} {A : Aut (d+1)}
    (R : Reference (d+1) A m) (l : ℕ) (f : RealL2 (d+1)) :
    RealFinitePositiveDetail R l f ↔
    R157.sourceFinitePositiveDetail (sourceReference R) l (R157.actualRealL2Embed (d+1) f) := by
  constructor
  · rintro ⟨g,hg,hD⟩
    rw [←(complexifies_iff f g).1 hg]
    exact hD
  · intro H
    exact ⟨_,R157.actualRealL2Embed_ae f,H⟩


private def srcHardy {m n : ℕ} (P : MatrixH2 m n) : R157.HardyMatrixData m n :=
  ⟨P.coeff,P.summableEnergy⟩
private def fromHardy {m n : ℕ} (P : R157.HardyMatrixData m n) : MatrixH2 m n :=
  ⟨P.coeff,P.H2⟩

private lemma generator_eq {d m n : ℕ} {A : Aut (d+1)} (R : Reference (d+1) A m)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hA : IntegerDilation A M)
    (P : MatrixH2 m n) (β : Fin n) :
    generator R P β = R157.sourceHardyGenerator (sourceReference R) (srcHardy P) β := by
  unfold generator
  have H:=R157.actual_source_hardy_generator_series (sourceReference R) M hA (srcHardy P) β
  have he (v : ℕ × Fin m) :
      R.basis (((v.1:ℤ),0),v.2) = R157.actualSpatialAffine A v.1 0 (R.ψ v.2) := by
    simpa [sourceReference] using (sourceReference R).atom (((v.1:ℤ),0),v.2)
  simpa only [he,srcHardy,columnUnit,R157.channelBasis,sourceReference] using H.tsum_eq

private lemma hardy_frame_iff {d m n : ℕ} {A : Aut (d+1)} (R : Reference (d+1) A m)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hA : IntegerDilation A M)
    (P : MatrixH2 m n) :
    HardyFrame R P ↔ R157.SourceHardyFrame (sourceReference R) (srcHardy P) := by
  unfold HardyFrame R157.SourceHardyFrame
  simp only [standard_atom_iff,generator_eq R M hA P]

private lemma hardy_riesz_iff {d m n : ℕ} {A : Aut (d+1)} (R : Reference (d+1) A m)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hA : IntegerDilation A M)
    (P : MatrixH2 m n) :
    RieszMultiwavelet A (generator R P) ↔
      R157.SourceRieszMultiwavelet A (R157.sourceHardyGenerator (sourceReference R) (srcHardy P)) := by
  rw [multiwavelet_iff, show generator R P =
    R157.sourceHardyGenerator (sourceReference R) (srcHardy P) from
    funext (generator_eq R M hA P)]

private lemma hardy_parseval_iff {d m n : ℕ} {A : Aut (d+1)} (R : Reference (d+1) A m)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hA : IntegerDilation A M)
    (P : MatrixH2 m n) :
    HardyParseval R P ↔ R157.SourceHardyParseval (sourceReference R) (srcHardy P) := by
  unfold HardyParseval R157.SourceHardyParseval
  simp only [standard_atom_iff,generator_eq R M hA P]

private lemma hardy_distance_eq {m n : ℕ} (P Q : MatrixH2 m n) :
    hardyDistance P Q = ‖R157.hardyDataToLp (srcHardy P) - R157.hardyDataToLp (srcHardy Q)‖ := by
  unfold hardyDistance
  have H : (∑' v : ℕ × Fin n, ‖(P.coeff v.1 - Q.coeff v.1) (columnUnit n v.2)‖^2) =
      ‖R157.hardyDataToLp (srcHardy P) - R157.hardyDataToLp (srcHardy Q)‖^2 := by
    rw [R157.lp_square_norm]
    apply tsum_congr
    rintro ⟨j,β⟩
    simp only [lp.coeFn_sub,Pi.sub_apply,R157.hardyDataToLp_apply,srcHardy,columnUnit,
      R157.channelBasis,sub_apply]
  rw [H,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]

private lemma hardy_norm_eq {m n : ℕ} (P : MatrixH2 m n) :
    hardyNorm P = ‖R157.hardyDataToLp (srcHardy P)‖ := by
  change Real.sqrt (∑' v : ℕ × Fin n, ‖R157.hardyDataToLp (srcHardy P) v‖^2) = _
  rw [←R157.lp_square_norm,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]

private def appendData {m n q : ℕ} (P : MatrixH2 m n) (Q : MatrixH2 m q) :
    MatrixH2 m (n+q) := fromHardy (R157.appendHardyData (srcHardy P) (srcHardy Q))

private lemma append_matches {m n q : ℕ} (P : MatrixH2 m n) (Q : MatrixH2 m q) :
    Appended P Q (appendData P Q) := by
  constructor
  · intro j α
    exact R157.appendChannel_left (P.coeff j) (Q.coeff j) α
  · intro j α
    exact R157.appendChannel_right (P.coeff j) (Q.coeff j) α

private lemma appended_unique {m n q : ℕ} (P : MatrixH2 m n) (Q : MatrixH2 m q)
    (B : MatrixH2 m (n+q)) (hB : Appended P Q B) :
    srcHardy B = R157.appendHardyData (srcHardy P) (srcHardy Q) := by
  have H : B.coeff = (R157.appendHardyData (srcHardy P) (srcHardy Q)).coeff := by
    funext j
    apply R157.channel_ext_of_basis
    intro i
    refine Fin.addCases (fun a=>?_) (fun b=>?_) i
    · exact (hB.1 j a).trans (R157.appendChannel_left (P.coeff j) (Q.coeff j) a).symm
    · exact (hB.2 j b).trans (R157.appendChannel_right (P.coeff j) (Q.coeff j) b).symm
  cases B
  cases H
  rfl

private lemma scalar_fun_eq (a : ScalarH2) (z : ℂ) :
    scalarSymbol a z = R157.hardyScalarFun a z := by
  rw [scalarSymbol,R157.hardyScalar_tsum]
  exact tsum_congr (fun i=>mul_comm _ _)

private lemma scalar_zeroFree_eq : ZeroFree = R157.HardyZeroFree := by
  funext a
  unfold ZeroFree R157.HardyZeroFree
  simp only [scalar_fun_eq]

private lemma coeffSup_eq (j : ℕ) : coeffSup j = R157.hardyCoeffSup j := by
  unfold coeffSup R157.hardyCoeffSup R157.hardyCoeffSet
  rw [scalar_zeroFree_eq]


private def srcDilation {d : ℕ} (D : Dilation d) : R157.DilationData d :=
  ⟨D.B,D.N,D.positive,D.contracts⟩
private def fromDilation {d : ℕ} (D : R157.DilationData d) : Dilation d :=
  ⟨D.B,D.N,D.hN,D.contract⟩

private lemma dilation_roundtrip {d : ℕ} (D : R157.DilationData d) :
    srcDilation (fromDilation D) = D := by cases D;rfl

private lemma freqWord_eq {d : ℕ} (B : Aut d) (l : List (FrequencyAction d)) :
    freqWord B l = R157.wordAction B l := by
  induction l with
  | nil => rfl
  | cons a w ih =>
    rw [freqWord,R157.wordAction,ih]
    congr 1

private lemma goodFrequency_eq {d : ℕ} (B : Aut d) :
    goodFrequency B = R157.goodFreq B := by
  unfold goodFrequency R157.goodFreq
  simp only [freqWord_eq,badBoundary,R157.badLattice]

private lemma goodCube_eq {d : ℕ} (B : Aut (d+1)) :
    goodCube B = R157.goodCube B := by
  unfold goodCube R157.goodCube
  rw [goodFrequency_eq]
  rfl

private lemma goodShell_eq {d : ℕ} (D : Dilation d) :
    goodShell D = R157.goodShell (srcDilation D) := by
  unfold goodShell R157.goodShell
  rw [goodFrequency_eq]
  rfl

private def srcTile {d : ℕ} {D : Dilation d} (T : Tile d D) :
    R157.TileData (srcDilation D) where
  p:=T.p
  r:=T.r
  hp:=T.p_pos
  hr:=T.r_pos
  k:=T.k
  lowDiameter:=T.smallDiameter
  farPlacement:=by
    intro q hq
    have H:=T.farPlacement q (by rwa [goodCube_eq])
    rwa [goodShell_eq] at H

private def fromTile {d : ℕ} {D : R157.DilationData d} (T : R157.TileData D) :
    Tile d (fromDilation D) where
  p:=T.p
  r:=T.r
  p_pos:=T.hp
  r_pos:=T.hr
  k:=T.k
  smallDiameter:=T.lowDiameter
  farPlacement:=by
    intro q hq
    change q ∈ goodCube D.B at hq
    rw [goodCube_eq] at hq
    have H:=T.farPlacement q hq
    rw [goodShell_eq,dilation_roundtrip]
    exact H

private lemma low_image_eq {d : ℕ} {D : Dilation d} (T : Tile d D)
    (S : Set (R157.GoodH (srcDilation D))) :
    Subtype.val '' (R157.lowMap (srcTile T) '' S) = lowMap T '' (Subtype.val '' S) := by
  rw [R157.lowMap_val_image,Set.image_image]
  rfl

private lemma high_image_eq {d : ℕ} {D : Dilation d} (T : Tile d D)
    (S : Set (R157.GoodQ (srcDilation D))) :
    Subtype.val '' (R157.highMap (srcTile T) '' S) = highMap T '' (Subtype.val '' S) := by
  rw [R157.highMap_val_image,Set.image_image]
  rfl

private lemma stage_eq {d : ℕ} {D : Dilation d} (T : Tile d D) (j : ℕ) :
    lowStage T j = Subtype.val '' (R157.revealStage (R157.lowMap (srcTile T))
      (R157.highMap (srcTile T)) j) := by
  induction j with
  | zero =>
    rw [lowStage,R157.revealStage,goodShell_eq,goodCube_eq]
    have hI : highMap T '' R157.goodCube D.B =
        Subtype.val '' (Set.range (R157.highMap (srcTile T))) := by
      rw [←Set.image_univ,high_image_eq]
      have hE : Subtype.val '' (Set.univ : Set (R157.GoodQ (srcDilation D))) =
          R157.goodCube D.B := by
        ext x
        constructor
        · rintro ⟨y,_,rfl⟩
          exact y.property
        · intro hx
          exact ⟨⟨x,hx⟩,Set.mem_univ _,rfl⟩
      rw [hE]
    rw [hI]
    ext x
    constructor
    · rintro ⟨hx,hxN⟩
      exact ⟨⟨x,hx⟩,fun hr=>hxN ⟨_,hr,rfl⟩,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      refine ⟨y.2,?_⟩
      rintro ⟨z,hz,hzy⟩
      exact hy ((Subtype.ext hzy : z=y) ▸ hz)
  | succ j ih =>
    rw [lowStage,R157.revealStage,high_image_eq,low_image_eq,←ih]

private lemma low_region_eq {d : ℕ} {D : Dilation d} (T : Tile d D) :
    lowRegion T = Subtype.val '' R157.lowH (srcTile T) := by
  unfold lowRegion R157.lowH R157.revealLow
  simp only [stage_eq,Set.image_iUnion]

private lemma lowTile_eq {d : ℕ} {D : Dilation d} (T : Tile d D) :
    lowTile T = R157.lowTile (srcTile T) := by
  unfold lowTile R157.lowTile
  rw [low_region_eq]
  rfl

private lemma highTile_eq {d : ℕ} {D : Dilation d} (T : Tile d D) :
    highTile T = R157.highTile (srcTile T) := by
  unfold highTile R157.highTile
  rw [goodCube_eq,low_region_eq,←low_image_eq,R157.highQ,R157.revealHigh]
  congr 1
  ext x
  constructor
  · rintro ⟨hx,hN⟩
    exact ⟨⟨x,hx⟩,fun h=>hN ⟨_,h,rfl⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    refine ⟨y.2,?_⟩
    rintro ⟨z,hz,hzy⟩
    exact hy ((Subtype.ext hzy : z=y) ▸ hz)

private lemma waveletTile_eq {d : ℕ} {D : Dilation d} (T : Tile d D) :
    waveletTile T = R157.waveletTile (srcTile T) := by
  simp only [waveletTile,R157.waveletTile,lowTile_eq,highTile_eq]

private lemma deletedFrequency_eq {d : ℕ} {D : Dilation d} (T : Tile d D) :
    deletedFrequency T = R157.deletedFrequency (srcTile T) := by
  simp only [deletedFrequency,R157.deletedFrequency,waveletTile_eq,lowTile_eq]
  rfl



private def srcCut {d : ℕ} {D : Dilation d} {T : Tile d D} (P : CutData T) :
    R157.CutWaveletData (srcTile T) where
  h:=P.h
  hMe:=P.hMeasurable
  K:=P.K
  Kme:=P.KMeasurable
  R:=P.R
  M:=P.M
  Rpos:=P.Rpos
  Mnonneg:=P.Mnonneg
  Kbound:=P.KBound
  hBound:=P.hBound
  hSupport:=P.hSupport
  n:=P.n
  N:=P.N
  nLarge:=P.nLarge
  finiteLevels:=by intro l hl;rw [←lowTile_eq];exact P.finiteLevels l hl
  escape:=by intro j;rw [←highTile_eq];exact P.escape j
  hNegativeZero:=by intro q w hw;rw [←waveletTile_eq] at hw;exact P.negativeZero q w hw
  hLowZero:=by intro w hw;rw [←lowTile_eq] at hw;exact P.lowZero w hw
  hResidueZero:=by intro x hx;rw [←lowTile_eq] at hx;exact P.residueZero x hx

private lemma cutMem {d : ℕ} {D : Dilation d} {T : Tile d D} (P : CutData T) :
    MemLp P.h 2 volume := by
  apply R157.bounded_compact_memLp P.hMeasurable (isCompact_closedBall (0:X (d+1)) P.R)
    _ P.Mnonneg P.hBound
  intro x hx
  apply P.hSupport
  intro hK
  exact hx (by simpa only [Metric.mem_closedBall,dist_zero_right] using P.KBound x hK)

private lemma frequencyAtom_iff {d : ℕ} (B : Aut (d+1)) (j : ℤ) (k : ZVec (d+1))
    (F G : L2 (d+1)) : FrequencyAtom B j k F G ↔ G = R157.actualFourierAffine B j k F := by
  constructor
  · intro H
    exact Lp.ext (H.trans (R157.actualFourierAffine_ae B j k F).symm)
  · rintro rfl
    exact R157.actualFourierAffine_ae B j k F

private def refSynth {d : ℕ} {D : Dilation d} (T : Tile d D) :
    Coefficients (d+1) ≃ₗᵢ[ℂ] L2 (d+1) :=
  (R157.chartBasis (srcTile T)).repr.symm.trans (R157.physicalTileL2Equiv (srcTile T)).symm

private lemma cut_actual {d : ℕ} {D : Dilation d} {T : Tile d D} (P : CutData T) :
    CutSynthesis P ((cutMem P).toLp P.h) (R157.waveletReferenceL2 (srcTile T))
      (refSynth T) (R157.actualPhysicalN (srcCut P)) := by
  refine ⟨(cutMem P).coeFn_toLp,?_,?_,?_⟩
  · rw [waveletTile_eq]
    exact (R157.waveletReference_memLp (srcTile T)).coeFn_toLp
  · intro v
    apply (frequencyAtom_iff D.B v.1 v.2 _ _).2
    change (R157.physicalTileL2Equiv (srcTile T)).symm
      ((R157.chartBasis (srcTile T)).repr.symm (lp.single 2 v 1)) = _
    rw [(R157.chartBasis (srcTile T)).repr_symm_single]
    simp only [R157.chartBasis,HilbertBasis.coe_mkOfOrthogonalEqBot]
    rw [←R157.chart_reference_affine,(R157.physicalTileL2Equiv (srcTile T)).symm_apply_apply]
    rfl
  · intro v
    apply (frequencyAtom_iff D.B v.1 v.2 _ _).2
    change (R157.physicalTileL2Equiv (srcTile T)).symm
      ((R157.chartBasis (srcTile T)).repr.symm ((R157.chartBasis (srcTile T)).repr
      (R157.actualNilpotentChart (srcCut P)
        ((R157.chartBasis (srcTile T)).repr.symm (lp.single 2 v 1))))) = _
    rw [(R157.chartBasis (srcTile T)).repr.symm_apply_apply,
      (R157.chartBasis (srcTile T)).repr_symm_single]
    simp only [R157.chartBasis,HilbertBasis.coe_mkOfOrthogonalEqBot]
    rw [←R157.chart_edited_affine (srcCut P) (cutMem P),
      (R157.physicalTileL2Equiv (srcTile T)).symm_apply_apply]
    rfl

private lemma cut_synth_eq {d : ℕ} {D : Dilation d} {T : Tile d D}
    (P : CutData T) {δ : ℝ} (hδ : 0 < δ) (x : Coefficients (d+1)) :
    R157.actualCutSynthesis (srcCut P) δ hδ x =
      refSynth T ((δ:ℂ) • x + R157.actualPhysicalN (srcCut P) x) := by
  let b := R157.chartBasis (srcTile T)
  change (R157.physicalTileL2Equiv (srcTile T)).symm
      (R157.shear (R157.actualNilpotentChart (srcCut P)) δ (b.repr.symm x)) =
    (R157.physicalTileL2Equiv (srcTile T)).symm
      (b.repr.symm ((δ:ℂ) • x + b.repr (R157.actualNilpotentChart (srcCut P) (b.repr.symm x))))
  rw [map_add,map_smul,b.repr.symm_apply_apply,R157.shear_apply]


theorem theorem_1_1 (d : ℕ) (A M : Aut (d+1)) (hA : Expansive A)
    (f : L2 (d+1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : L2 (d+1), RieszWavelet A M g ∧ ‖g - f‖ < ε ∧
      CompactBoundedAnnulus (Fourier _ g) ∧ (RealValued f → RealValued g) := by
  obtain ⟨g,hg,herr,hann,hreal⟩:=R157.actual_source_Riesz_density A M hA f hε
  exact ⟨g,(wavelet_iff A M g).2 hg,herr,hann,
    fun h=>(real_iff g).2 (hreal ((real_iff f).1 h))⟩


theorem theorem_4_2 {ι : Type*} [Countable ι] (d : ℕ)
    (A M : Aut (d+1)) (hA : Expansive A)
    (f : X (d+1) → ℂ) (hf : Measurable f)
    (p : ι → ℝ) (w : ι → X (d+1) → ℝ) (hp : ∀ i, 1 ≤ p i)
    (hw : ∀ i, Measurable (w i)) (hw0 : ∀ i x, 0 ≤ w i x)
    (hW : ∀ i, LocallyIntegrable (w i) volume)
    (hI : ∀ i, Integrable (fun x => w i x * ‖f x‖ ^ (p i)) volume) :
    ∃ g : ℕ → L2 (d+1),
      (∀ n, RieszWavelet A M (g n) ∧ CompactBoundedAnnulus (Fourier _ (g n))) ∧
      (∀ i, Tendsto (fun n => eLpNorm (fun x => Fourier _ (g n) x - f x)
        (ENNReal.ofReal (p i)) (volume.withDensity (fun x => ENNReal.ofReal (w i x))))
        atTop (𝓝 0)) ∧
      (ConjugateSymmetric f → ∀ n, RealValued (g n)) := by
  obtain ⟨g,hg,hE,hR⟩:=R157.actual_source_weighted_real_weights A M hA f hf p w hp hw hw0 hW hI
  exact ⟨g,fun n=>⟨(wavelet_iff A M (g n)).2 (hg n).1,(hg n).2⟩,
    hE,fun h n=>(real_iff _).2 (hR h n)⟩


theorem theorem_5_1 (d m : ℕ) {A : Aut (d+1)} (R : Reference (d+1) A m)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hA : IntegerDilation A M) (hexp : Expansive A) :
    (∀ f : Fin m → L2 (d+1), (∀ β, PositiveDetail R (f β)) → ∀ ε : ℝ, 0 < ε →
      ∃ g : Fin m → L2 (d+1), RieszMultiwavelet A g ∧
        (∀ β, PositiveDetail R (g β)) ∧ Real.sqrt (∑ β : Fin m, ‖g β - f β‖^2) < ε) ∧
    (∀ (l : ℕ) (f : Fin m → L2 (d+1)), (∀ β, FinitePositiveDetail R l (f β)) →
      ∀ ε : ℝ, 0 < ε → ∃ g : Fin m → L2 (d+1), RieszMultiwavelet A g ∧
        (∀ β, FinitePositiveDetail R l (g β)) ∧ Real.sqrt (∑ β : Fin m, ‖g β - f β‖^2) < ε) := by
  obtain ⟨H,Hfin⟩:=R157.actual_source_positive_detail_tuple_norm_dense (sourceReference R) M hA hexp
  constructor
  · intro f hf ε hε
    obtain ⟨g,hg,hD,hE⟩:=H f hf ε hε
    exact ⟨g,(multiwavelet_iff A g).2 hg,hD,hE⟩
  · intro l f hf ε hε
    obtain ⟨g,hg,hD,hE⟩:=Hfin l f hf ε hε
    exact ⟨g,(multiwavelet_iff A g).2 hg,hD,hE⟩


theorem theorem_5_1_real (d m : ℕ) {A : Aut (d+1)} (R : Reference (d+1) A m)
    (hR : ∀ β, RealValued (R.ψ β))
    (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hA : IntegerDilation A M) (hexp : Expansive A) :
    (∀ f : Fin m → RealL2 (d+1), (∀ β, RealPositiveDetail R (f β)) → ∀ ε : ℝ, 0 < ε →
      ∃ g : Fin m → RealL2 (d+1), RealRieszMultiwavelet A g ∧
        (∀ β, RealPositiveDetail R (g β)) ∧ Real.sqrt (∑ β : Fin m, ‖g β - f β‖^2) < ε) ∧
    (∀ (l : ℕ) (f : Fin m → RealL2 (d+1)), (∀ β, RealFinitePositiveDetail R l (f β)) →
      ∀ ε : ℝ, 0 < ε → ∃ g : Fin m → RealL2 (d+1), RealRieszMultiwavelet A g ∧
        (∀ β, RealFinitePositiveDetail R l (g β)) ∧ Real.sqrt (∑ β : Fin m, ‖g β - f β‖^2) < ε) := by
  obtain ⟨H,Hfin⟩:=R157.actual_source_real_Hilbert_positive_detail_dense (sourceReference R)
    (fun β=>(real_iff _).1 (hR β)) M hA hexp
  constructor
  · intro f hf ε hε
    obtain ⟨g,hg,hD,hE⟩:=H f (fun β=>(real_detail_iff R _).1 (hf β)) ε hε
    exact ⟨g,(real_multiwavelet_iff A g).2 hg,fun β=>(real_detail_iff R _).2 (hD β),hE⟩
  · intro l f hf ε hε
    obtain ⟨g,hg,hD,hE⟩:=Hfin l f (fun β=>(real_finite_iff R l _).1 (hf β)) ε hε
    exact ⟨g,(real_multiwavelet_iff A g).2 hg,fun β=>(real_finite_iff R l _).2 (hD β),hE⟩


theorem theorem_6_1_rectangular (d m n : ℕ) {A : Aut (d+1)} (R : Reference (d+1) A m)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hA : IntegerDilation A M) (hexp : Expansive A)
    (P : MatrixH2 m n) : HardyFrame R P ↔ RowLower P := by
  rw [hardy_frame_iff R M hA P]
  exact R157.actual_source_full_Hardy_criterion (sourceReference R) M hA hexp (srcHardy P)


theorem theorem_6_1_square (d m : ℕ) {A : Aut (d+1)} (R : Reference (d+1) A m)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hA : IntegerDilation A M) (hexp : Expansive A)
    (P : MatrixH2 m m) :
    (HardyFrame R P ↔ RowLower P) ∧
    (HardyFrame R P ↔ RieszMultiwavelet A (generator R P)) ∧
    (HardyFrame R P ↔ BoundedInverse P) := by
  obtain ⟨H1,H2⟩:=R157.actual_source_square_Hardy_criterion (sourceReference R) M hA hexp (srcHardy P)
  refine ⟨?_,?_,?_⟩
  · rw [hardy_frame_iff R M hA P]
    exact H1
  · rw [hardy_frame_iff R M hA P,hardy_riesz_iff R M hA P]
    exact H2
  · rw [hardy_frame_iff R M hA P,R157.actual_source_square_Hardy_inverse_iff (sourceReference R) M hA hexp]
    constructor
    · rintro ⟨Q,C,D,hC,hD,hP,hQ,hPQ⟩
      exact ⟨fromHardy Q,C,D,hC,hD,hP,hQ,hPQ⟩
    · rintro ⟨Q,C,D,hC,hD,hP,hQ,hPQ⟩
      exact ⟨srcHardy Q,C,D,hC,hD,hP,hQ,hPQ⟩


theorem theorem_6_1_sharp_bounds (d m : ℕ) {A : Aut (d+1)} (R : Reference (d+1) A m)
    (hm : 0 < m) (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (hA : IntegerDilation A M) (hexp : Expansive A)
    (P : MatrixH2 m m) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (hP : ∀ z : ℂ, ‖z‖ < 1 → ‖symbol P z‖ ≤ C)
    (hRow : ∀ z : ℂ, ‖z‖ < 1 → ∀ v : Channel m, c * ‖v‖ ≤ ‖(symbol P z).adjoint v‖) :
    ∃ Q : MatrixH2 m m, (∀ z : ℂ, ‖z‖ < 1 →
      symbol Q z * symbol P z = 1 ∧ symbol P z * symbol Q z = 1) ∧
      ∃ S : ℓ²(MultiIndex (d+1) m, ℂ) ≃L[ℂ] L2 (d+1),
        (∀ v : MultiIndex (d+1) m, Atom A 1 v.1.1 v.1.2 (generator R P v.2)
          (S (lp.single 2 v 1))) ∧
        (∀ B : ℝ, 0 ≤ B → ((∀ x, ‖S x‖^2 ≤ B * ‖x‖^2) ↔ (symbolSup P)^2 ≤ B)) ∧
        (∀ L : ℝ, 0 ≤ L → ((∀ x, L * ‖x‖^2 ≤ ‖S x‖^2) ↔ L ≤ ((symbolSup Q)^2)⁻¹)) := by
  obtain ⟨Q,hQ,S,hS,hB,hL⟩:=R157.actual_source_square_Hardy_sharp_bounds (sourceReference R)
    hm M hA hexp (srcHardy P) C c hC hc hP hRow
  exact ⟨fromHardy Q,hQ,S,fun v=>(standard_atom_iff A v.1.1 v.1.2 (generator R P v.2) _).2
    (by rw [generator_eq R M hA, hS]),hB,hL⟩


theorem theorem_6_2_square (d m : ℕ) {A : Aut (d+1)} (R : Reference (d+1) A m)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hA : IntegerDilation A M) (hexp : Expansive A)
    (P : MatrixH2 m m) :
    ((∀ ε : ℝ, 0 < ε → ∃ Q : MatrixH2 m m, RieszMultiwavelet A (generator R Q) ∧
      hardyDistance Q P < ε) ↔ DeterminantAllowed P) ∧
    (DeterminantAllowed P → ∀ ε : ℝ, 0 < ε → ∃ Q : MatrixH2 m m, Polynomial Q ∧
      RieszMultiwavelet A (generator R Q) ∧ hardyDistance Q P < ε) := by
  let I := {v : R157.HardyMatrixCoeffSpace m m | ∃ Q : R157.HardyMatrixData m m,
    R157.hardyDataToLp Q = v ∧ R157.SourceRieszMultiwavelet A
      (R157.sourceHardyGenerator (sourceReference R) Q)}
  have H := R157.actual_source_square_Hardy_closure (sourceReference R) M hA hexp (srcHardy P)
  change (R157.hardyDataToLp (srcHardy P) ∈ closure I ↔ DeterminantAllowed P) at H
  constructor
  · rw [←H]
    constructor
    · intro h
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨Q,hQ,hD⟩:=h ε hε
      refine ⟨R157.hardyDataToLp (srcHardy Q),⟨srcHardy Q,rfl,(hardy_riesz_iff R M hA Q).1 hQ⟩,?_⟩
      rw [dist_comm,dist_eq_norm,←hardy_distance_eq]
      exact hD
    · intro h ε hε
      obtain ⟨v,⟨Q,rfl,hQ⟩,hd⟩:=Metric.mem_closure_iff.mp h ε hε
      refine ⟨fromHardy Q,(hardy_riesz_iff R M hA _).2 hQ,?_⟩
      rwa [hardy_distance_eq,←dist_eq_norm,dist_comm]
  · intro h ε hε
    obtain ⟨Q,hpol,hQ,hE⟩:=R157.actual_source_square_Hardy_polynomial_dense
      (sourceReference R) M hA hexp (srcHardy P) h hε
    exact ⟨fromHardy Q,hpol,(hardy_riesz_iff R M hA _).2 hQ,
      by rw [hardy_distance_eq];exact hE⟩


theorem theorem_6_2_rectangular (d m n : ℕ) {A : Aut (d+1)} (R : Reference (d+1) A m)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hA : IntegerDilation A M) (hexp : Expansive A)
    (hmn : m < n) (P : MatrixH2 m n) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : MatrixH2 m n, Polynomial Q ∧ HardyFrame R Q ∧ hardyDistance Q P < ε := by
  obtain ⟨Q,hpol,hQ,hE⟩:=R157.actual_source_rectangular_Hardy_polynomial_dense
    (sourceReference R) M hA hexp hmn (srcHardy P) hε
  exact ⟨fromHardy Q,hpol,(hardy_frame_iff R M hA _).2 hQ,
    by rw [hardy_distance_eq];exact hE⟩


theorem proposition_6_3_completion (d m n : ℕ) {A : Aut (d+1)} (R : Reference (d+1) A m)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hA : IntegerDilation A M) (hexp : Expansive A)
    (P : MatrixH2 m n) (hP : AnalyticOnNhd ℂ (symbol P) (closedBall 0 1)) :
    ∃ z0 ∈ closedBall (0 : ℂ) 1,
      let k := Defect P z0
      (∀ z ∈ closedBall (0 : ℂ) 1, Defect P z ≤ k) ∧
      (∀ q : ℕ, (∃ Q : MatrixH2 m q, ∃ B : MatrixH2 m (n+q),
        Appended P Q B ∧ HardyFrame R B) ↔ k ≤ q) ∧
      (∀ ε : ℝ, 0 < ε → ∃ Q : MatrixH2 m k, ∃ B : MatrixH2 m (n+k),
        Appended P Q B ∧ Polynomial Q ∧ hardyNorm Q < ε ∧ HardyFrame R B) := by
  obtain ⟨z0,hz0,hMax,hIff,hSmall⟩:=R157.actual_source_Hardy_completion_minimum
    (sourceReference R) M hA hexp (srcHardy P) hP
  refine ⟨z0,hz0,hMax,?_,?_⟩
  · intro q
    have hh : (∃ Q : R157.HardyMatrixData m q,
        R157.SourceHardyFrame (sourceReference R) (R157.appendHardyData (srcHardy P) Q)) ↔
        Defect P z0 ≤ q := hIff q
    rw [←hh]
    constructor
    · rintro ⟨Q,B,hB,hF⟩
      refine ⟨srcHardy Q,?_⟩
      rw [←appended_unique P Q B hB]
      exact (hardy_frame_iff R M hA B).1 hF
    · rintro ⟨Q,hQ⟩
      let Q' := fromHardy Q
      exact ⟨Q',appendData P Q',append_matches P Q',(hardy_frame_iff R M hA _).2 hQ⟩
  · intro ε hε
    have hh : ∃ Q : R157.HardyMatrixData m (Defect P z0),
        (∃ N, ∀ j ≥ N, Q.coeff j = 0) ∧ ‖R157.hardyDataToLp Q‖ < ε ∧
        R157.SourceHardyFrame (sourceReference R) (R157.appendHardyData (srcHardy P) Q) :=
      hSmall ε hε
    obtain ⟨Q,hPol,hNorm,hF⟩:=hh
    let Q' := fromHardy Q
    exact ⟨Q',appendData P Q',append_matches P Q',hPol,by rw [hardy_norm_eq];exact hNorm,
      (hardy_frame_iff R M hA _).2 hF⟩


theorem proposition_6_3_extension (m n : ℕ) (P : MatrixH2 m n)
    (F : ℂ → Channel n →L[ℂ] Channel m) (hF : AnalyticOnNhd ℂ F (closedBall 0 1))
    (hAgree : EqOn (symbol P) F (ball 0 1)) :
    AnalyticOnNhd ℂ (symbol P) (closedBall 0 1) ∧ EqOn (symbol P) F (closedBall 0 1) := by
  exact R157.actual_Hardy_near_disk_extension (srcHardy P) F hF hAgree


theorem proposition_6_3_parseval (d m n : ℕ) {A : Aut (d+1)} (R : Reference (d+1) A m)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hA : IntegerDilation A M) (hexp : Expansive A)
    (P : MatrixH2 m n) :
    (let D := 1 - (P.coeff 0).comp (P.coeff 0).adjoint
     ((∃ q : ℕ, ∃ Q : MatrixH2 m q, ∃ B : MatrixH2 m (n+q),
        Appended P Q B ∧ HardyParseval R B) ↔ Constant P ∧ D.IsPositive) ∧
     (Constant P → D.IsPositive → ∃ Q : MatrixH2 m (Module.finrank ℂ D.range),
        ∃ B : MatrixH2 m (n + Module.finrank ℂ D.range), Appended P Q B ∧ HardyParseval R B) ∧
     (∀ q : ℕ, ∀ Q : MatrixH2 m q, ∀ B : MatrixH2 m (n+q),
        Appended P Q B → HardyParseval R B → Module.finrank ℂ D.range ≤ q)) := by
  obtain ⟨H1,H2,H3⟩:=R157.actual_source_parseval_completion_exact
    (sourceReference R) M hA hexp (srcHardy P)
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have HH : (∃ q : ℕ, ∃ Q : R157.HardyMatrixData m q,
        R157.SourceHardyParseval (sourceReference R) (R157.appendHardyData (srcHardy P) Q)) ↔
        Constant P ∧ (1 - (P.coeff 0).comp (P.coeff 0).adjoint).IsPositive := H1
    rw [←HH]
    constructor
    · rintro ⟨q,Q,B,hB,hF⟩
      refine ⟨q,srcHardy Q,?_⟩
      rw [←appended_unique P Q B hB]
      exact (hardy_parseval_iff R M hA B).1 hF
    · rintro ⟨q,Q,hQ⟩
      let Q' := fromHardy Q
      exact ⟨q,Q',appendData P Q',append_matches P Q',(hardy_parseval_iff R M hA _).2 hQ⟩
  · intro hC hD
    obtain ⟨Q,hQ⟩:=H2 hC hD
    let Q' := fromHardy Q
    exact ⟨Q',appendData P Q',append_matches P Q',(hardy_parseval_iff R M hA _).2 hQ⟩
  · intro q Q B hB hF
    apply H3 q (srcHardy Q)
    rw [←appended_unique P Q B hB]
    exact (hardy_parseval_iff R M hA B).1 hF


theorem corollary_6_4_physical (d : ℕ) {A : Aut (d+1)} (R : Reference (d+1) A 1)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hA : IntegerDilation A M) (hexp : Expansive A)
    (j : ℕ) (hj : 0 < j) :
    let S := {g : L2 (d+1) | ∃ P : MatrixH2 1 1, g = generator R P 0 ∧
        RieszMultiwavelet A (generator R P)}
    infDist (R.basis (((j : ℤ),0),0)) S = Real.sqrt (1 - coeffSup j ^ 2) ∧
    0 < infDist (R.basis (((j : ℤ),0),0)) S ∧
    infDist (R.basis (((1 : ℤ),0),0)) S = Real.sqrt (1 - 2 / Real.exp 1) := by
  dsimp only
  have hRef (k : ℕ) : R.basis (((k:ℤ),0),0) = R157.actualSpatialAffine A (k:ℤ) 0 (R.ψ 0) := by
    simpa [sourceReference] using (sourceReference R).atom (((k:ℤ),0),0)
  have hSet : {g : L2 (d+1) | ∃ P : MatrixH2 1 1, g = generator R P 0 ∧
      RieszMultiwavelet A (generator R P)} =
      {g : L2 (d+1) | ∃ P : R157.HardyMatrixData 1 1,
        g = R157.sourceHardyGenerator (sourceReference R) P 0 ∧
        R157.SourceRieszMultiwavelet A (R157.sourceHardyGenerator (sourceReference R) P)} := by
    ext g
    constructor
    · rintro ⟨P,rfl,hP⟩
      exact ⟨srcHardy P,generator_eq R M hA _ 0,(hardy_riesz_iff R M hA P).1 hP⟩
    · rintro ⟨P,rfl,hP⟩
      refine ⟨fromHardy P,(generator_eq R M hA (fromHardy P) 0).symm,?_⟩
      exact (hardy_riesz_iff R M hA _).2 hP
  have H (k : ℕ) (hk : 0 < k) :
      infDist (R.basis (((k:ℤ),0),0))
        {g : L2 (d+1) | ∃ P : MatrixH2 1 1, g = generator R P 0 ∧
          RieszMultiwavelet A (generator R P)} = Real.sqrt (1 - coeffSup k ^ 2) := by
    rw [hRef k,hSet,coeffSup_eq]
    exact R157.actual_source_scalar_Hardy_distance (sourceReference R) M hA hexp k hk
  refine ⟨H j hj,?_,?_⟩
  · rw [H j hj,coeffSup_eq,←R157.actual_zeroFree_Hardy_distance j hj]
    exact R157.actual_zeroFree_Hardy_distance_positive j hj
  · rw [show (1:ℤ)=((1:ℕ):ℤ) from rfl,H 1 (by norm_num),coeffSup_eq,
      ←R157.actual_zeroFree_Hardy_distance 1 (by norm_num)]
    exact R157.actual_zeroFree_Hardy_first_distance


theorem corollary_6_4_scalar (j : ℕ) (hj : 0 < j) :
    infDist (lp.single 2 j (1 : ℂ)) {a : ScalarH2 | ZeroFree a} =
      Real.sqrt (1 - coeffSup j ^ 2) ∧
    0 < infDist (lp.single 2 j (1 : ℂ)) {a : ScalarH2 | ZeroFree a} ∧
    infDist (lp.single 2 (1:ℕ) (1 : ℂ)) {a : ScalarH2 | ZeroFree a} =
      Real.sqrt (1 - 2 / Real.exp 1) := by
  rw [scalar_zeroFree_eq,coeffSup_eq]
  exact ⟨R157.actual_zeroFree_Hardy_distance j hj,
    R157.actual_zeroFree_Hardy_distance_positive j hj,
    R157.actual_zeroFree_Hardy_first_distance⟩


theorem lemma_2_1 (d : ℕ) (B : Aut (d+1)) (hB : Expansive B)
    (K : Set (X (d+1))) (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ D : Dilation d, D.B = B ∧ ∃ T : Tile d D,
      MeasurableSet (lowTile T) ∧ MeasurableSet (highTile T) ∧
      Disjoint (lowTile T) (highTile T) ∧
      (∀ x ∈ lowTile T, -x ∈ lowTile T) ∧ (∀ x ∈ highTile T, -x ∈ highTile T) ∧
      (∃ a b : ℝ, 0 < a ∧ ∀ x ∈ waveletTile T, a ≤ ‖x‖ ∧ ‖x‖ ≤ b) ∧
      residue '' waveletTile T = goodCube D.B ∧ Set.InjOn residue (waveletTile T) ∧
      (∀ x ∈ goodFrequency D.B, ∃! j : ℤ, (D.B ^ (-j)) x ∈ waveletTile T) ∧
      volume (goodFrequency D.B)ᶜ = 0 ∧
      (∀ j : ℕ, Disjoint ((D.B ^ j) '' highTile T) K) ∧
      volume (K ∩ deletedFrequency T) < ENNReal.ofReal η := by
  obtain ⟨D,hD,T,hL,hU,hDis,hSymL,hSymU,hBounds,hResid,hInj,hDilation,hConull,hEsc,hCut⟩:=
    R157.actual_lemma_2_1 B hB K hK hη
  rcases D with ⟨B0,N0,hN0,hC0⟩
  let D0 : R157.DilationData d := ⟨B0,N0,hN0,hC0⟩
  let E : Dilation d := fromDilation D0
  let V : Tile d E := fromTile T
  have hV : srcTile V = T := by cases T;rfl
  refine ⟨E,hD,V,?_⟩
  rw [lowTile_eq,highTile_eq,waveletTile_eq,deletedFrequency_eq,goodCube_eq,goodFrequency_eq,hV]
  exact ⟨hL,hU,hDis,hSymL,hSymU,hBounds,hResid,hInj,hDilation,hConull,hEsc,hCut⟩


theorem proposition_4_1_active_count (d : ℕ) (K : Set (X d)) (R : ℝ) (n : ℕ)
    (hK : ∀ x ∈ K, ‖x‖ ≤ R) (hn : R+1 ≤ n) (k : ZVec d) :
    k ∈ meetingTranslations K n ↔
      (K ∩ (fun x : X d => x+latticeVec k) '' centeredCube d).Nonempty := by
  exact R157.activeTranslations_exact hK hn k


theorem proposition_3_1 (d : ℕ) {D : Dilation d} {T : Tile d D} (P : CutData T) :
    ∃ (F Ψ : L2 (d+1)) (U : Coefficients (d+1) ≃ₗᵢ[ℂ] L2 (d+1))
      (N : Coefficients (d+1) →L[ℂ] Coefficients (d+1)),
      CutSynthesis P F Ψ U N ∧ (∀ x, N (N x) = 0) ∧
      ‖N‖ ≤ Real.sqrt (((P.N : ℝ≥0∞) * ENNReal.ofReal (P.M^2) *
        (meetingTranslations P.K P.n).card).toReal) := by
  refine ⟨(cutMem P).toLp P.h,R157.waveletReferenceL2 (srcTile T),refSynth T,
    R157.actualPhysicalN (srcCut P),cut_actual P,R157.physical_N_square_zero (srcCut P),?_⟩
  rw [R157.physical_N_norm_exact]
  exact R157.actualNilpotentChart_active_bound (srcCut P)


theorem proposition_4_1 (d : ℕ) {D : Dilation d} {T : Tile d D} (P : CutData T)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F Ψ : L2 (d+1)) (U : Coefficients (d+1) ≃ₗᵢ[ℂ] L2 (d+1))
      (N : Coefficients (d+1) →L[ℂ] Coefficients (d+1))
      (S : Coefficients (d+1) ≃L[ℂ] L2 (d+1)),
      CutSynthesis P F Ψ U N ∧ (∀ x, N (N x) = 0) ∧
      (∀ x, S x = U ((δ:ℂ) • x + N x)) ∧
      (∀ v : WaveIndex (d+1), FrequencyAtom D.B v.1 v.2 (F + (δ:ℂ) • Ψ)
        (S (lp.single 2 v 1))) ∧
      (∀ x, (lowerFactor ‖N‖ δ)^2 * ‖x‖^2 ≤ ‖S x‖^2 ∧
        ‖S x‖^2 ≤ (upperFactor ‖N‖ δ)^2 * ‖x‖^2) ∧
      (∀ L : ℝ, (∀ x, L*‖x‖^2 ≤ ‖S x‖^2) → L ≤ (lowerFactor ‖N‖ δ)^2) ∧
      (∀ B : ℝ, (∀ x, ‖S x‖^2 ≤ B*‖x‖^2) → (upperFactor ‖N‖ δ)^2 ≤ B) ∧
      (∀ (s : X (d+1) → ℝ) (c a b : ℝ), 0 < c → c < 1 →
        (∀ x, s (D.B⁻¹ x) ≤ c * s x) → 0 < a → a ≤ b →
        (∀ x ∈ P.K, a ≤ s x ∧ s x ≤ b) →
        ‖N‖ ≤ P.M * Real.sqrt (((meetingTranslations P.K P.n).card : ℝ) *
          ((1+Int.toNat ⌊Real.log (b/a)/Real.log (1/c)⌋ : ℕ) : ℝ))) := by
  let N := R157.actualPhysicalN (srcCut P)
  let S := R157.actualCutSynthesis (srcCut P) δ hδ
  refine ⟨(cutMem P).toLp P.h,R157.waveletReferenceL2 (srcTile T),refSynth T,N,S,
    cut_actual P,R157.physical_N_square_zero (srcCut P),cut_synth_eq P hδ,?_,?_,?_,?_,?_⟩
  · intro v
    exact (frequencyAtom_iff D.B v.1 v.2 _ _).2
      (R157.actual_cut_synthesis_atoms (srcCut P) (cutMem P) hδ v)
  · rw [show ‖N‖=‖R157.actualNilpotentChart (srcCut P)‖ from R157.physical_N_norm_exact _]
    exact (R157.actual_cut_synthesis_sharp (srcCut P) hδ).1
  · rw [show ‖N‖=‖R157.actualNilpotentChart (srcCut P)‖ from R157.physical_N_norm_exact _]
    exact (R157.actual_cut_synthesis_sharp (srcCut P) hδ).2.1
  · rw [show ‖N‖=‖R157.actualNilpotentChart (srcCut P)‖ from R157.physical_N_norm_exact _]
    exact (R157.actual_cut_synthesis_sharp (srcCut P) hδ).2.2
  · intro s c a b hc hc1 hstep ha hab hK
    rw [show ‖N‖=‖R157.actualNilpotentChart (srcCut P)‖ from R157.physical_N_norm_exact _]
    exact R157.actualNilpotentChart_arbitraryGauge_bound (srcCut P) s hc hc1 hstep ha hab hK


end
end PalomarR157
