module
public import Mathlib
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

/-- Equality of an actual Hilbert-space atom with the prescribed affine formula. -/
def Atom {d : ℕ} (A M : Aut d) (j : ℤ) (k : ZVec d) (g h : L2 d) : Prop :=
  h =ᵐ[volume] (fun x => (Real.sqrt (detAbs A ^ j) : ℂ) *
    g ((A ^ j) x - M (latticeVec k)))

def RieszWavelet {d : ℕ} (A M : Aut d) (g : L2 d) : Prop :=
  ∃ S : ℓ²(WaveIndex d, ℂ) ≃L[ℂ] L2 d,
    ∀ v : WaveIndex d, Atom A M v.1 v.2 g (S (lp.single 2 v 1))

def RieszMultiwavelet {d m : ℕ} (A : Aut d) (g : Fin m → L2 d) : Prop :=
  ∃ S : ℓ²(MultiIndex d m, ℂ) ≃L[ℂ] L2 d,
    ∀ v : MultiIndex d m, Atom A 1 v.1.1 v.1.2 (g v.2) (S (lp.single 2 v 1))

/-- Theorem 1.1: Riesz-wavelet generators are dense for each prescribed expansive
real dilation and each prescribed full lattice, with compact annular spectrum
and the real-valued option. -/
theorem theorem_1_1 (d : ℕ) (A M : Aut (d+1)) (hA : Expansive A)
    (f : L2 (d+1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : L2 (d+1), RieszWavelet A M g ∧ ‖g - f‖ < ε ∧
      CompactBoundedAnnulus (Fourier _ g) ∧ (RealValued f → RealValued g) := by sorry

/-- Theorem 4.2: all countably many weighted spectral Lp errors tend to zero
for the same sequence. The weight measures are locally finite densities. -/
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
      (ConjugateSymmetric f → ∀ n, RealValued (g n)) := by sorry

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

/-- The complexification relation between real and complex Hilbert L2 classes,
specified by pointwise equality almost everywhere rather than a supplied map. -/
def Complexifies {d : ℕ} (f : RealL2 d) (g : L2 d) : Prop :=
  g =ᵐ[volume] fun x => (f x : ℂ)

def RealPositiveDetail {d m : ℕ} {A : Aut d} (R : Reference d A m) (f : RealL2 d) : Prop :=
  ∃ g : L2 d, Complexifies f g ∧ PositiveDetail R g

def RealFinitePositiveDetail {d m : ℕ} {A : Aut d} (R : Reference d A m)
    (l : ℕ) (f : RealL2 d) : Prop :=
  ∃ g : L2 d, Complexifies f g ∧ FinitePositiveDetail R l g

/-- Theorem 5.1, the complex Hilbert tuple formulation and finite-level variant. -/
theorem theorem_5_1 (d m : ℕ) {A : Aut (d+1)} (R : Reference (d+1) A m)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hA : IntegerDilation A M) (hexp : Expansive A) :
    (∀ f : Fin m → L2 (d+1), (∀ β, PositiveDetail R (f β)) → ∀ ε : ℝ, 0 < ε →
      ∃ g : Fin m → L2 (d+1), RieszMultiwavelet A g ∧
        (∀ β, PositiveDetail R (g β)) ∧ Real.sqrt (∑ β : Fin m, ‖g β - f β‖^2) < ε) ∧
    (∀ (l : ℕ) (f : Fin m → L2 (d+1)), (∀ β, FinitePositiveDetail R l (f β)) →
      ∀ ε : ℝ, 0 < ε → ∃ g : Fin m → L2 (d+1), RieszMultiwavelet A g ∧
        (∀ β, FinitePositiveDetail R l (g β)) ∧ Real.sqrt (∑ β : Fin m, ‖g β - f β‖^2) < ε) := by sorry

/-- Theorem 5.1, real-valued generators in genuine real Hilbert space. -/
theorem theorem_5_1_real (d m : ℕ) {A : Aut (d+1)} (R : Reference (d+1) A m)
    (hR : ∀ β, RealValued (R.ψ β))
    (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hA : IntegerDilation A M) (hexp : Expansive A) :
    (∀ f : Fin m → RealL2 (d+1), (∀ β, RealPositiveDetail R (f β)) → ∀ ε : ℝ, 0 < ε →
      ∃ g : Fin m → RealL2 (d+1), RealRieszMultiwavelet A g ∧
        (∀ β, RealPositiveDetail R (g β)) ∧ Real.sqrt (∑ β : Fin m, ‖g β - f β‖^2) < ε) ∧
    (∀ (l : ℕ) (f : Fin m → RealL2 (d+1)), (∀ β, RealFinitePositiveDetail R l (f β)) →
      ∀ ε : ℝ, 0 < ε → ∃ g : Fin m → RealL2 (d+1), RealRieszMultiwavelet A g ∧
        (∀ β, RealFinitePositiveDetail R l (g β)) ∧ Real.sqrt (∑ β : Fin m, ‖g β - f β‖^2) < ε) := by sorry

abbrev Channel (m : ℕ) := EuclideanSpace ℂ (Fin m)
def columnUnit (m : ℕ) (i : Fin m) : Channel m := EuclideanSpace.basisFun (Fin m) ℂ i

/-- H² matrix coefficient data are precisely square-summable columns. -/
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

/-- Literal zero-translation synthesis series of the reference affine basis. -/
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

/-- Theorem 6.1, arbitrary rectangular bounded frame criterion. -/
theorem theorem_6_1_rectangular (d m n : ℕ) {A : Aut (d+1)} (R : Reference (d+1) A m)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hA : IntegerDilation A M) (hexp : Expansive A)
    (P : MatrixH2 m n) : HardyFrame R P ↔ RowLower P := by sorry

/-- The square case includes bounded analytic inversion and actual Riesz synthesis. -/
theorem theorem_6_1_square (d m : ℕ) {A : Aut (d+1)} (R : Reference (d+1) A m)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hA : IntegerDilation A M) (hexp : Expansive A)
    (P : MatrixH2 m m) :
    (HardyFrame R P ↔ RowLower P) ∧
    (HardyFrame R P ↔ RieszMultiwavelet A (generator R P)) ∧
    (HardyFrame R P ↔ BoundedInverse P) := by sorry

/-- The exact optimal squared bounds in the square Hardy criterion. -/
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
        (∀ L : ℝ, 0 ≤ L → ((∀ x, L * ‖x‖^2 ≤ ‖S x‖^2) ↔ L ≤ ((symbolSup Q)^2)⁻¹)) := by sorry

def DeterminantAllowed {m : ℕ} (P : MatrixH2 m m) : Prop :=
  EqOn (determinant P) 0 (ball 0 1) ∨ ∀ z ∈ ball (0:ℂ) 1, determinant P z ≠ 0

/-- Theorem 6.2, square closure and polynomial density in the exact H² topology. -/
theorem theorem_6_2_square (d m : ℕ) {A : Aut (d+1)} (R : Reference (d+1) A m)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hA : IntegerDilation A M) (hexp : Expansive A)
    (P : MatrixH2 m m) :
    ((∀ ε : ℝ, 0 < ε → ∃ Q : MatrixH2 m m, RieszMultiwavelet A (generator R Q) ∧
      hardyDistance Q P < ε) ↔ DeterminantAllowed P) ∧
    (DeterminantAllowed P → ∀ ε : ℝ, 0 < ε → ∃ Q : MatrixH2 m m, Polynomial Q ∧
      RieszMultiwavelet A (generator R Q) ∧ hardyDistance Q P < ε) := by sorry

/-- Theorem 6.2, every genuinely rectangular tuple with n>m. -/
theorem theorem_6_2_rectangular (d m n : ℕ) {A : Aut (d+1)} (R : Reference (d+1) A m)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hA : IntegerDilation A M) (hexp : Expansive A)
    (hmn : m < n) (P : MatrixH2 m n) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : MatrixH2 m n, Polynomial Q ∧ HardyFrame R Q ∧ hardyDistance Q P < ε := by sorry

/-- Appending columns preserves every original coefficient, at all degrees.
The right columns represent the added generators. -/
def Appended {m n q : ℕ} (P : MatrixH2 m n) (Q : MatrixH2 m q)
    (B : MatrixH2 m (n+q)) : Prop :=
  (∀ j : ℕ, ∀ α : Fin n, B.coeff j (columnUnit (n+q) (α.castAdd q)) =
    P.coeff j (columnUnit n α)) ∧
  (∀ j : ℕ, ∀ α : Fin q, B.coeff j (columnUnit (n+q) (α.natAdd n)) =
    Q.coeff j (columnUnit q α))

def Defect {m n : ℕ} (P : MatrixH2 m n) (z : ℂ) : ℕ :=
  m - (columnMatrix (symbol P z)).rank

/-- Proposition 6.3: ordinary completion has attained closed-disk defect,
and the added polynomial columns can be arbitrarily small. -/
theorem proposition_6_3_completion (d m n : ℕ) {A : Aut (d+1)} (R : Reference (d+1) A m)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hA : IntegerDilation A M) (hexp : Expansive A)
    (P : MatrixH2 m n) (hP : AnalyticOnNhd ℂ (symbol P) (closedBall 0 1)) :
    ∃ z0 ∈ closedBall (0 : ℂ) 1,
      let k := Defect P z0
      (∀ z ∈ closedBall (0 : ℂ) 1, Defect P z ≤ k) ∧
      (∀ q : ℕ, (∃ Q : MatrixH2 m q, ∃ B : MatrixH2 m (n+q),
        Appended P Q B ∧ HardyFrame R B) ↔ k ≤ q) ∧
      (∀ ε : ℝ, 0 < ε → ∃ Q : MatrixH2 m k, ∃ B : MatrixH2 m (n+k),
        Appended P Q B ∧ Polynomial Q ∧ hardyNorm Q < ε ∧ HardyFrame R B) := by sorry

/-- Proposition 6.3, literal analytic extension near the closed disk. -/
theorem proposition_6_3_extension (m n : ℕ) (P : MatrixH2 m n)
    (F : ℂ → Channel n →L[ℂ] Channel m) (hF : AnalyticOnNhd ℂ F (closedBall 0 1))
    (hAgree : EqOn (symbol P) F (ball 0 1)) :
    AnalyticOnNhd ℂ (symbol P) (closedBall 0 1) ∧ EqOn (symbol P) F (closedBall 0 1) := by sorry

/-- Proposition 6.3, Parseval completion requires constant coefficients and a
positive semidefinite row defect; its optimal number is the residual rank. -/
theorem proposition_6_3_parseval (d m n : ℕ) {A : Aut (d+1)} (R : Reference (d+1) A m)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hA : IntegerDilation A M) (hexp : Expansive A)
    (P : MatrixH2 m n) :
    (let D := 1 - (P.coeff 0).comp (P.coeff 0).adjoint
     ((∃ q : ℕ, ∃ Q : MatrixH2 m q, ∃ B : MatrixH2 m (n+q),
        Appended P Q B ∧ HardyParseval R B) ↔ Constant P ∧ D.IsPositive) ∧
     (Constant P → D.IsPositive → ∃ Q : MatrixH2 m (Module.finrank ℂ D.range),
        ∃ B : MatrixH2 m (n + Module.finrank ℂ D.range), Appended P Q B ∧ HardyParseval R B) ∧
     (∀ q : ℕ, ∀ Q : MatrixH2 m q, ∀ B : MatrixH2 m (n+q),
        Appended P Q B → HardyParseval R B → Module.finrank ℂ D.range ≤ q)) := by sorry

abbrev ScalarH2 := ℓ²(ℕ, ℂ)
def scalarSymbol (a : ScalarH2) (z : ℂ) : ℂ := ∑' j : ℕ, z^j * a j
def ZeroFree (a : ScalarH2) : Prop := ∀ z ∈ ball (0 : ℂ) 1, scalarSymbol a z ≠ 0
def coeffSup (j : ℕ) : ℝ := sSup {v : ℝ | ∃ a : ScalarH2,
  ‖a‖ ≤ 1 ∧ ZeroFree a ∧ v = ‖a j‖}

/-- Corollary 6.4, distance from the physical shifted reference generator. -/
theorem corollary_6_4_physical (d : ℕ) {A : Aut (d+1)} (R : Reference (d+1) A 1)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hA : IntegerDilation A M) (hexp : Expansive A)
    (j : ℕ) (hj : 0 < j) :
    let S := {g : L2 (d+1) | ∃ P : MatrixH2 1 1, g = generator R P 0 ∧
        RieszMultiwavelet A (generator R P)}
    infDist (R.basis (((j : ℤ),0),0)) S = Real.sqrt (1 - coeffSup j ^ 2) ∧
    0 < infDist (R.basis (((j : ℤ),0),0)) S ∧
    infDist (R.basis (((1 : ℤ),0),0)) S = Real.sqrt (1 - 2 / Real.exp 1) := by sorry

/-- Corollary 6.4, exact coefficient distance for each positive index and
the explicit first distance. -/
theorem corollary_6_4_scalar (j : ℕ) (hj : 0 < j) :
    infDist (lp.single 2 j (1 : ℂ)) {a : ScalarH2 | ZeroFree a} =
      Real.sqrt (1 - coeffSup j ^ 2) ∧
    0 < infDist (lp.single 2 j (1 : ℂ)) {a : ScalarH2 | ZeroFree a} ∧
    infDist (lp.single 2 (1:ℕ) (1 : ℂ)) {a : ScalarH2 | ZeroFree a} =
      Real.sqrt (1 - 2 / Real.exp 1) := by sorry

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

/-- Lemma 2.1, genuine symmetric double tile, unique residue and dilation
representatives, escape at every nonnegative scale and actual small cut. -/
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
      volume (K ∩ deletedFrequency T) < ENNReal.ofReal η := by sorry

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

/-- The frequency-space affine atom, with normalized Jacobian and actual
characters on the unit torus. This is the Fourier form of translated dilations. -/
def FrequencyAtom {d : ℕ} (B : Aut d) (j : ℤ) (k : ZVec d) (F G : L2 d) : Prop :=
  G =ᵐ[volume] fun x => (Real.sqrt ((detAbs B)^(-j)) : ℂ) *
    F ((B ^ (-j)) x) *
      UnitAddTorus.mFourier k (fun i => (((B ^ (-j)) x i : ℝ) : UnitAddCircle))

def latticeBox (d n : ℕ) : Finset (ZVec d) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(n:ℤ)) (n:ℤ))

/-- The manuscript's C_K counts exactly the integer translates of the
half-open fundamental cube that have nonempty intersection with K. The box
is merely a finite enumeration bound and contributes no unused translates. -/
def centeredCube (d : ℕ) : Set (X d) := {x | ∀ i, -1/2 ≤ x i ∧ x i < 1/2}
def meetingTranslations {d : ℕ} (K : Set (X d)) (n : ℕ) : Finset (ZVec d) := by
  classical
  exact (latticeBox d n).filter (fun k =>
    (K ∩ (fun x : X d => x+latticeVec k) '' centeredCube d).Nonempty)

/-- The finite enumeration includes every and only the true meeting translates. -/
theorem proposition_4_1_active_count (d : ℕ) (K : Set (X d)) (R : ℝ) (n : ℕ)
    (hK : ∀ x ∈ K, ‖x‖ ≤ R) (hn : R+1 ≤ n) (k : ZVec d) :
    k ∈ meetingTranslations K n ↔
      (K ∩ (fun x : X d => x+latticeVec k) '' centeredCube d).Nonempty := by sorry

def lowerFactor (β δ : ℝ) : ℝ := (Real.sqrt (β^2 + 4*δ^2) - β)/2
def upperFactor (β δ : ℝ) : ℝ := (Real.sqrt (β^2 + 4*δ^2) + β)/2

abbrev Coefficients (d : ℕ) := ℓ²(WaveIndex d, ℂ)

/-- The cut synthesis is represented in actual coefficient space by first
synthesizing the reference tile atoms with a unitary U. A bounded endomorphism
N of coefficient space synthesizes the edited h via U ∘ N. -/
def CutSynthesis {d : ℕ} {D : Dilation d} {T : Tile d D} (P : CutData T)
    (F Ψ : L2 (d+1)) (U : Coefficients (d+1) ≃ₗᵢ[ℂ] L2 (d+1))
    (N : Coefficients (d+1) →L[ℂ] Coefficients (d+1)) : Prop :=
  F =ᵐ[volume] P.h ∧ Ψ =ᵐ[volume] (waveletTile T).indicator (fun _ => (1:ℂ)) ∧
  (∀ v : WaveIndex (d+1), FrequencyAtom D.B v.1 v.2 Ψ (U (lp.single 2 v 1))) ∧
  (∀ v : WaveIndex (d+1), FrequencyAtom D.B v.1 v.2 F (U (N (lp.single 2 v 1))))

/-- Proposition 3.1: true reference and cut synthesis, and actual nilpotence.
No existence of an abstract square-zero operator is assumed. -/
theorem proposition_3_1 (d : ℕ) {D : Dilation d} {T : Tile d D} (P : CutData T) :
    ∃ (F Ψ : L2 (d+1)) (U : Coefficients (d+1) ≃ₗᵢ[ℂ] L2 (d+1))
      (N : Coefficients (d+1) →L[ℂ] Coefficients (d+1)),
      CutSynthesis P F Ψ U N ∧ (∀ x, N (N x) = 0) ∧
      ‖N‖ ≤ Real.sqrt (((P.N : ℝ≥0∞) * ENNReal.ofReal (P.M^2) *
        (meetingTranslations P.K P.n).card).toReal) := by sorry

/-- Proposition 4.1: exact optimal Riesz bounds and the annular bound for
the very same cut endomorphism. The nilpotence is again an output. -/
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
          ((1+Int.toNat ⌊Real.log (b/a)/Real.log (1/c)⌋ : ℕ) : ℝ))) := by sorry

end
end PalomarR157
