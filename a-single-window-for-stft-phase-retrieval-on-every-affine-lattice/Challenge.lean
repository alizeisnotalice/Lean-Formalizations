module
public import Mathlib
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BigOperators
set_option maxHeartbeats 2000000
namespace R551Public

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def radius {d : ℕ} (x : Space d) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)

def decay {d : ℕ} (x : Space d) : ℝ :=
  Real.sqrt (radius x) + radius x * (1 - Real.cos (Real.log (radius x)))

def phase {d : ℕ} (x : Space d) : ℝ := radius x ^ (3 / 2 : ℝ)

def explicitWindow {d : ℕ} (x : Space d) : ℝ :=
  Real.exp (-decay x) * (2 + Real.cos (phase x))

section Grid
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable [NormedSpace ℝ E] [NormedSpace ℝ F]
variable {n : ℕ}
def integerCoordinates (n : ℕ) : (Fin n → ℤ) →+ (Fin n → ℝ) where
  toFun k i := k i
  map_zero' := by ext i; simp
  map_add' k l := by ext i; simp

def FullRankAffinePoint (A : (Fin n → ℝ) ≃L[ℝ] (E × F))
    (base z : E × F) : Prop :=
  ∃ k : Fin n → ℤ, z = base + A (fun i => (k i : ℝ))

end Grid

def angularModulation {d : ℕ} (ξ t : Space d) : ℂ :=
  Complex.exp ((-(⟪ξ,t⟫:ℝ):ℂ)*Complex.I)

def actualSTFT {d : ℕ} (w f : Space d → ℂ) (z : Space d × Space d) : ℂ :=
  ∫ t, f t * w (t-z.1) * angularModulation z.2 t

def exponentialMoment {d : ℕ} (σ : ℝ) (f : Space d → ℂ) : Prop :=
  Integrable (fun t => ‖f t‖ * Real.exp (σ*‖t‖))

def exponentialSignal {d : ℕ} (f : Space d → ℂ) : Prop :=
  MemLp f 2 volume ∧ ∃ σ : ℝ, 0<σ ∧ exponentialMoment σ f

def actualPhaseEquivalent {d : ℕ} (f g : Space d → ℂ) : Prop :=
  ∃ c : ℂ, ‖c‖=1 ∧ f =ᵐ[volume] fun t => c*g t

def actualRetrieval {d : ℕ} (w : Space d → ℂ) (signalClass : (Space d → ℂ) → Prop) : Prop :=
  ∀ (A : (Fin (2*d) → ℝ) ≃L[ℝ] (Space d × Space d)) b
    (S : Set (Space d × Space d)), S.Finite →
    ∀ f g, signalClass f → signalClass g →
      (∀ z, FullRankAffinePoint A b z → z∉S →
        ‖actualSTFT w f z‖=‖actualSTFT w g z‖) → actualPhaseEquivalent f g

theorem angularModulation_norm {d : ℕ} (ξ t : Space d) : ‖angularModulation ξ t‖=1 := by
  unfold angularModulation
  rw [Complex.norm_exp]
  simp

theorem angularModulation_continuous {d : ℕ} (ξ : Space d) :
    Continuous (angularModulation ξ) := by
  unfold angularModulation
  fun_prop

def outside {d : ℕ} (R : ℝ) : Set (Space d) := {t | R<‖t‖}

def eL2 {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] (f : X→E) (μ : Measure X) :=
  eLpNorm f 2 μ

def timeTailClass {d : ℕ} (ε : ℕ→ℝ) (f : Space d→ℂ) : Prop :=
  MemLp f 2 volume ∧ ∃ C s : ℝ, 0<C ∧ 0<s ∧ ∀ R : ℕ,
    (eL2 f (volume.restrict (outside R))).toReal≤C*(ε R)^s

abbrev ComplexL2 (d : ℕ) := Lp ℂ 2 (volume : Measure (Space d))

abbrev RealL2 (d : ℕ) := Lp ℝ 2 (volume : Measure (Space d))

abbrev PositiveL2 (d : ℕ) := {w : RealL2 d // ∀ᵐ t ∂volume, 0≤w t}

def tailGoodComplex {d : ℕ} (ε : ℕ→ℝ) : Set (ComplexL2 d) :=
  {w | actualRetrieval (w : Space d→ℂ) (timeTailClass ε)}

def tailGoodReal {d : ℕ} (ε : ℕ→ℝ) : Set (RealL2 d) :=
  {w | actualRetrieval (fun t=>(w t:ℂ)) (timeTailClass ε)}

def tailGoodPositive {d : ℕ} (ε : ℕ→ℝ) : Set (PositiveL2 d) :=
  {w | w.val∈tailGoodReal ε}

abbrev AffineCoords (d : ℕ) := Fin (2*d)→ℝ

abbrev AffineSpace (d : ℕ) := Space d×Space d

def projectionSlope {d : ℕ} (p : Fin (3*d)→ℕ) : Option (Fin (3*d))→ℝ
  | none => 0
  | some i => Real.sqrt (p i)

def projectionMap (d : ℕ) (c : ℝ) : AffineSpace d→ₗ[ℝ] Space d :=
  c • LinearMap.fst ℝ (Space d) (Space d)+LinearMap.snd ℝ (Space d) (Space d)

def projectedLattice {d : ℕ} (A : AffineCoords d ≃L[ℝ] AffineSpace d) (b : AffineSpace d)
    (c : ℝ) (k : Fin (2*d)→ℤ) : Space d :=
  projectionMap d c (A (integerCoordinates (2*d) k)+b)

abbrev SupportHilbert {d : ℕ} (K : Set (Space d)) :=
  Lp ℂ 2 (volume.restrict K)

theorem memLp_translated {d : ℕ} {w : Space d → ℂ}
    (hw : MemLp w 2 volume) (x : Space d) : MemLp (fun t => w (t-x)) 2 volume := by
  simpa [Function.comp_def,sub_eq_add_neg] using
    hw.comp_measurePreserving (measurePreserving_add_right volume (-x))

def actualSampleFunction {d : ℕ} (w : Space d → ℂ) (z : Space d × Space d) :=
  fun t => star (w (t-z.1)*angularModulation z.2 t)

theorem sample_memLp {d : ℕ} {w : Space d → ℂ} (hw : MemLp w 2 volume)
    (z : Space d × Space d) : MemLp (actualSampleFunction w z) 2 volume := by
  have ht := memLp_translated hw z.1
  apply ht.norm.mono
  · exact Complex.continuous_conj.comp_aestronglyMeasurable
      (ht.aestronglyMeasurable.mul (angularModulation_continuous _).aestronglyMeasurable)
  · filter_upwards with t
    simp [actualSampleFunction,norm_mul,angularModulation_norm]

def supportedSample {d : ℕ} (K : Set (Space d)) (w : Space d → ℂ) (hw : MemLp w 2 volume)
    (z : Space d × Space d) : SupportHilbert K :=
  ((sample_memLp hw z).restrict K).toLp _

def supportedSTFT {d : ℕ} (K : Set (Space d)) (w : Space d → ℂ) (f : SupportHilbert K)
    (z : Space d × Space d) :=
  ∫ t, f t * w (t-z.1)*angularModulation z.2 t ∂(volume.restrict K)

def supportedRetrieval {d : ℕ} (K : Set (Space d)) (w : Space d→ℂ)
    (z : ℕ → Space d × Space d) : Prop :=
  ∀ f g : SupportHilbert K, (∀ j, ‖supportedSTFT K w f (z j)‖=‖supportedSTFT K w g (z j)‖) →
    ∃ c : ℂ, ‖c‖=1 ∧ f=c • g

section FiniteGram
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
def analysisVector (u : ι → E) (c : ι → ℂ) : E := ∑ i, c i • u i

def coefficientPairing (a c : ι → ℂ) : ℂ := ∑ i, c i * a i

def quadraticFeasible (u : ι → E) (a : ι → ℂ) : Prop :=
  ∀ c : ι → ℂ, ‖coefficientPairing a c‖ ≤ ‖analysisVector u c‖

def gramFeasible (u : ι → E) (a : ι → ℂ) : Prop :=
  quadraticFeasible u (fun i => star (a i))

def gramDefect (u : ι → E) (a : ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => ⟪u i, u j⟫_ℂ - a i * star (a j)

end FiniteGram
section GramDistance
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
def phaseDistance (x y : E) : ℝ :=
  Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ‖⟪x, y⟫_ℂ‖)

end GramDistance
section GramProgram
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
def gramFamily (e h : Nat → E) (m N : Nat) : Fin m ⊕ Fin N → E :=
  Sum.elim (fun i => e i) (fun i => h i)

def coordinates {m : Nat} (a : Fin m → ℂ) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 a

def GramAdmissible (e h : Nat → E) (m N : Nat) (τ : ℝ)
    (a b : Fin m ⊕ Fin N → ℂ) : Prop :=
  gramFeasible (gramFamily e h m N) a ∧ gramFeasible (gramFamily e h m N) b ∧
    ∀ j : Fin N, ‖‖a (Sum.inr j)‖ - ‖b (Sum.inr j)‖‖ ≤ τ

def gramObjective {m N : Nat} (a b : Fin m ⊕ Fin N → ℂ) : ℝ :=
  phaseDistance (coordinates (a ∘ Sum.inl)) (coordinates (b ∘ Sum.inl))

def gramValue (e h : Nat → E) (m N : Nat) (τ : ℝ) : ℝ :=
  sSup {r | ∃ a b, GramAdmissible e h m N τ a b ∧ r = gramObjective a b}

def RetrievesPhase (h : Nat → E) : Prop :=
  ∀ x y : E, (∀ j : Nat, ‖⟪h j, x⟫_ℂ‖ = ‖⟪h j, y⟫_ℂ‖) →
    ∃ z : ℂ, ‖z‖ = 1 ∧ x = z • y

end GramProgram
def gradientSq {d : ℕ} (u : SchwartzMap (Space d) ℂ) (t : Space d) : ℝ :=
  ∑ i, ‖fderiv ℝ u t (stdOrthonormalBasis ℝ (Space d) i)‖^2

def gradientL2 {d : ℕ} (u : SchwartzMap (Space d) ℂ) : ℝ :=
  Real.sqrt (∫ t,gradientSq u t)

abbrev BoxOp (d : ℕ) := AffineCoords d →L[ℝ] AffineSpace d

abbrev BoxIndex (d : ℕ) := (Fin d ⊕ Fin d) × Fin (2*d)

def boxMatrix (d : ℕ) : (AffineCoords d →ₗ[ℝ] AffineSpace d) ≃ₗ[ℝ]
    Matrix (Fin d ⊕ Fin d) (Fin (2*d)) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin (2*d)))
    ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.prod (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)

def boxFlatten (d : ℕ) : Matrix (Fin d ⊕ Fin d) (Fin (2*d)) ℝ ≃ₗ[ℝ]
    (BoxIndex d→ℝ) where
  toFun A i := A i.1 i.2
  invFun a := Matrix.of fun j k=>a (j,k)
  left_inv A := by ext i j; rfl
  right_inv a := by funext i; cases i; rfl
  map_add' A B := rfl
  map_smul' c A := rfl

def boxCoordLinear (d : ℕ) : BoxOp d ≃ₗ[ℝ] (BoxIndex d → ℝ) :=
  LinearMap.toContinuousLinearMap.symm.trans ((boxMatrix d).trans (boxFlatten d))

def boxCoord (d : ℕ) : BoxOp d ≃L[ℝ] (BoxIndex d → ℝ) :=
  (boxCoordLinear d).toContinuousLinearEquiv

structure RationalBox (d : ℕ) where
  center : BoxIndex d → ℚ
  width : BoxIndex d → ℚ
  positive : ∀ i, 0 < width i

def RationalBox.centerOp {d : ℕ} (J : RationalBox d) : BoxOp d :=
  (boxCoord d).symm fun i => (J.center i : ℝ)

def RationalBox.carrier {d : ℕ} (J : RationalBox d) : Set (BoxOp d) :=
  {A | ∀ i, |boxCoord d A i-(J.center i:ℝ)| ≤ (J.width i:ℝ)}

def RationalBox.delta {d : ℕ} (J : RationalBox d) : ℝ :=
  2*‖(boxCoord d).symm.toContinuousLinearMap‖*∑ i, (J.width i:ℝ)

def boxIndexNorm {d : ℕ} (k : Fin (2*d) → ℤ) : ℝ≥0 :=
  ‖(WithLp.toLp 2 (integerCoordinates (2*d) k) : EuclideanSpace ℝ (Fin (2*d)))‖₊

def boxL {d : ℕ} (k : ℕ→Fin (2*d)→ℤ) (N : ℕ) : ℝ :=
  ((Finset.range N).sup fun j=>boxIndexNorm (k j) : ℝ≥0)

def boxSample {d : ℕ} (K : Set (Space d)) (w : ComplexL2 d)
    (k : ℕ→Fin (2*d)→ℤ) (A : BoxOp d) (j : ℕ) : SupportHilbert K :=
  supportedSample K w (Lp.memLp w) (A (integerCoordinates (2*d) (k j)))

def retainedBox {d : ℕ} (K : Set (Space d)) (w : ComplexL2 d)
    (e : HilbertBasis ℕ ℂ (SupportHilbert K)) (k : ℕ→Fin (2*d)→ℤ)
    (u : ℕ→SchwartzMap (Space d) ℂ) (R : ℝ) (m : ℕ) (J : RationalBox d) : Prop :=
  (∀ A∈J.carrier, ContinuousLinearMap.IsInvertible A) ∧
  (∀ A∈J.carrier, ∀ B∈J.carrier, dist A B≤(2:ℝ)⁻¹^m) ∧
  ∃ N≥m, ∃ i : ℕ,
    gramValue e (boxSample K w k J.centerOp) m N (1/(N:ℝ))<1/(m:ℝ) ∧
    2*(2*‖w-(u i).toLp 2 volume‖+
      J.delta*boxL k N*(gradientL2 (u i)+R*‖w‖))<1/(N:ℝ)

def literalStatement_theorem_1_1 : Prop :=
  ∀ {d : ℕ} (hd : 0<d),
    (∀ x : Space d, 0<explicitWindow x) ∧
    (∀ x y : Space d, ‖x‖=‖y‖ → explicitWindow x=explicitWindow y) ∧
    AnalyticOnNhd ℝ (explicitWindow (d:=d)) Set.univ ∧
    (∃ w : SchwartzMap (Space d) ℝ, ∀ x, w x=explicitWindow x) ∧
    actualRetrieval (fun t : Space d => (explicitWindow t:ℂ)) exponentialSignal

def literalStatement_theorem_1_2_exists : Prop :=
  ∀ {d : ℕ} (hd : 0<d) (ε : ℕ→ℝ)
    (hpos : ∀ n,0<ε n) (hlim : Tendsto ε atTop (𝓝 0)),
    ∃ w : Space d→ℝ, (∀ t,0<w t) ∧ AnalyticOnNhd ℝ w univ ∧ Integrable w ∧
      MemLp w 2 volume ∧ (∀ n,MemLp (iteratedFDeriv ℝ n w) 2 volume) ∧
      actualRetrieval (fun t=>(w t:ℂ)) (timeTailClass ε)

def literalStatement_theorem_1_2_category : Prop :=
  ∀ {d : ℕ} (hd : 0<d) (ε : ℕ→ℝ)
    (hpos : ∀ n,0<ε n) (hlim : Tendsto ε atTop (𝓝 0)),
    (Dense (tailGoodComplex (d:=d) ε) ∧ IsGδ (tailGoodComplex (d:=d) ε)) ∧
    (Dense (tailGoodReal (d:=d) ε) ∧ IsGδ (tailGoodReal (d:=d) ε)) ∧
    (Dense (tailGoodPositive (d:=d) ε) ∧ IsGδ (tailGoodPositive (d:=d) ε))

def literalStatement_proposition_4_1_guarantee : Prop :=
  ∀ {d : ℕ} (p : Fin (3*d)→ℕ)
    (hp : ∀ i,Nat.Prime (p i)) (hpinj : Function.Injective p)
    (A : AffineCoords d ≃L[ℝ] AffineSpace d) (b : AffineSpace d),
    ∃ j : Option (Fin (3*d)), DenseRange (projectedLattice A b (projectionSlope p j))

def literalStatement_proposition_4_1_optimal : Prop :=
  ∀ {d : ℕ} (S : Finset ℝ) (hS : S.card≤3*d),
    ∃ A : AffineCoords d≃L[ℝ]AffineSpace d, ∀ c∈S, ¬DenseRange (projectedLattice A 0 c)

def literalStatement_theorem_5_1 : Prop :=
  ∀ {d : ℕ} (K : Set (Space d)) (w : Space d→ℂ)
    (hw : MemLp w 2 volume) (e : HilbertBasis ℕ ℂ (SupportHilbert K))
    (z : ℕ → Space d × Space d),
    (supportedRetrieval K w z ↔ ∀ m : ℕ, 0 < m → ∃ N ≥ m,
      gramValue e (fun j => supportedSample K w hw (z j)) m N (1/(N:ℝ)) < 1/(m:ℝ)) ∧
    (supportedRetrieval K w z → ∀ m : ℕ,
      Tendsto (fun N : ℕ => gramValue e (fun j => supportedSample K w hw (z j)) m N
        (1/(N:ℝ))) atTop (𝓝 0))

def literalStatement_theorem_5_1_null : Prop :=
  ∀ {d : ℕ} {K : Set (Space d)} (hK : volume K=0)
    (w : Space d→ℂ) (z : ℕ→Space d×Space d),
    supportedRetrieval K w z

def literalStatement_proposition_5_2 : Prop :=
  ∀ {d : ℕ} (K : Set (Space d)) (w : ComplexL2 d)
    (e : HilbertBasis ℕ ℂ (SupportHilbert K)) (k : ℕ→Fin (2*d)→ℤ)
    (u : ℕ→SchwartzMap (Space d) ℂ) (hu : DenseRange (fun j=> (u j).toLp 2 volume))
    {R : ℝ} (hR : 0≤R) (hK : ∀ t∈K,‖t‖≤R),
    (∃ A : BoxOp d, A.IsInvertible ∧ supportedRetrieval K w (fun j=>A (integerCoordinates (2*d) (k j)))) ↔
    ∃ J : ℕ→RationalBox d, (∀ n, retainedBox K w e k u R (n+1) (J n)) ∧
      ∀ n,(J (n+1)).carrier⊆(J n).carrier

def literalStatement_proposition_5_2_countable_family : Prop :=
  ∀ {d : ℕ} (K : Set (Space d)) (w : ComplexL2 d)
    (e : HilbertBasis ℕ ℂ (SupportHilbert K)) (k : ℕ→Fin (2*d)→ℤ)
    {R : ℝ} (hR : 0≤R) (hK : ∀ t∈K,‖t‖≤R),
    ∃ u : ℕ→SchwartzMap (Space d) ℂ,
      DenseRange (fun j=>(u j).toLp 2 volume) ∧
      ((∃ A : BoxOp d, A.IsInvertible ∧ supportedRetrieval K w (fun j=>A (integerCoordinates (2*d) (k j)))) ↔
       ∃ J : ℕ→RationalBox d, (∀ n, retainedBox K w e k u R (n+1) (J n)) ∧
        ∀ n,(J (n+1)).carrier⊆(J n).carrier)

end R551Public

namespace PTZ.R551
open _root_.R551Public

theorem theorem_1_1 : literalStatement_theorem_1_1 := by
  sorry

theorem theorem_1_2_exists : literalStatement_theorem_1_2_exists := by
  sorry

theorem theorem_1_2_category : literalStatement_theorem_1_2_category := by
  sorry

theorem proposition_4_1_guarantee : literalStatement_proposition_4_1_guarantee := by
  sorry

theorem proposition_4_1_optimal : literalStatement_proposition_4_1_optimal := by
  sorry

theorem theorem_5_1 : literalStatement_theorem_5_1 := by
  sorry

theorem theorem_5_1_null : literalStatement_theorem_5_1_null := by
  sorry

theorem proposition_5_2 : literalStatement_proposition_5_2 := by
  sorry

theorem proposition_5_2_countable_family : literalStatement_proposition_5_2_countable_family := by
  sorry

end PTZ.R551
