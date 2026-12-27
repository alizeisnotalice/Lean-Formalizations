module

public import Mathlib
public import CaloricActualPublicV1Umbrella

@[expose] public section

namespace PalomarQ22
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction ContDiff Classical Gradient RealInnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Time := Metric.Snowflaking ℝ (1/2:ℝ) (by norm_num) (by norm_num)
-- Fix the identical Borel instances even when the proof imports a
-- definitionally equal instance for the original parabolic time.
local instance (priority := 10000) instMeasurableSpaceTime : MeasurableSpace Time := borel Time
local instance (priority := 10000) instBorelSpaceTime : BorelSpace Time := ⟨rfl⟩
abbrev ST (n : ℕ) := Space n × Time
abbrev Ordinary (n : ℕ) := Space n × ℝ
abbrev Paths (n : ℕ) := C(ℝ≥0, Space n)

def embed {n : ℕ} (z : Ordinary n) : ST n := (z.1, ⟨z.2⟩)
def reflectTime {n : ℕ} (z : ST n) : ST n := (z.1, ⟨-z.2.val⟩)
def coordPath {n : ℕ} (i : Fin n) (p : Paths n) : C(ℝ≥0, ℝ) :=
  ⟨fun t => p t i, by fun_prop⟩

/-- The Wiener probability is uniquely specified by its coordinate Brownian processes
and independence of the full coordinate paths, not by any exit or dimension result. -/
def standardWiener {n : ℕ} (P : Measure (Paths n)) : Prop :=
  IsProbabilityMeasure P ∧
  (∀ i : Fin n, IsBrownianReal (fun t p => p t i) P) ∧
  iIndepFun (fun i : Fin n => coordPath i) P

def canonicalWiener (n : ℕ) : Measure (Paths n) :=
  if h : ∃ P, standardWiener (n:=n) P then h.choose else 0

inductive Orientation where | past | future deriving DecidableEq

def movingPoint {n : ℕ} (c : Orientation) (z : ST n) (p : Paths n) (t : ℝ≥0) : ST n :=
  (z.1 + Real.sqrt 2 • p t, ⟨match c with
    | .past => z.2.val - (t:ℝ)
    | .future => z.2.val + (t:ℝ)⟩)

def firstOutside {n : ℕ} (c : Orientation) (D : Set (ST n)) (z : ST n) (p : Paths n) : ℝ≥0∞ :=
  ⨅ t : ℝ≥0, ⨅ (_ : movingPoint c z p t ∉ D), (t : ℝ≥0∞)

def physicalExit {n : ℕ} (c : Orientation) (D : Set (ST n)) (z : ST n) : Measure (ST n) :=
  Measure.map (fun p => movingPoint c z p ((firstOutside c D z p).toNNReal))
    ((canonicalWiener n).restrict {p | firstOutside c D z p < (∞ : ℝ≥0∞)})

def upperDim {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X) : ℝ≥0∞ :=
  sInf {s | ∃ E : Set X, MeasurableSet E ∧ μ Eᶜ = 0 ∧ s = dimH E}

def lowerDim {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X) : ℝ≥0∞ :=
  sInf {s | ∃ E : Set X, MeasurableSet E ∧ 0 < μ E ∧ s = dimH E}

def caloricDimension (n : ℕ) (c : Orientation) : ℝ≥0∞ :=
  sSup {s | ∃ D : Set (ST n), IsOpen D ∧ ∃ z ∈ D,
    physicalExit c D z ≠ 0 ∧ s = upperDim (physicalExit c D z)}

def packAt {X : Type*} [MetricSpace X] (s δ : ℝ≥0) (E : Set X) : ℝ≥0∞ :=
  sSup {v | ∃ A : Finset X, ∃ r : X → ℝ≥0,
    (↑A : Set X) ⊆ E ∧ (∀ x ∈ A, 0 < r x ∧ r x ≤ δ) ∧
    (↑A : Set X).PairwiseDisjoint (fun x => Metric.ball x (r x : ℝ)) ∧
    v = ∑ x ∈ A, (↑(2*r x):ℝ≥0∞)^(s:ℝ)}

def packPre {X : Type*} [MetricSpace X] (s : ℝ≥0) (E : Set X) : ℝ≥0∞ :=
  ⨅ δ : {δ : ℝ≥0 // 0 < δ}, packAt s δ E

def packOuter {X : Type*} [MetricSpace X] (s : ℝ≥0) (E : Set X) : ℝ≥0∞ :=
  ⨅ A : {A : ℕ → Set X // E ⊆ ⋃ j, A j}, ∑' j, packPre s (A.1 j)

def packingDim {X : Type*} [MetricSpace X] (E : Set X) : ℝ≥0∞ :=
  sInf {v | ∃ s : ℝ≥0, packOuter s E = 0 ∧ v = ↑s}

/-- Essential backward boundary; normal points see the past exterior arbitrarily
nearby, and semisingular points see strictly future interior arbitrarily nearby. -/
def normalBoundary {n : ℕ} (D : Set (ST n)) : Set (ST n) :=
  {e ∈ frontier D | ∀ r > 0, ∃ w ∉ D, w.2.val < e.2.val ∧ dist w e < r}

def essential {n : ℕ} (D : Set (ST n)) : Set (ST n) :=
  normalBoundary D ∪ ((frontier D\normalBoundary D) ∩
    {e | ∀ r > 0, ∃ w ∈ D, e.2.val < w.2.val ∧ dist w e < r})

def approach {n : ℕ} (D : Set (ST n)) (e : ST n) : Set (ST n) :=
  if e ∈ normalBoundary D then D else D ∩ {z | e.2.val < z.2.val}

def cylinder {n : ℕ} (x : Space n) (r a b : ℝ) : Set (Ordinary n) :=
  Metric.ball x r ×ˢ Ioo a b

def closedCylinder {n : ℕ} (x : Space n) (r a b : ℝ) : Set (Ordinary n) :=
  Metric.closedBall x r ×ˢ Icc a b

def parabolicBoundary {n : ℕ} (x : Space n) (r a b : ℝ) : Set (Ordinary n) :=
  (Metric.closedBall x r ×ˢ {a}) ∪ (Metric.sphere x r ×ˢ Icc a b)

def timePartial {n : ℕ} (h : Ordinary n → ℝ) (z : Ordinary n) : ℝ :=
  deriv (fun t => h (z.1,t)) z.2

def coordSecond {n : ℕ} (h : Ordinary n → ℝ) (z : Ordinary n) (i : Fin n) : ℝ :=
  deriv (deriv (fun t : ℝ => h (z.1 + t • EuclideanSpace.single i (1:ℝ), z.2))) 0

-- Fix the same real multiplication instance in both independent statements.
set_option backward.isDefEq.respectTransparency true in
attribute [local instance 10000] Real.instMul in
def classicalHeat {n : ℕ} (U : Set (Ordinary n)) (h : Ordinary n → ℝ) : Prop :=
  ContinuousOn h U ∧
  (∀ t, ContDiffOn ℝ 2 (fun x : Space n => h (x,t)) {x | (x,t) ∈ U}) ∧
  (∀ x : Space n, ContDiffOn ℝ 1 (fun t => h (x,t)) {t | (x,t) ∈ U}) ∧
  ContinuousOn (fun z => fderiv ℝ (fun x : Space n => h (x,z.2)) z.1) U ∧
  ContinuousOn (fun z => fderiv ℝ (fun x : Space n => fderiv ℝ (fun y : Space n => h (y,z.2)) x) z.1) U ∧
  ContinuousOn (timePartial h) U ∧
  ∀ z∈U, (∑ i : Fin n, coordSecond h z i) - timePartial h z = 0

def supertemperature {n : ℕ} (D : Set (ST n)) (v : ST n → EReal) : Prop :=
  LowerSemicontinuousOn v D ∧
  ∀ (x : Space n) (r a b : ℝ), 0 < r → a < b → embed '' closedCylinder x r a b ⊆ D →
    ∀ h : Ordinary n → ℝ, ContinuousOn h (closedCylinder x r a b) →
      classicalHeat (cylinder x r a b) h →
      (∀ z ∈ parabolicBoundary x r a b, (h z : EReal) ≤ v (embed z)) →
      ∀ z ∈ cylinder x r a b, (h z : EReal) ≤ v (embed z)

def heatPolar {n : ℕ} (F : Set (ST n)) : Prop :=
  ∃ v : ST n → EReal, supertemperature univ v ∧ (∀ z, 0 ≤ v z) ∧
    Dense {z | v z ≠ ⊤} ∧ ∀ z ∈ F, v z = ⊤

def admissibleUpper {n : ℕ} (D : Set (ST n)) (f : essential D → ℝ) (v : ST n → EReal) : Prop :=
  supertemperature D v ∧ (∃ a : ℝ, ∀ z∈D, (a:EReal)≤v z) ∧
    ∀ e : essential D, ∀ ε > 0,
      ∀ᶠ z in 𝓝[approach D e.val] e.val, ((f e - ε : ℝ):EReal) ≤ v z

def upperPerron {n : ℕ} (D : Set (ST n)) (f : essential D → ℝ) (z : ST n) : EReal :=
  sInf {v | ∃ h, admissibleUpper D f h ∧ v = h z}

def lowerPerron {n : ℕ} (D : Set (ST n)) (f : essential D → ℝ) (z : ST n) : EReal :=
  -upperPerron D (fun e => -f e) z

def regularAt {n : ℕ} (D : Set (ST n)) (e : essential D) : Prop :=
  ∀ f : essential D →ᵇ ℝ,
    Tendsto (upperPerron D f) (𝓝[approach D e.val] e.val) (𝓝 (f e:EReal)) ∧
    Tendsto (lowerPerron D f) (𝓝[approach D e.val] e.val) (𝓝 (f e:EReal))

def representsPerron {n : ℕ} (D : Set (ST n)) (z : ST n) (μ : Measure (essential D)) : Prop :=
  IsFiniteMeasure μ ∧ ∀ f : essential D →ᵇ ℝ,
    upperPerron D f z = ((∫ e, f e ∂μ):ℝ) ∧
    lowerPerron D f z = ((∫ e, f e ∂μ):ℝ)

def analyticCaloricDim (n : ℕ) : ℝ≥0∞ :=
  sSup {s | ∃ D : Set (ST n), IsOpen D ∧ IsConnected D ∧ ∃ z∈D,
    (∃ F, heatPolar F ∧ ∀ e : essential D, e.val ∉ F → regularAt D e) ∧
    ∃ μ : Measure (essential D), representsPerron D z μ ∧ s = upperDim (Measure.map Subtype.val μ)}

def caloricGap (n : ℕ) : ℝ := n+2-(analyticCaloricDim n).toReal

def harmonicExit {n : ℕ} (D : Set (Space n)) (x : Space n) : Measure (Space n) :=
  Measure.map Prod.fst (physicalExit .future (Prod.fst ⁻¹' D) (x,⟨0⟩))

def harmonicDim (n : ℕ) : ℝ≥0∞ :=
  sSup {s | ∃ D : Set (Space n), IsOpen D ∧ ∃ x∈D,
    harmonicExit D x ≠ 0 ∧ s = upperDim (harmonicExit D x)}
def harmonicGap (n : ℕ) : ℝ := n-(harmonicDim n).toReal






/-- The actual fundamental heat kernel, extended by zero at nonpositive lag. -/
def heatKernel {n : ℕ} (x : Space n) (t : ℝ) : ℝ :=
  if 0<t then (4*Real.pi*t)^(-(n:ℝ)/2)*Real.exp (-‖x‖^2/(4*t)) else 0

def green {n : ℕ} (μ : Measure (ST n)) (z : ST n) : ℝ :=
  heatKernel z.1 z.2.val -
    (∫⁻ y, ENNReal.ofReal (heatKernel (z.1-y.1) (z.2.val-y.2.val)) ∂μ).toReal

def ordinaryValue {n : ℕ} (z : ST n) : Ordinary n := (z.1,z.2.val)

def positiveGreen {n : ℕ} (μ : Measure (ST n)) (z : Ordinary n) : ℝ :=
  if 0<z.2 then green μ (embed z) else 0

/-- One concrete smooth nonnegative probability bump whose support lies strictly
inside the unit parabolic ball. The choice is fixed throughout the estimates. -/
def baseBump (n : ℕ) : ContDiffBump (0 : Ordinary n) :=
  ⟨1/4,1/2,by norm_num,by norm_num⟩
def bump (n : ℕ) (ε : ℝ) (z : Ordinary n) : ℝ :=
  (ε^(n+2))⁻¹ * ((baseBump n).normed volume) (ε⁻¹•z.1, (ε^2)⁻¹*z.2)

def smoothedGraph {n : ℕ} (μ : Measure (ST n)) (ε : ℝ) (z : Ordinary n) : ℝ :=
  (∫ y, positiveGreen μ y * bump n ε (z-y)) + ε^4

def smoothedSource {n : ℕ} (μ : Measure (ST n)) (ε : ℝ) (z : Ordinary n) : ℝ :=
  ∫ y, bump n ε (z-ordinaryValue y) ∂μ

def spatialGrad {n : ℕ} (v : Ordinary n → ℝ) (z : Ordinary n) : Space n :=
  gradient (fun x => v (x,z.2)) z.1

def spatialHess {n : ℕ} (v : Ordinary n → ℝ) (z : Ordinary n) : Space n →L[ℝ] Space n :=
  fderiv ℝ (fun x => gradient (fun y => v (y,z.2)) x) z.1

def largestCurvature {n : ℕ} (v : Ordinary n → ℝ) (z : Ordinary n) : ℝ :=
  sSup {a | ∃ e : Space n, ‖e‖=1 ∧ a=inner ℝ (spatialHess v z e) e}

def defect {n : ℕ} (v : Ordinary n → ℝ) (z : Ordinary n) : ℝ :=
  (∑ i : Fin n, coordSecond v z i) - timePartial v z

def opening {n : ℕ} (v : Ordinary n → ℝ) (a0 : ℝ) (z : Ordinary n) : ℝ :=
  max a0 (max (largestCurvature v z) (max (-timePartial v z) (‖spatialGrad v z‖^2/(2*v z))))

def contactVertex {n : ℕ} (v : Ordinary n → ℝ) (a : ℝ) (z : Ordinary n) : Ordinary n :=
  (z.1 - a⁻¹ • spatialGrad v z, z.2 + v z/a - ‖spatialGrad v z‖^2/(2*a^2))

def jacobian {n : ℕ} (v : Ordinary n → ℝ) (a : ℝ) (z : Ordinary n) : ℝ :=
  LinearMap.det (fderiv ℝ (contactVertex v a) z).toLinearMap

def spatialDet {n : ℕ} (v : Ordinary n → ℝ) (a : ℝ) (z : Ordinary n) : ℝ :=
  LinearMap.det ((ContinuousLinearMap.id ℝ (Space n) - a⁻¹ • spatialHess v z).toLinearMap)

def fisher {n : ℕ} (φ v : Ordinary n → ℝ) : ℝ :=
  ∫ z, φ z^2 * ‖spatialGrad v z‖^2 / v z

def sourceEntropy {n : ℕ} (φ f : Ordinary n → ℝ) : ℝ :=
  ∫ z, φ z^2 * f z * Real.log (f z)

def sourceMass {n : ℕ} (φ f : Ordinary n → ℝ) : ℝ := ∫ z, φ z^2 * f z






/-- Actual stationary length-biased renewal clock, with unit windows and gap 26+Exp(1). -/
abbrev RenewalData := ℤ→ℝ
abbrev Phase := RenewalData×ℝ

def gap (wData : RenewalData) (j : ℤ) : ℝ := 26+max 0 (wData j)
def ordinaryGaps : Measure RenewalData := Measure.infinitePi (fun _ : ℤ => expMeasure 1)
def phaseLaw : Measure Phase :=
  (1/27:ℝ≥0∞) • ((ordinaryGaps.prod volume).restrict {w | 0≤w.2 ∧ w.2<gap w.1 0})

def palmPoint (wData : RenewalData) (j : ℤ) : ℝ :=
  if 0≤j then ∑ i ∈ Finset.range j.toNat, gap wData (i:ℤ)
  else -(∑ i ∈ Finset.range (-j).toNat, gap wData (-((i:ℤ)+1)))

def onset (w : Phase) (j : ℤ) : ℝ := palmPoint w.1 j-w.2

def openWindows (scale : ℝ) (w : Phase) : Set ℝ :=
  ⋃ j:ℤ, Ioo (scale*onset w j) (scale*(onset w j+1))

def physicalWindowSet (ℓ2 : ℝ) (u : ℤ→ℝ) : Set ℝ :=
  ⋃ j:ℤ, Ioo (u j) (u j+ℓ2)

def fixedListTarget (C : Set (Space 1)) (B : ℕ) (a : ℝ) (u : ℕ→ℤ→ℝ) (N : Option ℕ) : Set (ST 1) :=
  {z | z.1∈C ∧ ∀ j : ℕ, (N=none ∨ ∃ k, N=some k ∧ j<k) →
    z.2.val ∉ physicalWindowSet (a/(B:ℝ)^j) (u j)}

def fixedHittingDefect (D : Set (ST 1)) (c : Orientation) (z : ST 1) (H : ℝ) : ℝ :=
  ∫ p, (if firstOutside c Dᶜ z p=(∞ : ℝ≥0∞) then 1 else
      1-Real.exp (-(firstOutside c Dᶜ z p).toReal/H^2)) ∂canonicalWiener 1


abbrev Word (k : ℕ) := Fin k→Bool
abbrev Digits := ℕ→Bool

def b : ℝ := (1/2:ℝ)^18
def bit (e : Bool) : ℝ := if e then 1 else 0
def realPoint (x : ℝ) : Space 1 := WithLp.toLp 2 (fun _=>x)

def cantorValue (ρ : ℝ) (e : Digits) : ℝ := -b*(∑' j, bit (e j)*ρ^j)
def physicalCantor (ρ : ℝ) : Set (Space 1) := Set.range (fun e => realPoint (cantorValue ρ e))
def labelGroup (ρ : ℝ) (k : ℕ) (e : Word k) : Set (Space 1) :=
  (fun u : Digits => realPoint (cantorValue ρ u)) '' {u | ∀ i:Fin k, u i=e i}
def normalGroup (ρ : ℝ) (k : ℕ) (e : Word k) : Set (Space 1) :=
  (fun x => (ρ^(k-1))⁻¹ • x) '' labelGroup ρ k e
def normalCantor (ρ : ℝ) (k : ℕ) : Set (Space 1) := ⋃ e:Word k, normalGroup ρ k e

def normalRepresentative (ρ : ℝ) (k : ℕ) (e : Word k) : Space 1 :=
  realPoint (-b*(∑ i:Fin k, bit (e i)*ρ^i.val)/ρ^(k-1))
def representativeArray (ρ : ℝ) (k : ℕ) : Set (Space 1) := Set.range (normalRepresentative ρ k)
def siblingPair (ρ : ℝ) (k : ℕ) (e : Word k) : Set (Space 1) :=
  {normalRepresentative ρ k e, normalRepresentative ρ k (fun i => if i.val+1=k then !e i else e i)}

def groupMark (A : Word k → Set (Space 1)) (x : Space 1) : Word k :=
  if h : ∃ e, x∈A e then h.choose else fun _=>false

/-- The two points are centered for the symmetric two-ray calculation. The
distance is the paper's b; all launches and hits are translated together. -/
def pairPoint (side : Bool) : Space 1 := realPoint (if side then -b/2 else b/2)
def pairPoints : Set (Space 1) := {pairPoint false,pairPoint true}
def pairTarget (w : Phase) : Set (ST 1) := {z | z.1∈pairPoints ∧ z.2.val∉openWindows 1 w}
def pairState (side : Bool) (t : ℝ) : ST 1 := (pairPoint side,⟨t⟩)
def pairInputLaw : Measure (Phase×(ℝ×Paths 1)) := phaseLaw.prod (volume.prod (canonicalWiener 1))
def pairTime (side : Bool) (w : Phase) (s : ℝ) (p : Paths 1) : ℝ≥0∞ :=
  firstOutside .future (pairTarget w)ᶜ (pairState side s) p
def pairArrival (side : Bool) (v : Phase×(ℝ×Paths 1)) : ST 1 :=
  movingPoint .future (pairState side v.2.1) v.2.2 (pairTime side v.1 v.2.1 v.2.2).toNNReal
def pairJoint (side target : Bool) : Measure ((Phase×ℝ)×ℝ) :=
  Measure.map (fun v => ((v.1,(pairArrival side v).2.val),v.2.1))
    (pairInputLaw.restrict {v | pairTime side v.1 v.2.1 v.2.2<(∞ : ℝ≥0∞) ∧
      (pairArrival side v).1=pairPoint target})
def pairOutput (f : ℝ→ℝ≥0∞) (side target : Bool) : Measure (Phase×ℝ) :=
  Measure.map Prod.fst ((pairJoint side target).withDensity (f∘Prod.snd))

def qNorm {X : Type*} [MeasurableSpace X] (μ : Measure X) (q : ℝ) (f : X→ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, (f x)^q ∂μ)^(1/q)

def pairGain (θ : ℝ) : ℝ := 205/1000-(θ/2)*(1024+6*27)


abbrev Older (n : ℕ) := Fin n→Phase
abbrev Env (n : ℕ) := Older n×Phase
abbrev ListIn (n k : ℕ) := Older n×(ℝ×Word k)
abbrev ListOut (n k : ℕ) := Env n×(ℝ×Word k)

def olderLaw (n : ℕ) : Measure (Older n) := Measure.pi (fun _=>phaseLaw)
def listInReference (n k : ℕ) : Measure (ListIn n k) := (olderLaw n).prod (volume.prod Measure.count)
def listOutReference (n k : ℕ) : Measure (ListOut n k) := ((olderLaw n).prod phaseLaw).prod (volume.prod Measure.count)

def listWindows (B n : ℕ) (w : Env n) (j : Fin (n+1)) : Set ℝ :=
  openWindows ((B:ℝ)^(n-j.val)) (Fin.lastCases w.2 w.1 j)

def listTarget (B n : ℕ) (w : Env n) (C : Set (Space 1)) : Set (ST 1) :=
  {z | z.1∈C ∧ ∀ j : Fin (n+1), z.2.val∉listWindows B n w j}

/-- Arbitrary actual selected labels, including the full set of labels, one
representative per group, and either choice of sibling subcarriers. -/
abbrev SelectedInput (n : ℕ) (E : Type*) := Older n×(ℝ×E)
abbrev SelectedOutput (n : ℕ) (E : Type*) := Env n×(ℝ×E)
abbrev SelectedSample (n : ℕ) (E : Type*) := ((SelectedInput n E×Phase)×Space 1)×Paths 1

def selectedInputRef (n : ℕ) (E : Type*) [MeasurableSpace E] : Measure (SelectedInput n E) :=
  (olderLaw n).prod (volume.prod Measure.count)
def selectedOutputRef (n : ℕ) (E : Type*) [MeasurableSpace E] : Measure (SelectedOutput n E) :=
  ((olderLaw n).prod phaseLaw).prod (volume.prod Measure.count)
def selectedSample {n : ℕ} {E : Type*} [MeasurableSpace E] (κ : Kernel (SelectedInput n E) (Space 1)) :
    Measure (SelectedSample n E) :=
  (((selectedInputRef n E)⊗ₘKernel.const _ phaseLaw)⊗ₘκ.comap Prod.fst measurable_fst).prod (canonicalWiener 1)
def selectedEnv {n : ℕ} {E : Type*} (v : SelectedSample n E) : Env n := (v.1.1.1.1,v.1.1.2)
def selectedStart {n : ℕ} {E : Type*} (v : SelectedSample n E) : ST 1 := (v.1.2,⟨v.1.1.1.2.1⟩)
def selectedTime {n : ℕ} {E : Type*} (B : ℕ) (A : E→Set (Space 1)) (v : SelectedSample n E) :=
  firstOutside .future (listTarget B n (selectedEnv v) (⋃ e,A e))ᶜ (selectedStart v) v.2
def selectedPoint {n : ℕ} {E : Type*} (B : ℕ) (A : E→Set (Space 1)) (v : SelectedSample n E) :=
  movingPoint .future (selectedStart v) v.2 (selectedTime B A v).toNNReal
def selectedMark {E : Type*} [Nonempty E] (A : E→Set (Space 1)) (x : Space 1) : E :=
  if h:x∈⋃e,A e then (Set.mem_iUnion.mp h).choose else Classical.choice inferInstance
def selectedJoint {n : ℕ} {E : Type*} [MeasurableSpace E] [Nonempty E]
    (B : ℕ) (A : E→Set (Space 1)) (κ : Kernel (SelectedInput n E) (Space 1)) :
    Measure (SelectedOutput n E×SelectedInput n E) :=
  Measure.map (fun v=>((selectedEnv v,((selectedPoint B A v).2.val,
        selectedMark A (selectedPoint B A v).1)),v.1.1.1))
    ((selectedSample κ).restrict {v | (selectedStart v).2.val∈openWindows 1 v.1.1.2 ∧ selectedTime B A v<(∞ : ℝ≥0∞)})


/-- First permitted hit of arbitrary compact spatial set under the actual newest unit clock. -/
def unitTarget (C : Set (Space 1)) (w : Phase) : Set (ST 1) :=
  {z | z.1∈C ∧ z.2.val∉openWindows 1 w}

def markedOutput {k : ℕ} (A : Word k→Set (Space 1)) (C : Set (Space 1))
    (w : Phase) (z : ST 1) : Measure (ℝ×Word k) :=
  Measure.map (fun s => (s.2.val,groupMark A s.1)) (physicalExit .future (unitTarget C w)ᶜ z)

def totalVariation {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : ℝ≥0∞ :=
  if h : IsFiniteMeasure μ ∧ IsFiniteMeasure ν then
    letI : IsFiniteMeasure μ := h.1
    letI : IsFiniteMeasure ν := h.2
    (μ.toSignedMeasure-ν.toSignedMeasure).totalVariation univ
  else (∞ : ℝ≥0∞)


abbrev Family (N : ℕ) := Fin N→Phase
abbrev StageParam (N : ℕ) := Family N×ℝ

def familyLaw (N : ℕ) : Measure (Family N) := Measure.pi (fun _=>phaseLaw)

def phaseCycle (w : Phase) (t : ℝ) : ℤ := sSup {j:ℤ | onset w j≤t}

def phasePast (w : Phase) (t : ℝ) : ({j:ℤ // j<0}→ℝ)×ℝ :=
  let j := phaseCycle w t
  (fun i=>w.1 (j+i.val), t-onset w j)

def pastAt {N : ℕ} (r : Fin N→ℝ) (t : ℝ) (w : Family N) :=
  fun j=>phasePast (w j) (t/r j)

def pastMeasurable {N : ℕ} (r : Fin N→ℝ) (t : ℝ) : MeasurableSpace (Family N) :=
  MeasurableSpace.comap (pastAt r t) inferInstance

def newestIndependent {n : ℕ} {X : Type*} (f : StageParam (n+1)→X) : Prop :=
  ∀ w w' : Family (n+1), (∀ i:Fin n, w i.castSucc=w' i.castSucc) → ∀ t, f (w,t)=f (w',t)

def tailTarget {N : ℕ} (C : Set (Space 1)) (r : Fin N→ℝ) (w : Family N) (m : ℕ) : Set (ST 1) :=
  {z | z.1∈C ∧ ∀ j:Fin N, m≤j.val → z.2.val∉openWindows (r j) (w j)}

def chainTime {N : ℕ} (C : Set (Space 1)) (r : Fin N→ℝ) (w : Family N)
    (z : ST 1) (p : Paths 1) (m : ℕ) : ℝ≥0∞ :=
  firstOutside .future (tailTarget C r w m)ᶜ z p

def tailContact {N : ℕ} (C : Set (Space 1)) (r : Fin N→ℝ) (w : Family N)
    (z : ST 1) (p : Paths 1) (m : ℕ) : ST 1 :=
  movingPoint .future z p (chainTime C r w z p m).toNNReal

/-- A real conditional sample is the generalized inverse of its CDF
evaluated at a uniform random variable, then retracted to the carrier
using an actual given point. This is a measurable realization of any
incoming probability location law, including singular laws. -/
def quantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if 0<u∧u<1 then sInf {x|u≤cdf μ x} else 0
abbrev ChainSample (N : ℕ) := Family N×(ℝ×(ℝ×Paths 1))
def chainSampleLaw (N : ℕ) : Measure (ChainSample N) :=
  (familyLaw N).prod (volume.prod ((volume.restrict (Ioo 0 1)).prod (canonicalWiener 1)))
def chainParam {N : ℕ} (v : ChainSample N) : StageParam N := (v.1,v.2.1)
def sampledLocation {N : ℕ} (C : Set (Space 1)) (x0 : Space 1)
    (κ : Kernel (StageParam N) ℝ) (v : ChainSample N) : Space 1 :=
  let x := quantile (κ (chainParam v)) v.2.2.1
  if realPoint x∈C then realPoint x else x0
def chainStart {N : ℕ} (C : Set (Space 1)) (x0 : Space 1)
    (κ : Kernel (StageParam N) ℝ) (v : ChainSample N) : ST 1 := (sampledLocation C x0 κ v, ⟨v.2.1⟩)
def chainStep {N : ℕ} (C : Set (Space 1)) (r : Fin N→ℝ) (x0 : Space 1)
    (κ : Kernel (StageParam N) ℝ) (v : ChainSample N) (m i : Fin N) : Prop :=
  let t := (tailContact C r v.1 (chainStart C x0 κ v) v.2.2.2 m.val).2.val
  i< m ∧ t∈openWindows (r i) (v.1 i) ∧ ∀ j:Fin N,j< i→t∉openWindows (r j) (v.1 j)
def visitsIndex {n : ℕ} (C : Set (Space 1)) (r : Fin (n+1)→ℝ) (x0 : Space 1)
    (κ : Kernel (StageParam (n+1)) ℝ) (i : Fin (n+1)) : Set (ChainSample (n+1)) :=
  {v | ∃ P:List (Fin (n+1)),(Fin.last n::(P++[i])).IsChain (chainStep C r x0 κ v)}
def finalListEvent {n : ℕ} (C : Set (Space 1)) (r : Fin (n+1)→ℝ) (x0 : Space 1)
    (κ : Kernel (StageParam (n+1)) ℝ) (i : Fin (n+1)) : Set (ChainSample (n+1)) :=
  {v | (∃ L:List (Fin (n+1)),(Fin.last n::L).IsChain (chainStep C r x0 κ v) ∧
      (Fin.last n::L).getLast?=some i) ∧ ¬∃ j,chainStep C r x0 κ v i j}
def chainWeight {N : ℕ} (f : StageParam N→ℝ≥0∞) : Measure (ChainSample N) :=
  (chainSampleLaw N).withDensity (fun v=>f (chainParam v))
def finalListSubmeasure {n : ℕ} (C : Set (Space 1)) (r : Fin (n+1)→ℝ) (x0 : Space 1)
    (κ : Kernel (StageParam (n+1)) ℝ) (f : StageParam (n+1)→ℝ≥0∞) (i : Fin (n+1)) :
    Measure (Family (n+1)×(ℝ×Space 1)) :=
  Measure.map (fun v=>(v.1,((tailContact C r v.1 (chainStart C x0 κ v) v.2.2.2 0).2.val,
      (tailContact C r v.1 (chainStart C x0 κ v) v.2.2.2 0).1)))
    ((chainWeight f).restrict (finalListEvent C r x0 κ i ∩
      {v | chainTime C r v.1 (chainStart C x0 κ v) v.2.2.2 i.val<(∞ : ℝ≥0∞)}))


abbrev AllClocks := ℕ→Phase

def allClockLaw : Measure AllClocks := Measure.infinitePi (fun _=>phaseLaw)
def parameterRho (M : ℕ) : ℝ := (1/2:ℝ)^M
def clockTheta (M : ℕ) : ℝ := if M=43 then 5/(2:ℝ)^19 else (1/2:ℝ)^21
def clockGamma (M : ℕ) : ℝ := if M=43 then 68171701/(10:ℝ)^15 else clockTheta M/560

def stageTarget (ρ : ℝ) (k : ℕ) (w : Older k) : Set (ST 1) :=
  {z | z.1∈physicalCantor ρ ∧ ∀ j:Fin k, z.2.val∉openWindows (ρ^(2*j.val)) (w j)}

def stageInput (η : Measure (ST 1)) (k : ℕ) : Measure (Older k×(ST 1×Paths 1)) :=
  (olderLaw k).prod (η.prod (canonicalWiener 1))

def stageTime (ρ : ℝ) (k : ℕ) (v : Older k×(ST 1×Paths 1)) : ℝ≥0∞ :=
  firstOutside .future (stageTarget ρ k v.1)ᶜ v.2.1 v.2.2

def stagePoint (ρ : ℝ) (k : ℕ) (v : Older k×(ST 1×Paths 1)) : ST 1 :=
  movingPoint .future v.2.1 v.2.2 (stageTime ρ k v).toNNReal

def stageJoint (ρ : ℝ) (η : Measure (ST 1)) (k : ℕ) : Measure (ListIn k k) :=
  Measure.map (fun v=>(v.1,((stagePoint ρ k v).2.val,groupMark (labelGroup ρ k) (stagePoint ρ k v).1)))
    ((stageInput η k).restrict {v | stageTime ρ k v<(∞ : ℝ≥0∞)})

def stageEnergy (ρ : ℝ) (η : Measure (ST 1)) (k : ℕ) (q : ℝ) : ℝ≥0∞ :=
  ∫⁻ v, ((stageJoint ρ η k).rnDeriv (listInReference k k) v)^q ∂listInReference k k


def infiniteTarget (ρ : ℝ) (w : AllClocks) : Set (ST 1) :=
  {z | z.1∈physicalCantor ρ ∧ ∀ j:ℕ, z.2.val∉openWindows (ρ^(2*j)) (w j)}

def mixedHit (η : Measure (ST 1)) (c : Orientation) (C : Set (ST 1)) : Measure (ST 1) :=
  Measure.map (fun v=>movingPoint c v.1 v.2 (firstOutside c Cᶜ v.1 v.2).toNNReal)
    ((η.prod (canonicalWiener 1)).restrict {v | firstOutside c Cᶜ v.1 v.2<(∞ : ℝ≥0∞)})

def sourceGauge (s A r : ℝ) : ℝ := r^s*(Real.log (Real.exp 1/r))^A

def gaugeMeasure (s A : ℝ) : Measure (ST 1) := Measure.mkMetric
  (fun d => if d=0 then 0 else if d=(∞ : ℝ≥0∞) then (∞ : ℝ≥0∞) else ENNReal.ofReal (sourceGauge s A d.toReal))

def exponent (M : ℕ) (θ γ : ℝ) : ℝ := 2-Real.log (1-γ)/((M:ℝ)*θ*Real.log 2)
def logPower (θ : ℝ) : ℝ := 16+6/θ


def entranceWeight (C : Set (Space 1)) (y : Space 1) : ℝ :=
  heatKernel y 1 * min 1 ((Metric.infDist y C)^2)

def entranceLaw (C : Set (Space 1)) (t : ℝ) : Measure (ST 1) :=
  let Z : ℝ := ∫ y, entranceWeight C y
  Measure.map (fun y : Space 1=>(y,(⟨t⟩:Time)))
    (volume.withDensity (fun y=>ENNReal.ofReal (entranceWeight C y/Z)))

def boundedBlock (ρ : ℝ) (w : AllClocks) : Set (ST 1) :=
  infiniteTarget ρ w ∩ {z | z.2.val∈Icc 0 7}

def referenceBlockLaw (ρ : ℝ) (w : AllClocks) (c : Orientation) : Measure (ST 1) :=
  mixedHit (entranceLaw (physicalCantor ρ) (if c=.future then 0 else 7)) c (boundedBlock ρ w)


/-- Unnumbered normalized-contact uniqueness remark, tested by the actual derivative
of every smooth graph with zero spatial Hessian, not an abstract determinant premise. -/
def positiveValueSlope {n : ℕ} (a : ℝ) : Set (ℝ×Space n) :=
  {r | 0<r.1-‖r.2‖^2/(2*a)}
def alteredVertex {n : ℕ} (a : ℝ) (F : ℝ×Space n→ℝ) (v : Ordinary n→ℝ) (z : Ordinary n) : Ordinary n :=
  (z.1-a⁻¹•spatialGrad v z,z.2+F (v z,spatialGrad v z))


/-- Literal introductory half-space benchmark: actual elapsed-time/tangential law
with the printed strictly positive density, every pole and both clocks. -/
def tangential {n : ℕ} (i : Fin (n+1)) (x : Space (n+1)) : Space n :=
  WithLp.toLp 2 (fun j=>x (i.succAbove j))
def elapsed {n : ℕ} (c : Orientation) (z w : ST n) : ℝ :=
  match c with | .past => z.2.val-w.2.val | .future => w.2.val-z.2.val

def halfDensity {n : ℕ} (b u : ℝ) (y : Space n) : ℝ :=
  if 0<u then b*(4*Real.pi)^(-((n:ℝ)+1)/2)*u^(-((n:ℝ)+3)/2)*
    Real.exp (-(b^2+‖y‖^2)/(4*u)) else 0



end

-- The independent definitions above are paired across Challenge and Solution.
-- Keep the same local instance selection after closing their section.
attribute [local instance 10000] instMeasurableSpaceTime instBorelSpaceTime

open Caloric.Actual in
private theorem coord_eq_source {n : ℕ} (i : Fin n) (p : Paths n) :
    coordPath i p=scalarPath i p := by ext t;rfl

private theorem standardWiener_iff {n : ℕ} (P : Measure (Paths n)) :
    standardWiener P ↔ Caloric.Actual.WienerLaw P := by
  unfold standardWiener
  constructor
  · rintro ⟨h1,h2,h3⟩
    refine ⟨h1,h2,?_⟩
    have hEq : (fun i : Fin n => coordPath i) = (fun i : Fin n => Caloric.Actual.scalarPath i) := by funext i p; exact coord_eq_source i p
    rw [hEq] at h3
    exact h3
  · intro H
    refine ⟨H.probability,H.scalarBrownian,?_⟩
    have hEq : (fun i : Fin n => coordPath i) = (fun i : Fin n => Caloric.Actual.scalarPath i) := by funext i p; exact coord_eq_source i p
    rw [hEq]
    exact H.independent

theorem actual_wiener_spec (n : ℕ) : ∃! P : Measure (Paths n),standardWiener P := by
  refine ⟨Caloric.Actual.wienerMeasure n,(standardWiener_iff _).mpr (Caloric.Actual.wienerLaw_actual n),?_⟩
  intro P hP
  exact Caloric.Actual.actual_wiener_unique ((standardWiener_iff _).mp hP)

private theorem wiener_eq (n : ℕ) : canonicalWiener n=Caloric.Actual.wienerMeasure n := by
  let h:∃P:Measure (Paths n),standardWiener P := (actual_wiener_spec n).exists
  unfold canonicalWiener
  rw [dif_pos h]
  exact Caloric.Actual.actual_wiener_unique ((standardWiener_iff _).mp h.choose_spec)

private def clock : Orientation→Caloric.Actual.Clock
  | .past=>.backward
  | .future=>.forward

private theorem moving_eq {n : ℕ} (c : Orientation) (z : ST n) (p : Paths n) (t : ℝ≥0) :
    movingPoint c z p t=Caloric.Actual.trajectory (clock c) z p t := by cases c <;> rfl

private theorem exitTime_eq {n : ℕ} (c : Orientation) {D : Set (ST n)} (hD : IsOpen D)
    (z : ST n) (p : Paths n) : firstOutside c D z p=Caloric.Actual.exitTime (clock c) D z p := by
  by_cases h : (Caloric.Actual.hitTimes (clock c) D z p).Nonempty
  · have ht:= (Caloric.Actual.exitTime_ne_top_iff (clock c) D z p).mpr h
    have hL:=Caloric.Actual.exitTime_isLeast hD ht
    have hvalue : ↑(Caloric.Actual.exitTime (clock c) D z p).toNNReal = Caloric.Actual.exitTime (clock c) D z p := by
      exact ENNReal.coe_toNNReal ht
    unfold firstOutside
    simp_rw [moving_eq]
    apply le_antisymm
    · rw [←hvalue]
      exact iInf_le_of_le _ (iInf_le _ hL.1)
    · apply le_iInf
      intro t
      apply le_iInf
      intro hHit
      rw [←hvalue]
      exact_mod_cast hL.2 hHit
  · have ht : Caloric.Actual.exitTime (clock c) D z p=(∞ : ℝ≥0∞) := by
      by_contra hn
      exact h ((Caloric.Actual.exitTime_ne_top_iff (clock c) D z p).mp hn)
    rw [ht,eq_top_iff]
    unfold firstOutside
    simp_rw [moving_eq]
    exact le_iInf fun t=>le_iInf fun ht=>False.elim (h ⟨t,ht⟩)

private theorem exit_eq {n : ℕ} (c : Orientation) {D : Set (ST n)} (hD : IsOpen D) (z : ST n) :
    physicalExit c D z=Caloric.Actual.caloricMeasure (Caloric.Actual.wienerMeasure n) (clock c) D z := by
  unfold physicalExit Caloric.Actual.caloricMeasure Caloric.Actual.exitPoint Caloric.Actual.finiteExitSet
  simp_rw [exitTime_eq c hD,moving_eq,wiener_eq,lt_top_iff_ne_top]

private theorem upperDim_eq {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) : upperDim μ=Caloric.Actual.upperMeasureDim μ := by
  apply le_antisymm
  · unfold Caloric.Actual.upperMeasureDim
    exact le_iInf fun E=>le_iInf fun hE=>le_iInf fun hF=>sInf_le ⟨E,hE,hF,rfl⟩
  · apply le_sInf
    rintro s ⟨E,hE,hF,rfl⟩
    exact Caloric.Actual.upperMeasureDim_le_carrier μ hE hF

private theorem lowerDim_eq {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) : lowerDim μ=Caloric.Actual.lowerMeasureDim μ := by
  apply le_antisymm
  · unfold Caloric.Actual.lowerMeasureDim
    exact le_iInf fun E=>le_iInf fun hE=>le_iInf fun hF=>sInf_le ⟨E,hE,hF,rfl⟩
  · apply le_sInf
    rintro s ⟨E,hE,hF,rfl⟩
    exact Caloric.Actual.lowerMeasureDim_le_positive μ hE hF

private theorem dimension_eq (n : ℕ) (c : Orientation) :
    caloricDimension n c=Caloric.Actual.actualCaloricDimension n (clock c) := by
  unfold caloricDimension Caloric.Actual.actualCaloricDimension
  congr 1
  ext s
  constructor
  · rintro ⟨D,hD,z,hz,hμ,rfl⟩
    rw [exit_eq c hD] at hμ
    rw [exit_eq c hD,upperDim_eq]
    exact ⟨D,z,hz,hD,hμ,rfl⟩
  · rintro ⟨D,z,hz,hD,hμ,rfl⟩
    refine ⟨D,hD,z,hz,?_,?_⟩
    · rw [exit_eq c hD];exact hμ
    · rw [exit_eq c hD,upperDim_eq]

theorem theorem_1 (n : ℕ) (hn : 1 ≤ n) (c : Orientation) :
    ENNReal.ofReal ((n:ℝ)+1+1/4170) < caloricDimension n c ∧
    caloricDimension n c ≤ (n:ℝ≥0∞)+4/3 ∧
    ∃ D : Set (ST n), ∃ z∈D, IsOpen D ∧ IsConnected D ∧
      (∀ᵐ p ∂canonicalWiener n, firstOutside c D z p ≤ 7) ∧
      ENNReal.ofReal ((n:ℝ)+1+1/4170) < upperDim (physicalExit c D z) := by
  have H:=Caloric.Actual.actual_literal_theorem_one n (by omega) (clock c)
  rw [dimension_eq]
  refine ⟨H.1,H.2,?_⟩
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  obtain ⟨D,z,hz,hD,hC,hT,hDim⟩:=Caloric.Actual.actual_fixed_lower_both k (clock c)
  refine ⟨D,z,hz,hD,hC,?_,?_⟩
  · simp_rw [wiener_eq,exitTime_eq c hD];exact hT
  · rw [exit_eq c hD,upperDim_eq];exact hDim

private theorem packAt_eq {X : Type*} [MetricSpace X] (s δ : ℝ≥0) (E : Set X) :
    packAt s δ E=Caloric.Actual.packingAtScale s δ E := by
  unfold packAt Caloric.Actual.packingAtScale
  apply le_antisymm
  · apply sSup_le
    rintro v ⟨A,r,h1,h2,h3,rfl⟩
    exact le_iSup_of_le A (le_iSup_of_le r (le_iSup (fun _ : Caloric.Actual.IsBallPacking E δ A r =>
      ∑ x∈A,(↑(2*r x):ℝ≥0∞)^(s:ℝ)) ⟨h1,h2,h3⟩))
  · apply iSup_le
    intro A;apply iSup_le
    intro r;apply iSup_le
    intro h;exact le_sSup ⟨A,r,h.1,h.2.1,h.2.2,rfl⟩

private theorem packPre_eq {X : Type*} [MetricSpace X] (s : ℝ≥0) (E : Set X) :
    packPre s E=Caloric.Actual.packingPremeasure s E := by
  unfold packPre Caloric.Actual.packingPremeasure
  simp_rw [packAt_eq]
  apply le_antisymm
  · exact le_iInf fun δ=>le_iInf fun hδ=>iInf_le _ (⟨δ,hδ⟩ : {δ : ℝ≥0 // 0 < δ})
  · exact le_iInf fun δ=>iInf_le_of_le δ.val (iInf_le _ δ.property)

private theorem packOuter_eq {X : Type*} [MetricSpace X] (s : ℝ≥0) (E : Set X) :
    packOuter s E=Caloric.Actual.packingOuter s E := by
  unfold packOuter Caloric.Actual.packingOuter
  simp_rw [packPre_eq]
  apply le_antisymm
  · exact le_iInf fun A=>le_iInf fun hA=>iInf_le _ (⟨A,hA⟩ : {A : ℕ → Set X // E ⊆ ⋃ j, A j})
  · exact le_iInf fun A=>iInf_le_of_le A.val (iInf_le _ A.property)

private theorem packDim_eq {X : Type*} [MetricSpace X] (E : Set X) :
    packingDim E=Caloric.Actual.packingDimension E := by
  unfold packingDim Caloric.Actual.packingDimension
  simp_rw [packOuter_eq]
  apply le_antisymm
  · exact le_iInf fun s=>le_iInf fun hs=>sInf_le ⟨s,hs,rfl⟩
  · apply le_sInf
    rintro v ⟨s,hs,rfl⟩;exact iInf_le_of_le s (iInf_le _ hs)

-- Prevent imported proof-only instances from selecting a different
-- (definitionally equal) Borel structure in the strict comparison type.
attribute [-instance] Caloric.Actual.instMeasurableSpaceParTime Caloric.Actual.instBorelSpaceParTime in
theorem theorem_3 (n : ℕ) (hn : 1 ≤ n) :
    ∃ D : Set (ST n), ∃ z∈D, IsOpen D ∧ IsConnected D ∧
      (∀ᵐ p ∂canonicalWiener n, firstOutside .future D z p<1) ∧
      upperDim (physicalExit .future D z)=n ∧
      ∀ E, MeasurableSet E → 0 < physicalExit .future D z E → packingDim E=(n:ℝ≥0∞)+2 := by
  obtain ⟨D,z,hD,hC,hz,hT,hDim,hPack⟩:=Caloric.Actual.actual_literal_theorem_three (by omega:0<n)
  refine ⟨D,z,hz,hD,hC,?_,?_,?_⟩
  · simp_rw [wiener_eq,exitTime_eq .future hD];exact hT
  · rw [exit_eq .future hD,upperDim_eq];exact hDim
  · intro E hE hP
    rw [exit_eq .future hD] at hP
    rw [packDim_eq,hPack E hE hP]
    push_cast;rfl

set_option allowUnsafeReducibility true in
attribute [local reducible] essential normalBoundary Caloric.Actual.bgEssentialBoundary Caloric.Actual.bgSemiSingularBoundary Caloric.Actual.bgNormalBoundary Caloric.Actual.bgFutureApproach

private theorem essential_eq {n : ℕ} (D : Set (ST n)) : essential D=Caloric.Actual.bgEssentialBoundary D := rfl
private theorem normal_eq {n : ℕ} (D : Set (ST n)) : normalBoundary D=Caloric.Actual.bgNormalBoundary D := rfl
private theorem approach_eq {n : ℕ} (D : Set (ST n)) (e : ST n) : approach D e=Caloric.Actual.bgBoundaryApproach D e := rfl
private theorem reflect_eq {n : ℕ} (z : ST n) : reflectTime z=Caloric.Actual.timeReflect z := rfl
private theorem timePartial_eq {n : ℕ} (v : Ordinary n→ℝ) (z : Ordinary n) : timePartial v z=Caloric.Actual.bgTimePartial v z := rfl
private theorem coordSecond_eq {n : ℕ} (v : Ordinary n→ℝ) (z : Ordinary n) (i : Fin n) :
    coordSecond v z i=Caloric.Actual.bgSpaceSecond v z i := by
  unfold coordSecond Caloric.Actual.bgSpaceSecond Caloric.Actual.bgSpatialLine
  simp only [EuclideanSpace.basisFun_apply]

private theorem classicalHeat_eq {n : ℕ} (U : Set (Ordinary n)) (h : Ordinary n→ℝ) :
    classicalHeat U h ↔ Caloric.Actual.bgClassicalTemperature U h := by
  unfold classicalHeat Caloric.Actual.bgClassicalTemperature Caloric.Actual.bgC21 Caloric.Actual.bgLineDefect
  simp_rw [timePartial_eq,coordSecond_eq]
  tauto

private theorem supertemperature_eq {n : ℕ} (D : Set (ST n)) (v : ST n→EReal) :
    supertemperature D v ↔ Caloric.Actual.bgHypertemperature D v := by
  unfold supertemperature Caloric.Actual.bgHypertemperature Caloric.Actual.bgCylinderComparison
  simp_rw [classicalHeat_eq]
  rfl

private theorem heatPolar_eq {n : ℕ} (E : Set (ST n)) : heatPolar E ↔ Caloric.Actual.bgAnalyticallyHeatPolar E := by
  unfold heatPolar Caloric.Actual.bgAnalyticallyHeatPolar
  simp_rw [supertemperature_eq]

private theorem upperAdmissible_eq {n : ℕ} (D : Set (ST n)) (f : essential D→ᵇℝ) (v : ST n→EReal) :
    admissibleUpper D f v ↔ Caloric.Actual.bgPerronUpperClass D (Caloric.Actual.bgEssentialDatum D f) v := by
  unfold admissibleUpper Caloric.Actual.bgPerronUpperClass Caloric.Actual.bgPerronBoundaryLower
  rw [supertemperature_eq]
  constructor
  · rintro ⟨hV,hB,hF⟩
    refine ⟨hV,hB,?_⟩
    intro e he ε hε
    have hVal:=Caloric.Actual.bgEssentialDatum_inside D f (⟨e,he⟩ : Caloric.Actual.bgEssentialBoundary D)
    rw [hVal]
    have H:=hF ⟨e,he⟩ ε hε
    rw [approach_eq] at H
    exact H
  · rintro ⟨hV,hB,hF⟩
    refine ⟨hV,hB,?_⟩
    intro e ε hε
    have hVal:=Caloric.Actual.bgEssentialDatum_inside D f (e : Caloric.Actual.bgEssentialBoundary D)
    have H:=hF e.val e.property ε hε
    rw [hVal] at H
    rw [approach_eq]
    exact H

private theorem upperPerron_eq {n : ℕ} (D : Set (ST n)) (f : essential D→ᵇℝ) (z : ST n) :
    upperPerron D f z=Caloric.Actual.bgPerronUpper D (Caloric.Actual.bgEssentialDatum D f) z := by
  unfold upperPerron Caloric.Actual.bgPerronUpper
  congr 1
  ext a
  simp_rw [upperAdmissible_eq]

private theorem lowerPerron_eq {n : ℕ} (D : Set (ST n)) (f : essential D→ᵇℝ) (z : ST n) :
    lowerPerron D f z=Caloric.Actual.bgPerronLower D (Caloric.Actual.bgEssentialDatum D f) z := by
  rw [lowerPerron,Caloric.Actual.bgPerronLower_neg_upper]
  change -upperPerron D (-f:essential D→ᵇℝ) z = _
  rw [upperPerron_eq]
  congr 2
  funext w
  by_cases h:w∈Caloric.Actual.bgEssentialBoundary D <;> simp [Caloric.Actual.bgEssentialDatum,h] <;> rfl

private theorem regular_eq {n : ℕ} (D : Set (ST n)) (e : essential D) :
    regularAt D e ↔ Caloric.Actual.bgAnalyticRegularAt D e := by
  unfold regularAt Caloric.Actual.bgAnalyticRegularAt
  have hUE (f : essential D→ᵇℝ) : upperPerron D f =
      (fun z=>Caloric.Actual.bgPerronUpper D (Caloric.Actual.bgEssentialDatum D f) z) := funext (upperPerron_eq D f)
  have hLE (f : essential D→ᵇℝ) : lowerPerron D f =
      (fun z=>Caloric.Actual.bgPerronLower D (Caloric.Actual.bgEssentialDatum D f) z) := funext (lowerPerron_eq D f)
  constructor
  · intro H f
    have h := H f
    rw [hUE f,hLE f,approach_eq] at h
    exact h
  · intro H f
    rw [hUE f,hLE f,approach_eq]
    exact H f

private theorem represents_eq {n : ℕ} (D : Set (ST n)) (z : ST n) (μ : Measure (essential D)) :
    representsPerron D z μ ↔ Caloric.Actual.bgPWBRepresents D z μ := by
  unfold representsPerron Caloric.Actual.bgPWBRepresents
  constructor
  · rintro ⟨hμ,H⟩
    refine ⟨hμ,?_⟩
    intro f
    let f' : essential D→ᵇℝ := f
    have h := H f'
    rw [upperPerron_eq D f' z,lowerPerron_eq D f' z] at h
    exact h
  · rintro ⟨hμ,H⟩
    refine ⟨hμ,?_⟩
    intro f
    rw [upperPerron_eq D f z,lowerPerron_eq D f z]
    exact H f

-- Prevent imported proof-only instances from selecting a different
-- (definitionally equal) Borel structure in the strict comparison type.
attribute [-instance] Caloric.Actual.instMeasurableSpaceParTime Caloric.Actual.instBorelSpaceParTime in
theorem theorem_2 (n : ℕ) (hn : 1 ≤ n) :
    ∃ D F : Set (ST n), IsOpen D ∧ IsConnected D ∧
      (0,⟨0⟩) ∈ D ∧ D ⊆ {z | (∀ i, |z.1 i|<1) ∧ |z.2.val|<1} ∧
      reflectTime '' D=D ∧ MeasurableSet F ∧ F⊆frontier D ∧
      dimH F ≤ ENNReal.ofReal ((n:ℝ)-1+1/33) ∧ heatPolar F ∧
      (∀ c z, z ∈ D → (∀ p : Paths n, firstOutside c D z p ≤ 2) ∧
        ENNReal.ofReal ((n:ℝ)+1+1/26000)<lowerDim (physicalExit c D z) ∧ physicalExit c D z F=0) ∧
      (∀ z∈D, ∃ μ : Measure (essential D), representsPerron D z μ ∧
        Measure.map Subtype.val μ=physicalExit .past D z ∧
        ∀ ν : Measure (essential D), representsPerron D z ν → ν=μ) ∧
      (∀ z∈D, ∃ μ : Measure (essential (reflectTime '' D)),
        representsPerron (reflectTime '' D) (reflectTime z) μ ∧
        Measure.map (fun e => reflectTime e.val) μ=physicalExit .future D z ∧
        ∀ ν : Measure (essential (reflectTime '' D)),
          representsPerron (reflectTime '' D) (reflectTime z) ν → ν=μ) ∧
      (∀ e : essential D, e.val∉F → regularAt D e) ∧
      (∀ e : essential (reflectTime '' D), reflectTime e.val∉F → regularAt (reflectTime '' D) e) := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n≠0)
  obtain ⟨D,F,hD,hConn,hO,hBox,hRef,hF,hFront,hDim,hPolar,hAll,hRep,hAdj,hReg,hAdjReg⟩:=
    Caloric.Actual.actual_source_theorem_two_analytic k
  refine ⟨D,F,hD,hConn,hO,hBox,hRef,hF,hFront,?_,(heatPolar_eq _).mpr hPolar,?_,?_,?_,?_,?_⟩
  · convert hDim using 2 <;> push_cast <;> ring
  · intro c z hz
    simp_rw [exitTime_eq c hD,exit_eq c hD,lowerDim_eq]
    exact hAll (clock c) z hz
  · intro z hz
    refine ⟨Caloric.Actual.actualEssentialExitMeasure D z,?_,?_,?_⟩
    · exact (represents_eq _ _ _).mpr (hRep z hz).1
    · rw [exit_eq .past hD];exact (hRep z hz).2.1
    · intro ν hν;exact (hRep z hz).2.2 ν ((represents_eq _ _ _).mp hν)
  · intro z hz
    refine ⟨Caloric.Actual.actualAdjointEssentialExitMeasure D z,?_,?_,?_⟩
    · exact (represents_eq _ _ _).mpr (hAdj z hz).1
    · rw [exit_eq .future hD];exact (hAdj z hz).2.1
    · intro ν hν;exact (hAdj z hz).2.2 ν ((represents_eq _ _ _).mp hν)
  · intro e he;exact (regular_eq _ _).mpr (hReg e he)
  · intro e he;exact (regular_eq _ _).mpr (hAdjReg e he)

private theorem harmonicExit_eq {n : ℕ} {D : Set (Space n)} (hD : IsOpen D) (x : Space n) :
    harmonicExit D x=Caloric.Actual.harmonicMeasure D x := by
  unfold harmonicExit
  rw [exit_eq .future (hD.preimage continuous_fst),Caloric.Actual.harmonicMeasure_eq_spatial_pushforward hD]
  rfl

private theorem harmonicDim_eq (n : ℕ) : harmonicDim n=Caloric.Actual.harmonicDimension n := by
  unfold harmonicDim Caloric.Actual.harmonicDimension
  congr 1
  ext s
  constructor
  · rintro ⟨D,hD,x,hx,hμ,rfl⟩
    rw [harmonicExit_eq hD] at hμ
    rw [harmonicExit_eq hD,upperDim_eq]
    exact ⟨D,x,hx,hD,hμ,rfl⟩
  · rintro ⟨D,x,hx,hD,hμ,rfl⟩
    refine ⟨D,hD,x,hx,?_,?_⟩
    · rw [harmonicExit_eq hD];exact hμ
    · rw [harmonicExit_eq hD,upperDim_eq]

private theorem analyticDim_eq (n : ℕ) : analyticCaloricDim n=Caloric.Actual.bgAnalyticDimension n := by
  unfold analyticCaloricDim Caloric.Actual.bgAnalyticDimension Caloric.Actual.bgAnalyticEligible
  congr 1
  ext s
  constructor
  · rintro ⟨D,hD,hC,z,hz,⟨F,hF,hReg⟩,μ,hμ,rfl⟩
    refine ⟨D,z,hz,hD,hC,⟨F,(heatPolar_eq F).mp hF,?_⟩,μ,(represents_eq D z μ).mp hμ,upperDim_eq _⟩
    intro e he
    exact (regular_eq D e).mp (hReg e he)
  · rintro ⟨D,z,hz,hD,hC,⟨F,hF,hReg⟩,μ,hμ,rfl⟩
    refine ⟨D,hD,hC,z,hz,⟨F,(heatPolar_eq F).mpr hF,?_⟩,μ,(represents_eq D z μ).mpr hμ,(upperDim_eq _).symm⟩
    intro e he
    exact (regular_eq D e).mpr (hReg e he)

theorem corollary_gap : ∀ n : ℕ, n=1 ∨ n=2 →
    caloricGap n < 1-1/26000 ∧ (1-1/26000 : ℝ)<harmonicGap n ∧ harmonicGap n=1 := by
  intro n hn
  unfold caloricGap harmonicGap
  rw [analyticDim_eq,harmonicDim_eq]
  rcases hn with rfl|rfl
  · exact Caloric.Actual.actual_literal_elliptic_gap_corollary.1
  · exact Caloric.Actual.actual_literal_elliptic_gap_corollary.2

private theorem green_eq {n : ℕ} (μ : Measure (ST n)) (z : ST n) : green μ z=Caloric.Actual.actualG μ z := rfl
private theorem elapsed_origin_eq {n : ℕ} {D : Set (ST n)} (hD : IsOpen D) :
    Caloric.Actual.elapsedExitMeasure (Caloric.Actual.wienerMeasure n) .forward D (Caloric.Actual.originST n)=
      physicalExit .future D (0,⟨0⟩) := by
  rw [Caloric.Actual.elapsedExitMeasure_origin_identity _ hD,exit_eq .future hD];rfl

private theorem proper_of_dimension {n : ℕ} {D V : Set (ST n)} (hD : IsOpen D) {s : ℝ}
    (hs : 0< s) (hDim : ENNReal.ofReal s<upperDim ((physicalExit .future D (0,⟨0⟩)).restrict V)) : Dᶜ.Nonempty := by
  by_contra h
  have hD' : D=univ := by simpa [Set.not_nonempty_iff_eq_empty,Set.compl_empty_iff] using h
  have hμ : physicalExit .future D (0,⟨0⟩)=0 := by
    rw [hD']
    unfold physicalExit firstOutside
    simp
  rw [hμ,Measure.restrict_zero,upperDim_eq] at hDim
  have hb:=Caloric.Actual.upperMeasureDim_le_carrier (0:Measure (ST n)) (E:=∅) MeasurableSet.empty (by simp)
  simp at hb
  rw [hb] at hDim
  exact (not_lt_of_ge (bot_le : (0:ℝ≥0∞) ≤ _)) hDim

theorem lemma_1 (n : ℕ) (hn : 1≤n) (D V : Set (ST n))
    (hD : IsOpen D) (hOrigin : (0,⟨0⟩)∈D) (hV : IsOpen V)
    (hTime : ∀ z∈V, 0<z.2.val) (s : ℝ) (hS : (n:ℝ)+1< s)
    (hDim : ENNReal.ofReal s < upperDim ((physicalExit .future D (0,⟨0⟩)).restrict V)) :
    let μ := physicalExit .future D (0,⟨0⟩)
    ∃ F : Set (ST n), IsCompact F ∧ F⊆V ∧ 0<μ F ∧
      ∃ C r0 : ℝ, 0<C ∧ 0<r0 ∧ ∀ z∈F, green μ z=0 ∧
        ∀ r > 0, r<r0 → μ (Metric.ball z r)≤ENNReal.ofReal (C*r^s) ∧
          ∀ w ∈ Metric.ball z r, green μ w≤C*r^(s-(n:ℝ)) := by
  have hs : 0< s := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hProper:=proper_of_dimension hD hs hDim
  let p : ℝ≥0 := ⟨s,hs.le⟩
  have hExit : physicalExit .future D (0,⟨0⟩) = Caloric.Actual.caloricMeasure
      (Caloric.Actual.wienerMeasure n) .forward D (Caloric.Actual.originST n) := exit_eq .future hD _
  have hd : (p:ℝ≥0∞)<Caloric.Actual.upperMeasureDim ((Caloric.Actual.caloricMeasure
    (Caloric.Actual.wienerMeasure n) .forward D (Caloric.Actual.originST n)).restrict V) := by
      rw [←upperDim_eq,←hExit]
      rw [ENNReal.ofReal_eq_coe_nnreal hs.le] at hDim
      exact hDim
  have hS' : ((n+1:ℕ):ℝ)<(p:ℝ) := by push_cast; exact hS
  obtain ⟨F,C,r0,hFV,hF,hMass,hC,hr0,H⟩:=Caloric.Actual.actual_contact_lemma (by omega:0<n)
    (Caloric.Actual.wienerLaw_actual n) hD hProper hOrigin hV hTime (s:=p) hS' hd
  rw [←hExit] at hMass H
  rw [elapsed_origin_eq hD] at H
  refine ⟨F,hF,hFV,hMass,C,r0,hC,hr0,?_⟩
  intro z hz
  have h0:= (H z hz (r0/2) (by linarith) (by linarith)).2.1
  refine ⟨by rw [green_eq];exact h0,?_⟩
  intro r hR hrR
  obtain ⟨h1,_,h3⟩:=H z hz r hR hrR
  exact ⟨h1,fun w hw=>by rw [green_eq];exact h3 w hw⟩

private theorem smoothedGraph_eq {n : ℕ} (μ : Measure (ST n)) (ε : ℝ) (z : Ordinary n) :
    smoothedGraph μ ε z=Caloric.Actual.actualSmoothV μ ε z := rfl
private theorem smoothedSource_eq {n : ℕ} (μ : Measure (ST n)) (ε : ℝ) (z : Ordinary n) :
    smoothedSource μ ε z=Caloric.Actual.actualSmoothF μ ε z := rfl
private theorem mass_eq {n : ℕ} (μ : Measure (ST n)) (ε : ℝ) (φ : Ordinary n→ℝ) :
    sourceMass φ (smoothedSource μ ε)=Caloric.Actual.smoothMass μ ε (fun z=>φ z^2) := rfl
private theorem entropy_eq {n : ℕ} (μ : Measure (ST n)) (ε : ℝ) (φ : Ordinary n→ℝ) :
    sourceEntropy φ (smoothedSource μ ε)=Caloric.Actual.smoothEntropy μ ε (fun z=>φ z^2) := by
  unfold sourceEntropy Caloric.Actual.smoothEntropy
  apply integral_congr_ae
  filter_upwards with z
  rw [smoothedSource_eq] <;> ring

theorem lemma_2 (n : ℕ) (hn : 1≤n) (D F U A V : Set (ST n))
    (hD : IsOpen D) (hOrigin : (0,⟨0⟩)∈D) (hDproper : Dᶜ.Nonempty)
    (hF : IsCompact F) (hU : IsOpen U) (hFU : F⊆U) (hK : IsCompact (closure U))
    (hUV : closure U⊆V) (hVT : ∀ z∈V, 0<z.2.val) (hA : IsOpen A) (hFA : F⊆A)
    (s C r0 η T : ℝ) (hs : (n:ℝ)+1< s) (hs' : s<(n:ℝ)+2) (hC : 0<C) (hr : 0<r0)
    (hη : 0≤η) (hT : 0<T)
    (hExcess : (physicalExit .future D (0,⟨0⟩) (closure U\F)).toReal ≤ η)
    (hGrowth : ∀ y∈F, ∀ r>0, r<r0 →
      physicalExit .future D (0,⟨0⟩) (Metric.ball y r) ≤ ENNReal.ofReal (C*r^s))
    (hGreen : ∀ y∈F, ∀ r>0, r<r0 → ∀ w∈Metric.ball y r,
      green (physicalExit .future D (0,⟨0⟩)) w≤C*r^(s-(n:ℝ)))
    (φ : Ordinary n→ℝ) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hRange : ∀ z, φ z^2≤1) (hSupport : embed '' tsupport φ⊆U)
    (hPlateau : ∀ y∈A, φ (ordinaryValue y)^2=1) (hTime : ∀ z∈tsupport φ,T≤z.2) :
    let μ := physicalExit .future D (0,⟨0⟩)
    let m := (μ F).toReal
    let d := (n:ℝ)+2-s
    (∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), m≤ sourceMass φ (smoothedSource μ ε) ∧ sourceMass φ (smoothedSource μ ε)≤1) ∧
    (((2-d)*m:ℝ):EReal) ≤ liminf (fun ε=>((fisher φ (smoothedGraph μ ε)/Real.log ε⁻¹:ℝ):EReal)) (𝓝[>] (0:ℝ)) ∧
    limsup (fun ε=>((sourceEntropy φ (smoothedSource μ ε)/Real.log ε⁻¹:ℝ):EReal)) (𝓝[>] (0:ℝ)) ≤
      ((d*m+((n:ℝ)+2)*η:ℝ):EReal) := by
  rw [←elapsed_origin_eq hD] at hExcess hGrowth hGreen
  simp_rw [green_eq] at hGreen
  have H:=Caloric.Actual.actual_literal_rate_lemma (Caloric.Actual.wienerLaw_actual n) hD hDproper hOrigin
    hF hU hFU hK hUV hVT hA hFA (by exact_mod_cast hs) (by exact_mod_cast hs') hC hr hη hExcess hGrowth hGreen
    hφ hφc hRange hSupport hPlateau hT hTime
  simp only [←elapsed_origin_eq hD,mass_eq,entropy_eq]
  simpa [fisher,spatialGrad,smoothedGraph_eq,Nat.cast_add] using H

private theorem grad_eq {n : ℕ} (v : Ordinary n→ℝ) (z : Ordinary n) :
    spatialGrad v z=Caloric.Actual.spatialGradient v z := rfl
private theorem hessian_eq {n : ℕ} {v : Ordinary n→ℝ} (hv : ContDiff ℝ 2 v) (z : Ordinary n) :
    spatialHess v z=Caloric.Actual.spatialHessian v z := by
  unfold spatialHess Caloric.Actual.spatialHessian Caloric.Actual.fullGradientDerivative
  let L : Space n→L[ℝ] Ordinary n := ContinuousLinearMap.inl ℝ (Space n) ℝ
  have hj : HasFDerivAt (fun x:Space n=>(x,z.2)) L z.1 :=
    (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
  have hG : DifferentiableAt ℝ (Caloric.Actual.spatialGradient v) z :=
    (Caloric.Actual.smooth_spatialGradient hv).differentiable (by norm_num) z
  exact (hG.hasFDerivAt.comp z.1 hj).fderiv

private theorem defect_eq {n : ℕ} {v : Ordinary n→ℝ} (hv : ContDiff ℝ 2 v) (z : Ordinary n) :
    defect v z=Caloric.Actual.physDefect v z := by
  unfold defect
  simp_rw [coordSecond_eq,timePartial_eq]
  exact Caloric.Actual.bgSmooth_lineDefect_eq hv z

private theorem contactVertex_eq {n : ℕ} (v : Ordinary n→ℝ) (a : ℝ) :
    contactVertex v a=Caloric.Actual.contactMap v a := rfl
private theorem jacobian_eq {n : ℕ} (v : Ordinary n→ℝ) (a : ℝ) (z : Ordinary n) :
    jacobian v a z=Caloric.Actual.contactJacobian v a z := rfl

-- Spectral bridge uses the real orthonormal eigenbasis of the true spatial Hessian.
private theorem largestCurvature_eq {n : ℕ} (hn : 0<n) {v : Ordinary n→ℝ}
    (hv : ContDiff ℝ 2 v) (z : Ordinary n) :
    largestCurvature v z=Caloric.Actual.largestSpatialEigenvalue hn hv z := by
  rw [largestCurvature,hessian_eq hv]
  let A := Caloric.Actual.spatialHessian v z
  let h := Caloric.Actual.actualSpatialHessian_isSymmetric hv z
  let ev := h.eigenvalues (Caloric.Actual.spatialFinrank n)
  let u := h.eigenvectorBasis (Caloric.Actual.spatialFinrank n)
  let k : Fin n := ⟨0,hn⟩
  change sSup {a | ∃ e : Space n, ‖e‖=1 ∧ a=inner ℝ (A e) e}=ev k
  have hQ (e : Space n) : inner ℝ (A e) e=∑ i,ev i*(inner ℝ (u i) e)^2 := by
    rw [←u.sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro i hi
    have hh:=h e (u i)
    change inner ℝ (A e) (u i)=inner ℝ e (A (u i)) at hh
    have he : A (u i)=(ev i)•u i := h.apply_eigenvectorBasis (Caloric.Actual.spatialFinrank n) i
    rw [hh,he,real_inner_smul_right,real_inner_comm e (u i)];ring
  have hTop : ev k=inner ℝ (A (u k)) (u k) := by
    rw [show A (u k)=(ev k)•u k from h.apply_eigenvectorBasis (Caloric.Actual.spatialFinrank n) k,
      real_inner_smul_left,real_inner_self_eq_norm_sq,u.norm_eq_one];ring
  have hNe : ({a | ∃ e : Space n, ‖e‖=1 ∧ a=inner ℝ (A e) e}:Set ℝ).Nonempty :=
    ⟨ev k,u k,u.norm_eq_one k,hTop⟩
  have hBd : ∀ e : Space n, ‖e‖=1 → inner ℝ (A e) e≤ev k := by
    intro e he
    rw [hQ]
    calc
      _ ≤ ∑ i, ev k * (inner ℝ (u i) e)^2 := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_right (h.eigenvalues_antitone _ (show k ≤ i from Nat.zero_le _)) (sq_nonneg _)
      _ = ev k := by rw [←Finset.mul_sum,u.sum_sq_inner_right,he];ring
  refine le_antisymm (csSup_le hNe ?_) (le_csSup ⟨ev k,?_⟩ ⟨u k,u.norm_eq_one k,hTop⟩)
  · rintro a ⟨e,he,rfl⟩;exact hBd e he
  · rintro a ⟨e,he,rfl⟩;exact hBd e he

private theorem opening_eq {n : ℕ} (hn : 0<n) {v : Ordinary n→ℝ} (hv : ContDiff ℝ 2 v) (a0 : ℝ)
    (z : Ordinary n) : opening v a0 z=max a0 (max (Caloric.Actual.largestSpatialEigenvalue hn hv z)
      (max (-Caloric.Actual.timeDerivative v z) (‖Caloric.Actual.spatialGradient v z‖^2/(2*v z)))) := by
  unfold opening
  rw [largestCurvature_eq hn hv,grad_eq]
  have ht : timePartial v z = Caloric.Actual.timeDerivative v z :=
    (Caloric.Actual.timeDerivative_eq_deriv (hv.differentiable (by norm_num) z)).symm
  rw [ht]

private theorem spatialDet_eq {n : ℕ} {v : Ordinary n→ℝ} (hv : ContDiff ℝ 2 v)
    (a : ℝ) (z : Ordinary n) :
    spatialDet v a z=(Caloric.Actual.contactSpatialBlock v a z).det := by
  unfold spatialDet Caloric.Actual.contactSpatialBlock Caloric.Actual.HessianMatrix
  rw [hessian_eq hv]
  rw [←LinearMap.det_toMatrix (Caloric.Actual.spaceBasis n).toBasis]
  rw [ContinuousLinearMap.toLinearMap_sub,ContinuousLinearMap.toLinearMap_smul,map_sub,map_smul]
  rw [show ((ContinuousLinearMap.id ℝ (Space n)).toLinearMap : Space n →ₗ[ℝ] Space n) = LinearMap.id from rfl,LinearMap.toMatrix_id]

private theorem timePartial_phys_eq {n : ℕ} {v : Ordinary n→ℝ} (hv : ContDiff ℝ 2 v) (z : Ordinary n) :
    timePartial v z=Caloric.Actual.timeDerivative v z :=
  ((hv.differentiable (by norm_num) z).hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv

theorem lemma_3 (n : ℕ) (hn : 1≤n) (B t0 : ℝ) (hB : 0<B)
    (S : Set (Ordinary n)) (hS : IsCompact S) (hSn : S.Nonempty) (hST : ∀ z∈S,t0<z.2) :
    ∃ a0≥(1:ℝ), ∃ D : Set (Ordinary n), IsOpen D ∧ IsCompact (closure D) ∧
      closure D⊆{z | t0<z.2} ∧ S⊆D ∧
      ∀ v : Ordinary n→ℝ, ContDiff ℝ 2 v → (∀ z, 0<v z) → (∀ z,t0≤z.2→v z≤B) →
        ∀ a≥a0, S⊆contactVertex v a '' (D∩{z | opening v a0 z≤a}) ∧
          ∀ z, opening v a0 z≤a →
            0≤jacobian v a z ∧ jacobian v a z=(1+timePartial v z/a)*spatialDet v a z ∧
            jacobian v a z≤(1-defect v z/(((n:ℝ)+1)*a))^(n+1) ∧
            (1-defect v z/(((n:ℝ)+1)*a))^(n+1)≤Real.exp (-defect v z/a) := by
  obtain ⟨a0,ha0,D,hD,hK,hT,hSD,h⟩:=
    Caloric.Actual.actual_literal_contact_cover (by omega:0<n) hB hS hSn hST
  refine ⟨a0,ha0,D,hD,hK,hT,hSD,?_⟩
  intro v hv hV hBound a ha
  simpa only [opening_eq (by omega:0<n) hv,contactVertex_eq,jacobian_eq,timePartial_phys_eq hv,
    spatialDet_eq hv,defect_eq hv,Nat.cast_add,Nat.cast_one] using
      h v hv hV (fun z hz=>⟨hV z,hBound z hz⟩) a ha

theorem lemma_4 (n : ℕ) (hn : 1≤n) (φ : Ordinary n→ℝ)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hφn : (tsupport φ).Nonempty)
    (B t0 : ℝ) (hB : 0<B) (hTime : ∀ z∈tsupport φ,t0<z.2) :
    ∃ a0≥(1:ℝ), ∃ D : Set (Ordinary n), ∃ C : ℝ,
      IsOpen D ∧ IsCompact (closure D) ∧ closure D⊆{z | t0<z.2} ∧ tsupport φ⊆D ∧ 0≤C ∧
      ∀ v : Ordinary n→ℝ, ContDiff ℝ 2 v → (∀ z,0<v z) → (∀ z,t0≤z.2→v z≤B) →
        (∀ z,t0<z.2→0≤defect v z) → sourceMass φ (defect v)≤1 →
        ∀ a≥a0, let X := ∫ z in D, φ z^2*(1-{w | opening v a0 w≤a}.indicator (jacobian v a) z)
          0≤X ∧ X≤ sourceMass φ (defect v)/a+C/(a*Real.sqrt a) := by
  obtain ⟨a0,ha0,D,C,hD,hK,hT,hSD,hC,h⟩:=
    Caloric.Actual.actual_literal_contact_loss (by omega:0<n) hφ hφc hφn hB hTime
  refine ⟨a0,ha0,D,C,hD,hK,hT,hSD,hC,?_⟩
  intro v hv hV hBound hF hM a ha
  simp_rw [defect_eq hv] at hF
  unfold sourceMass at hM ⊢
  simp_rw [defect_eq hv] at hM ⊢
  have hJ : jacobian v a = Caloric.Actual.contactJacobian v a := funext (jacobian_eq v a)
  simpa only [opening_eq (by omega:0<n) hv,hJ] using
    h v hv hV (fun z hz=>⟨hV z,hBound z hz⟩) hF hM a ha

theorem proposition_1 (n : ℕ) (hn : 1≤n) (φ : Ordinary n→ℝ)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hφn : (tsupport φ).Nonempty)
    (B t0 m A : ℝ) (hB : 0<B) (hm : 0< m) (hA : 0≤A)
    (hTime : ∀ z∈tsupport φ,t0<z.2) :
    ∃ a0≥(1:ℝ), ∃ C≥(0:ℝ),
      ∀ v : Ordinary n→ℝ, ContDiff ℝ 2 v → (∀ z,0<v z) → (∀ z,t0≤z.2→v z≤B) →
        (∀ z,t0<z.2→0≤defect v z) → ∀ ℓ≥(0:ℝ),
          m≤ sourceMass φ (defect v) → sourceMass φ (defect v)≤1 →
          sourceEntropy φ (defect v)≤A*(1+ℓ) →
          let Y := ∫ z, φ z^2*opening v a0 z
          fisher φ v/2≤Y ∧ Y≤ sourceEntropy φ (defect v)+C*Real.log (2+ℓ) := by
  obtain ⟨a0,ha0,C,hC,h⟩:=Caloric.Actual.actual_literal_integrated_contact
    (by omega:0<n) hφ hφc hφn hB hm hA hTime
  refine ⟨a0,ha0,C,hC,?_⟩
  intro v hv hV hBound hF ℓ hℓ hm' hM hH
  simp_rw [defect_eq hv] at hF
  unfold sourceMass at hm' hM
  unfold sourceEntropy at hH
  simp_rw [defect_eq hv] at hm' hM hH
  have H:=h v hv hV (fun z hz=>⟨hV z,hBound z hz⟩) hF ℓ hℓ hm' hM hH
  have hGrad (z : Ordinary n) : Caloric.Actual.physGradientSq v z = ‖Caloric.Actual.spatialGradient v z‖^2 :=
    (Caloric.Actual.contact_ordinary_jets hv z).2.symm
  simpa only [fisher,sourceEntropy,defect_eq hv,
    Caloric.Actual.physicalContactEnergy,Caloric.Actual.physicalContactEntropy,
    hGrad,grad_eq,opening_eq (by omega:0<n) hv] using H

/- Source-only port candidate: exact deterministic and stationary clock bridges. -/
private theorem gap_eq_source (w : RenewalData) (i : ℤ) :
    gap w i=Caloric.Actual.renewalGap w i := rfl
private theorem phaseLaw_eq_source : phaseLaw=Caloric.Actual.renewalClockMeasure := rfl
private theorem palmPoint_eq_source (w : RenewalData) (i : ℤ) :
    palmPoint w i=Caloric.Actual.palmOnset w i := by
  cases i with
  | ofNat n => simp [palmPoint,Caloric.Actual.palmOnset,gap_eq_source]
  | negSucc n =>
    simp [palmPoint,Caloric.Actual.palmOnset,gap_eq_source]
    apply Finset.sum_congr rfl
    intro j hj
    congr 1 <;> omega
private theorem onset_eq_source (w : Phase) (i : ℤ) :
    onset w i=Caloric.Actual.renewalOnset w i := by
  unfold onset Caloric.Actual.renewalOnset
  rw [palmPoint_eq_source]
private theorem openWindows_eq_source (a : ℝ) (w : Phase) :
    openWindows a w=Caloric.Actual.clockOpenWindows a (fun i=>a*Caloric.Actual.renewalOnset w i) := by
  unfold openWindows Caloric.Actual.clockOpenWindows
  simp only [onset_eq_source,mul_add,mul_one]
private theorem fixedListTarget_eq_source (C : Set (Space 1)) (B : ℕ) (a : ℝ)
    (u : ℕ→ℤ→ℝ) (N : Option ℕ) :
    fixedListTarget C B a u N=Caloric.Actual.compactAbsorbingTarget C B a u N := by
  ext z
  have hs (k : ℕ) : a/(B:ℝ)^k=a*Caloric.Actual.anchorRad B k := by
    unfold Caloric.Actual.anchorRad
    rw [div_eq_mul_inv,inv_pow]
  cases N <;> simp [fixedListTarget,Caloric.Actual.compactAbsorbingTarget,
    physicalWindowSet,Caloric.Actual.clockOpenWindows,hs,Caloric.Actual.timeValue]
private theorem fixedListTarget_closed (C : Set (Space 1)) (hC : IsClosed C)
    (B : ℕ) (a : ℝ) (u : ℕ→ℤ→ℝ) (N : Option ℕ) :
    IsClosed (fixedListTarget C B a u N) := by
  rw [fixedListTarget_eq_source]
  exact Caloric.Actual.compactAbsorbingTarget_closed hC B a u N
private theorem fixedHittingDefect_eq_source (D : Set (ST 1)) (hD : IsClosed D)
    (c : Orientation) (z : ST 1) (H : ℝ) :
    fixedHittingDefect D c z H=Caloric.Actual.actualExpectedDefect (clock c) Dᶜ H z := by
  unfold fixedHittingDefect Caloric.Actual.actualExpectedDefect Caloric.Actual.laplaceDefect
  simp_rw [exitTime_eq c hD.isOpen_compl,wiener_eq]

theorem lemma_5 (B : ℕ) (hB : 32≤B) (hEven : Even B) (a : ℝ) (ha : 0<a)
    (u : ℕ→ℤ→ℝ) (hSep : ∀ k i j, i<j → 26*a/(B:ℝ)^k≤u k j-u k i)
    (C : Set (Space 1)) (hC : IsCompact C) (hCn : C.Nonempty)
    (N : Option ℕ) (c : Orientation) :
    (∀ z : ST 1, z.1∈C →
      (canonicalWiener 1) {p | firstOutside c (fixedListTarget {z.1} B a u N)ᶜ z p≤ENNReal.ofReal (5*a)}
        ≥ (2:ℝ≥0∞)^(-12:ℝ)) ∧
    ∀ z : ST 1, ∀ H>0,
      (∀ᵐ p ∂canonicalWiener 1, firstOutside c (fixedListTarget C B a u N)ᶜ z p<(∞ : ℝ≥0∞)) ∧
      fixedHittingDefect (fixedListTarget C B a u N) c z H≤ min 1 (65536*(Real.sqrt a+Metric.infDist z.1 C)/H) := by
  obtain ⟨K,hK⟩:=hEven
  have hKK : 16≤K := by omega
  have hB' : B=2*K := by omega
  subst B
  rw [show K+K=2*K by omega] at hB hSep ⊢
  let A : ℝ≥0 := ⟨a,ha.le⟩
  have hA : 0<A := ha
  have hS : ∀ (k : ℕ) (i j : ℤ),i<j→26*(A:ℝ)*Caloric.Actual.anchorRad (2*K) k≤u k j-u k i := by
    intro k i j hij
    have he : 26*(A:ℝ)*Caloric.Actual.anchorRad (2*K) k = 26*a/((2*K:ℕ):ℝ)^k := by
      change 26*a*(((2*K:ℕ):ℝ)⁻¹)^k = _
      rw [inv_pow,←div_eq_mul_inv]
    rw [he]
    exact hSep k i j hij
  constructor
  · intro z hz
    rw [wiener_eq, fixedListTarget_eq_source]
    let D := Caloric.Actual.compactAbsorbingTarget {z.1} (2*K) a u N
    have hD : IsClosed D := Caloric.Actual.compactAbsorbingTarget_closed isClosed_singleton (2*K) a u N
    have hEvent : {p : Paths 1 | firstOutside c Dᶜ z p≤ENNReal.ofReal (5*a)} =
        {p : Paths 1 | Caloric.Actual.exitTime (clock c) Dᶜ z p≤ENNReal.ofReal (5*a)} := by
      ext p
      change firstOutside c Dᶜ z p ≤ _ ↔ Caloric.Actual.exitTime (clock c) Dᶜ z p ≤ _
      rw [exitTime_eq c hD.isOpen_compl]
    change (Caloric.Actual.wienerMeasure 1) {p : Paths 1 | firstOutside c Dᶜ z p≤ENNReal.ofReal (5*a)} ≥ _
    rw [hEvent]
    have H:=Caloric.Actual.actual_literal_anchor_hit hKK (clock c) hA u hS
      (C:={z.1}) isCompact_singleton (mem_singleton z.1) N z.2.val
    have hz' : (z.1,Caloric.Actual.timeMake z.2.val)=z := by cases z; rfl
    rw [hz'] at H
    have hA1 : (A:ℝ≥0∞)=ENNReal.ofReal a := by
      rw [ENNReal.ofReal_eq_coe_nnreal ha.le]
      apply congrArg (fun x : ℝ≥0 => (x:ℝ≥0∞))
      apply NNReal.eq
      simp only [NNReal.coe_mk]
      rfl
    have h5 : (5:ℝ≥0∞)*(A:ℝ≥0∞)=ENNReal.ofReal (5*a) := by
      rw [hA1,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤5)]
      norm_num
    rw [h5] at H
    have hCost : (2:ℝ≥0∞)^(-12:ℝ)=1/4096 := by
      rw [ENNReal.rpow_neg, show (12:ℝ)=((12:ℕ):ℝ) from rfl,ENNReal.rpow_natCast]
      norm_num
    rw [hCost]
    exact H
  · intro z H hH
    have hD := fixedListTarget_closed C hC.isClosed (2*K) a u N
    constructor
    · rw [wiener_eq]
      have Hfin:=Caloric.Actual.actual_literal_anchor_finite_ae hKK (clock c) hA u hS hC hCn N z
      filter_upwards [Hfin] with p hp
      rw [exitTime_eq c hD.isOpen_compl,fixedListTarget_eq_source,lt_top_iff_ne_top]
      exact hp
    · rw [fixedHittingDefect_eq_source _ hD c z H,fixedListTarget_eq_source]
      exact Caloric.Actual.actual_literal_anchor_delay hKK (clock c) hA u hS hC hCn N z hH

private theorem physicalCantor_eq_source (ρ : ℝ) :
    physicalCantor ρ=Caloric.Actual.renewalPhysicalCantor ρ := by
  ext x
  simp only [physicalCantor,Caloric.Actual.renewalPhysicalCantor,Caloric.Actual.absorbingCantor,
    Set.mem_range,Set.mem_image]
  constructor
  · rintro ⟨e,rfl⟩
    exact ⟨cantorValue ρ e,⟨e,rfl⟩,rfl⟩
  · rintro ⟨v,⟨e,rfl⟩,rfl⟩
    exact ⟨e,rfl⟩
private theorem labelGroup_eq_source (ρ : ℝ) (k : ℕ) (e : Word k) :
    labelGroup ρ k e=Caloric.Actual.renewalPhysicalCantorGroup ρ e := by
  ext x
  simp only [labelGroup,Caloric.Actual.renewalPhysicalCantorGroup,Caloric.Actual.cantorPiece,Set.mem_image]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨cantorValue ρ v,⟨v,hv,rfl⟩,rfl⟩
  · rintro ⟨v,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨u,hu,rfl⟩

/- Draft true physical stage comparison (uncompiled). The independent Challenge
   defines the joint hit from one actual path and an independent clock array;
   the original proof uses a conditional spatial kernel and Borel label map.
   They must be identified before applying any source contraction. -/
private theorem parameterRho_eq (M : ℕ) :
    parameterRho M=Caloric.Actual.contractRho M := by
  simp [parameterRho,Caloric.Actual.contractRho,one_div]
private theorem sourceB_eq (M : ℕ) (hM : 19≤M) :
    2*Caloric.Actual.sourceListK M=2^(2*M) := Caloric.Actual.sourceListB_eq (by omega : 1≤M)
private theorem sourceClockScale_eq (M j : ℕ) (hM : 19≤M) :
    Caloric.Actual.renewalListScale (2*Caloric.Actual.sourceListK M) 1 j=
      (parameterRho M)^(2*j) := by
  rw [sourceB_eq M hM,parameterRho_eq]
  unfold Caloric.Actual.renewalListScale Caloric.Actual.anchorRad Caloric.Actual.contractRho
  push_cast
  simp only [NNReal.coe_one,one_mul,←inv_pow,←pow_mul]
  congr 1
  ring
private theorem olderLaw_eq_source (n : ℕ) : olderLaw n=Caloric.Actual.renewalEnvironment n := rfl
private theorem allClockLaw_eq_source : allClockLaw=Caloric.Actual.independentRenewalClockMeasure := rfl
private theorem windows_scaled_iff {a : ℝ} (ha : 0<a) (w : Phase) (t : ℝ) :
    t∈openWindows a w↔Caloric.Actual.renewalActualOpenAt (t/a) w := by
  unfold openWindows Caloric.Actual.renewalActualOpenAt Caloric.Actual.clockOpenWindows
  simp only [Set.mem_iUnion,Set.mem_Ioo,onset_eq_source]
  constructor
  · rintro ⟨i,h₁,h₂⟩
    refine ⟨i,?_,?_⟩
    · exact (lt_div_iff₀ ha).2 (by simpa [mul_comm] using h₁)
    · apply (div_lt_iff₀ ha).2
      convert h₂ using 1 <;> ring
  · rintro ⟨i,h₁,h₂⟩
    exact ⟨i,by simpa [mul_comm] using (lt_div_iff₀ ha).1 h₁,
      by have H:=(div_lt_iff₀ ha).1 h₂; convert H using 1 <;> ring⟩
private theorem stageTarget_closed {ρ : ℝ} (hρ : 0≤ρ) (hρ1 : ρ<1) (k : ℕ) (w : Older k) :
    IsClosed (stageTarget ρ k w) := by
  have hC : IsClosed (physicalCantor ρ) := by
    rw [physicalCantor_eq_source]
    exact (Caloric.Actual.renewalPhysicalCantor_compact hρ hρ1).isClosed
  have he : stageTarget ρ k w=Prod.fst ⁻¹'physicalCantor ρ ∩
    ⋂ j:Fin k,(fun z:ST 1=>z.2.val) ⁻¹'(openWindows (ρ^(2*j.val)) (w j))ᶜ := by
    ext z;simp [stageTarget]
  rw [he]
  apply (hC.preimage continuous_fst).inter
  refine isClosed_iInter fun j=>?_
  have hO : IsOpen (openWindows (ρ^(2*j.val)) (w j)):=isOpen_iUnion fun i=>isOpen_Ioo
  exact hO.isClosed_compl.preimage (Caloric.Actual.continuous_timeValue.comp continuous_snd)
private theorem stageTarget_tail_eq (M : ℕ) (hM : 19≤M) (n : ℕ) (w : Older (n+1)) :
    (stageTarget (parameterRho M) (n+1) w)ᶜ =
      Caloric.Actual.renewalTailDomain (2*Caloric.Actual.sourceListK M) 1 w
        (Caloric.Actual.renewalPhysicalCantor (Caloric.Actual.contractRho M)) 0 := by
  have hB : 0<2*Caloric.Actual.sourceListK M := by
    have :=Caloric.Actual.sourceListK_ge16 hM;omega
  have hr := (Caloric.Actual.sourceListRho_bounds hM).1
  apply compl_injective
  ext z
  rw [compl_compl,Set.mem_compl_iff,Caloric.Actual.renewalTailDomain_notMem_iff hB (by norm_num : 0<(1:ℝ≥0))]
  simp only [stageTarget,Set.mem_setOf_eq,physicalCantor_eq_source,parameterRho_eq]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  simp only [Nat.zero_le,true_implies]
  rw [sourceClockScale_eq M i.val hM,←parameterRho_eq]
  exact not_congr (windows_scaled_iff (pow_pos (by rw [parameterRho_eq];exact hr) _) (w i) z.2.val)
private theorem mixedHit_forward_eq (η : Measure (ST 1)) (D : Set (ST 1)) (hD : IsClosed D) :
    mixedHit η .future D=η.bind (Caloric.Actual.actualPhysicalHitKernel hD.isOpen_compl) := by
  let Ω:=Dᶜ
  let hΩ:=hD.isOpen_compl
  let K:=Caloric.Actual.actualPhysicalHitKernel hΩ
  let F:=Caloric.Actual.actualPhysicalExitRecord Ω
  let A:=Caloric.Actual.actualPhysicalExitSuccess Ω
  have hF:=Caloric.Actual.actualPhysicalExitRecord_measurable hΩ
  have hA:=Caloric.Actual.actualPhysicalExitSuccess_measurable hΩ
  unfold mixedHit
  simp_rw [exitTime_eq .future hΩ,moving_eq,wiener_eq,lt_top_iff_ne_top]
  change Measure.map F ((η.prod (Caloric.Actual.wienerMeasure 1)).restrict A)=η.bind K
  ext S hS
  rw [Measure.map_apply hF hS,Measure.restrict_apply (hF hS),
    Measure.prod_apply ((hF hS).inter hA),Measure.bind_apply hS (Kernel.measurable K).aemeasurable]
  apply lintegral_congr
  intro z
  rw [Caloric.Actual.actualPhysicalHitKernel_apply hΩ z hS]
  congr 1
  ext p
  simp only [F,A,Caloric.Actual.actualPhysicalExitSuccess,Set.mem_preimage,Set.mem_inter_iff,Set.mem_setOf_eq]
  exact and_comm
private theorem mixedHit_backward_eq (η : Measure (ST 1)) (D : Set (ST 1)) (hD : IsClosed D) :
    mixedHit η .past D=η.bind (Caloric.Actual.actualBackwardHitKernel 0 hD.isOpen_compl) := by
  let Ω:=Dᶜ
  let hΩ:=hD.isOpen_compl
  let R (v : ST 1×Paths 1):ST 1:=Caloric.Actual.trajectory .backward v.1 v.2
    (Caloric.Actual.exitTime .backward Ω v.1 v.2).toNNReal
  let A: Set (ST 1×Paths 1):={v | Caloric.Actual.exitTime .backward Ω v.1 v.2≠(∞ : ℝ≥0∞)}
  have hT:=Caloric.Actual.actual_exitTime_joint_measurable (c:=.backward) hΩ
  have hA:MeasurableSet A:=(measurableSet_eq_fun hT measurable_const).compl
  have hR:Measurable R:=(Caloric.Actual.actual_trajectory_all_continuous .backward).measurable.comp
    (measurable_id.prodMk (ENNReal.measurable_toNNReal.comp hT))
  unfold mixedHit
  simp_rw [exitTime_eq .past hΩ,moving_eq,wiener_eq,lt_top_iff_ne_top]
  change Measure.map R ((η.prod (Caloric.Actual.wienerMeasure 1)).restrict A)=η.bind _
  ext S hS
  rw [Measure.map_apply hR hS,Measure.restrict_apply (hR hS),Measure.prod_apply ((hR hS).inter hA),
    Measure.bind_apply hS (Kernel.measurable _).aemeasurable]
  apply lintegral_congr
  intro z
  rw [Caloric.Actual.actualBackwardHitKernel_caloric,Caloric.Actual.caloricMeasure,
    Measure.map_apply (Caloric.Actual.exitPoint_measurable hΩ z) hS,
    Measure.restrict_apply (Caloric.Actual.exitPoint_measurable hΩ z hS)]
  congr 1

private theorem gaugeMeasure_eq_source (s A : ℝ) :
    gaugeMeasure s A=Caloric.Actual.sourceGaugeHausdorff s A := rfl
private theorem infiniteTarget_eq_source (M : ℕ) (hM : 19≤M) (w : AllClocks) :
    infiniteTarget (parameterRho M) w=
      (Caloric.Actual.renewalInfiniteDomain (2*Caloric.Actual.sourceListK M) 1 w
        (Caloric.Actual.renewalPhysicalCantor (Caloric.Actual.contractRho M)))ᶜ := by
  unfold Caloric.Actual.renewalInfiniteDomain
  rw [compl_compl]
  ext z
  simp only [infiniteTarget,Caloric.Actual.compactAbsorbingTarget,Set.mem_setOf_eq,
    physicalCantor_eq_source,parameterRho_eq,true_implies]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  unfold Caloric.Actual.renewalPhysicalOnsets
  rw [sourceClockScale_eq M j hM]
  simp only [←parameterRho_eq]
  rw [openWindows_eq_source]
  have hLen := sourceClockScale_eq M j hM
  unfold Caloric.Actual.renewalListScale at hLen
  rw [hLen]
  rfl

/- The centered pair's actual same-path law, not a stated transfer estimate. -/
private theorem pairPoint_eq_source (side : Bool) : pairPoint side=Caloric.Actual.pairPoint side := by
  cases side <;> ext i <;> simp [pairPoint,realPoint,b,Caloric.Actual.pairPoint,Caloric.Actual.pairPointCoord,Caloric.Actual.lineSpaceTime,Caloric.Actual.pairLeftPoint,Caloric.Actual.pairRightPoint,Caloric.Actual.pairWidth] <;> norm_num
private theorem pairTarget_eq_source (w : Phase) :
    (pairTarget w)ᶜ=Caloric.Actual.renewalAcceptedDomain Caloric.Actual.physicalPair w := by
  ext z
  rw [Set.mem_compl_iff]
  simp only [pairTarget,Set.mem_setOf_eq,Caloric.Actual.renewalAcceptedDomain,
    Caloric.Actual.renewalActualOpenAt,not_and_or,not_not,pairPoints,pairPoint_eq_source,
    Caloric.Actual.physicalPair_is_two,openWindows_eq_source,one_mul,Caloric.Actual.timeValue]
private theorem pairTime_eq_source (side : Bool) (w : Phase) (s : ℝ) (p : Paths 1) :
    pairTime side w s p=Caloric.Actual.pairRunDuration side w (s,p) := by
  unfold pairTime
  rw [pairTarget_eq_source,exitTime_eq .future (Caloric.Actual.renewalAcceptedDomain_open
    Caloric.Actual.physicalPair_closed w)]
  unfold pairState Caloric.Actual.pairRunDuration Caloric.Actual.pairRun Caloric.Actual.renewalAcceptedRunTime Caloric.Actual.renewalStateST
  rw [pairPoint_eq_source]
  rfl
private theorem pairArrival_eq_source (side : Bool) (v : Phase×(ℝ×Paths 1)) :
    pairArrival side v=((Caloric.Actual.pairRunRecord side v.1 v.2).2,⟨(Caloric.Actual.pairRunRecord side v.1 v.2).1⟩) := by
  unfold pairArrival
  rw [pairTime_eq_source,moving_eq]
  unfold pairState Caloric.Actual.pairRunRecord Caloric.Actual.pairRunDuration Caloric.Actual.renewalAcceptedRecord
    Caloric.Actual.pairRun Caloric.Actual.renewalStateST
  rw [pairPoint_eq_source]
  rfl
private theorem pairJoint_eq_source (side target : Bool) :
    pairJoint side target=Caloric.Actual.pairGlobalJoint side target := by
  unfold pairJoint Caloric.Actual.pairGlobalJoint pairInputLaw
  simp_rw [phaseLaw_eq_source,wiener_eq,pairArrival_eq_source,pairTime_eq_source,pairPoint_eq_source,lt_top_iff_ne_top]
  rfl

theorem lemma_6 (θ : ℝ) (hθ : 0<θ) (hθ' : θ≤1/4)
    (f0 f1 : ℝ→ℝ≥0∞) (h0 : Measurable f0) (h1 : Measurable f1) :
    ∃ T : Bool→(Phase×ℝ)→ℝ≥0∞, (∀ i,Measurable (T i)) ∧
      (∀ i, pairOutput f0 false i + pairOutput f1 true i=(phaseLaw.prod volume).withDensity (T i)) ∧
      (∫⁻ w, ∫⁻ t, (T false (w,t))^(1+θ)+(T true (w,t))^(1+θ) ∂volume ∂phaseLaw)^(1/(1+θ):ℝ) ≤
      ENNReal.ofReal (1 - pairGain θ*θ/(27*(1+θ)))*qNorm volume (1+θ) (fun t=>f0 t+f1 t) := by
  simpa [pairOutput,pairJoint_eq_source,phaseLaw_eq_source,Caloric.Actual.pairOutputReference,
    Caloric.Actual.literalPairFactor,Caloric.Actual.literalPairGain,pairGain,qNorm] using
    Caloric.Actual.literal_lemma6_pair hθ hθ' h0 h1

private theorem normalGroup_eq_source {ρ : ℝ} (hρ : 0<ρ) (k : ℕ) (e : Word k) :
    normalGroup ρ k e=Caloric.Actual.actualSpatialGroup ρ e := by
  let d : ℝ≥0:=⟨(ρ^(k-1))^2,by positivity⟩
  have hd:Real.sqrt (d:ℝ)=ρ^(k-1):=Real.sqrt_sq (pow_nonneg hρ.le _)
  rw [←Caloric.Actual.renewalNormalizedCarrier_group_eq hρ hd e]
  unfold normalGroup Caloric.Actual.renewalNormalizedCarrier
  rw [labelGroup_eq_source,hd]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change ρ^(k-1) • ((ρ^(k-1))⁻¹ • y) ∈ Caloric.Actual.renewalPhysicalCantorGroup ρ e
    rwa [smul_smul,mul_inv_cancel₀ (pow_pos hρ _).ne',one_smul]
  · intro hx
    refine ⟨ρ^(k-1)•x,hx,?_⟩
    change (ρ^(k-1))⁻¹ • (ρ^(k-1) • x)=x
    rw [smul_smul,inv_mul_cancel₀ (pow_pos hρ _).ne',one_smul]
private theorem listTarget_eq_source (B n : ℕ) (hB:0<B) (w : Env n) (C : Set (Space 1)) :
    (listTarget B n w C)ᶜ=Caloric.Actual.actualListDomain C
      (Caloric.Actual.normalizedListLength B (n+1))
      (Caloric.Actual.normalizedListOnset B (n+1)) (Caloric.Actual.listPhaseAssembly w) := by
  ext z
  unfold listTarget Caloric.Actual.actualListDomain
  simp only [Set.mem_compl_iff,Set.mem_setOf_eq,not_and_or,not_forall,not_not]
  rw [Caloric.Actual.listWindowOpen,Set.mem_iUnion]
  apply or_congr Iff.rfl
  apply exists_congr
  intro j
  unfold listWindows Caloric.Actual.normalizedListOnset Caloric.Actual.listPhaseAssembly
  rw [Caloric.Actual.normalizedListLength_power hB,show n+1-1=n by omega,openWindows_eq_source]
  rfl
private theorem selectedJoint_eq_source {E : Type*} [Fintype E] [Nonempty E] [MeasurableSpace E]
    [DiscreteMeasurableSpace E] {n k B : ℕ} (hB : 0<B) {ρ : ℝ}
    (G : Caloric.Actual.ActualRestrictedGroups k ρ E)
    (κ : Kernel (SelectedInput n E) (Space 1)) :
    selectedJoint B G.group κ=Caloric.Actual.actualRestrictedListJointTransport G B κ := by
  have hCar:IsClosed G.carrier:=G.carrier_compact.isClosed
  have hT (v:SelectedSample n E):selectedTime B G.group v=
      Caloric.Actual.restrictedSampleExit G B v:=by
    unfold selectedTime
    change firstOutside .future (listTarget B n (selectedEnv v) G.carrier)ᶜ (selectedStart v) v.2=_
    rw [listTarget_eq_source B n hB]
    rw [exitTime_eq .future (Caloric.Actual.actualListDomain_open hCar _ _ _)]
    rfl
  have hP (v:SelectedSample n E):selectedPoint B G.group v=Caloric.Actual.restrictedSampleContact G B v:=by
    unfold selectedPoint
    rw [hT,moving_eq]
    rfl
  have hR (v:SelectedSample n E):
      selectedMark G.group (selectedPoint B G.group v).1=
        G.outputLabel (Caloric.Actual.restrictedSampleContact G B v).1:=by
    rw [hP]
    rfl
  have hSample:selectedSample κ=Caloric.Actual.restrictedSampleMeasure κ:=by
    unfold selectedSample Caloric.Actual.restrictedSampleMeasure
    rw [phaseLaw_eq_source,wiener_eq]
    rfl
  have hS:{v:SelectedSample n E | (selectedStart v).2.val∈openWindows 1 v.1.1.2 ∧ selectedTime B G.group v<(∞ : ℝ≥0∞)}
      =Caloric.Actual.restrictedSampleLive G B:=by
    ext v
    simp only [Set.mem_setOf_eq,hT,lt_top_iff_ne_top,Caloric.Actual.restrictedSampleLive,
      openWindows_eq_source,one_mul,Caloric.Actual.renewalActualOpenAt]
    rfl
  unfold selectedJoint Caloric.Actual.actualRestrictedListJointTransport
  rw [hSample,hS]
  congr 1
  funext v
  rw [hR,hP]
  rfl

theorem lemma_7 (B n k : ℕ) (hB : 32≤B) (hEven : Even B) (hk : 0<k) (ρ : ℝ)
    (hρ : 0<ρ) (hSmall : ρ≤(1/2:ℝ)^8) (hSep : 2*ρ≤b)
    (E : Type*) [Fintype E] [Nonempty E] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (label : E↪Word k) (A : E→Set (Space 1))
    (hCompact : ∀ e,IsCompact (A e)) (hNonempty : ∀ e,(A e).Nonempty)
    (hSubset : ∀e,A e⊆normalGroup ρ k (label e))
    (κ : Kernel (SelectedInput n E) (Space 1)) [IsMarkovKernel κ]
    (hSupp : ∀ i:SelectedInput n E,∀ᵐ x∂κ i,x∈A i.2.2)
    (R : Measure (SelectedOutput n E×SelectedInput n E)) (hR : R≤ selectedJoint B A κ)
    (f : SelectedInput n E→ℝ≥0∞) (hf : Measurable f) :
    ∃g : SelectedOutput n E→ℝ≥0∞, Measurable g ∧
      Measure.map Prod.fst (R.withDensity (f∘Prod.snd))=(selectedOutputRef n E).withDensity g ∧
      qNorm (selectedOutputRef n E) (3/2) g≤ENNReal.ofReal (2^100*(Real.sqrt ((B:ℝ)^n))^4)*
        qNorm (selectedInputRef n E) (3/2) f := by
  obtain ⟨K,hK⟩:=hEven
  have hKK:16≤K:=by omega
  have hB':B=2*K:=by omega
  subst B
  rw [show K+K=2*K by omega] at hR ⊢
  let G:Caloric.Actual.ActualRestrictedGroups k ρ E:=
    ⟨label,A,hCompact,hNonempty,fun e=>by simpa only [normalGroup_eq_source hρ] using hSubset e⟩
  have hR':R≤Caloric.Actual.actualRestrictedListJointTransport G (2*K) κ:=by
    rw [←selectedJoint_eq_source (by omega:0<2*K) G κ]
    exact hR
  have H:=Caloric.Actual.actual_restricted_list_lemma_7_positive_subkernel G hKK hk hρ hSmall hSep κ hSupp R hR' hf
  obtain ⟨g,hg,hMap,hBound⟩:=H
  refine ⟨g,hg,hMap,?_⟩
  have hScale : (Caloric.Actual.normalizedListScale (2*K) (n+1):ℝ)=((2*K:ℕ):ℝ)^n := by
    unfold Caloric.Actual.normalizedListScale
    push_cast
    rfl
  simpa only [hScale,Caloric.Actual.listLqNorm,Caloric.Actual.listEnergy,qNorm,
    selectedInputRef,selectedOutputRef,Caloric.Actual.restrictedListInputReference,
    Caloric.Actual.restrictedListOutputReference,olderLaw,Caloric.Actual.oldClockMeasure,phaseLaw_eq_source,
    show (1:ℝ)/(3/2)=2/3 by norm_num] using hBound

private theorem normalMark_eq_source {ρ : ℝ} (hρ : 0<ρ) (hρ3 : ρ≤1/3) (k : ℕ) (x : Space 1) :
    groupMark (normalGroup ρ k) x=Caloric.Actual.actualSpatialLabel ρ x := by
  classical
  by_cases h:∃e:Word k,x∈normalGroup ρ k e
  · unfold groupMark
    rw [dif_pos h]
    exact (Caloric.Actual.actualSpatialLabel_eq hρ hρ3
      (by simpa only [normalGroup_eq_source hρ] using h.choose_spec)).symm
  · unfold groupMark Caloric.Actual.actualSpatialLabel
    rw [dif_neg h]
    have hN:x∉Caloric.Actual.actualRescaledCantor ρ k:=by
      intro hx
      obtain ⟨e,he⟩:=Set.mem_iUnion.mp hx
      exact h ⟨e,by simpa only [normalGroup_eq_source hρ] using he⟩
    rw [dif_neg hN]
private theorem representative_eq_source (ρ : ℝ) {k : ℕ} (e : Word k) :
    normalRepresentative ρ k e=Caloric.Actual.actualNormalizedCantorRep ρ e := rfl
private theorem normalArray_eq_source (ρ : ℝ) (k : ℕ) :
    representativeArray ρ k=Caloric.Actual.actualNormalizedRepresentativeArray k ρ := rfl
private theorem normalCantor_eq_source {ρ : ℝ} (hρ : 0<ρ) (k : ℕ) :
    normalCantor ρ k=Caloric.Actual.actualRescaledCantor ρ k := by
  unfold normalCantor Caloric.Actual.actualRescaledCantor
  simp_rw [normalGroup_eq_source hρ]
private theorem unitTarget_eq_source (C : Set (Space 1)) (w : Phase) :
    (unitTarget C w)ᶜ=Caloric.Actual.renewalAcceptedDomain C w := by
  ext z
  unfold unitTarget Caloric.Actual.renewalAcceptedDomain Caloric.Actual.renewalActualOpenAt
  simp only [Set.mem_compl_iff,Set.mem_setOf_eq,not_and_or,not_not,openWindows_eq_source,one_mul,Caloric.Actual.timeValue]
private theorem markedOutput_eq_source {ρ : ℝ} (hρ : 0<ρ) (hρ3 : ρ≤1/3) (k : ℕ)
    (C : Set (Space 1)) (hC : IsClosed C) (w : Phase) (z : ST 1) :
    markedOutput (normalGroup ρ k) C w z=
      Measure.map (Caloric.Actual.actualAttemptMark (Caloric.Actual.actualSpatialLabel (k:=k) ρ))
        (Caloric.Actual.renewalPointOutput C w (z.2.val,z.1)) := by
  unfold markedOutput
  rw [unitTarget_eq_source,exit_eq .future (Caloric.Actual.renewalAcceptedDomain_open hC w)]
  simp_rw [normalMark_eq_source hρ hρ3]
  unfold Caloric.Actual.caloricMeasure Caloric.Actual.renewalPointOutput
  have hL:=Caloric.Actual.actualSpatialLabel_measurable (k:=k) hρ hρ3
  have hQ:Measurable (fun s:ST 1=>(s.2.val,Caloric.Actual.actualSpatialLabel (k:=k) ρ s.1)):=
    (Caloric.Actual.continuous_timeValue.measurable.comp measurable_snd).prodMk (hL.comp measurable_fst)
  have hF:=Caloric.Actual.renewalAcceptedRecord_joint_measurable (C:=C) hC
  have hF' : Measurable (fun p:Paths 1=>Caloric.Actual.renewalAcceptedRecord C w ((z.2.val,z.1),p)) :=
    hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [Measure.map_map hQ (Caloric.Actual.exitPoint_measurable (Caloric.Actual.renewalAcceptedDomain_open hC w) z),
    Measure.map_map (Caloric.Actual.actualAttemptMark_measurable hL) hF']
  rfl
private theorem totalVariation_eq_source {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : totalVariation μ ν=Caloric.Actual.signedMeasureTV μ ν := by
  unfold totalVariation Caloric.Actual.signedMeasureTV
  rw [dif_pos ⟨inferInstance,inferInstance⟩]

theorem lemma_8 (M k : ℕ) (hM : 19≤M)
    (e : Word (k+1)) (x : Space 1) (hx : x∈normalGroup ((1/2:ℝ)^M) (k+1) e) (t : ℝ) :
    let ρ := (1/2:ℝ)^M
    let A := normalGroup ρ (k+1)
    let z := (normalRepresentative ρ (k+1) e, (⟨t⟩:Time))
    let P := {normalRepresentative ρ (k+1) (Fin.lastCases false (fun j=>e j.castSucc)),
      normalRepresentative ρ (k+1) (Fin.lastCases true (fun j=>e j.castSucc))}
    let G := b/ρ-1
    let ξ := b*ρ/(1-ρ)
    (∫⁻ w,totalVariation (markedOutput A P w z)
        (markedOutput A (representativeArray ρ (k+1)) w z) ∂phaseLaw) ≤ ENNReal.ofReal (2/(27*G)) ∧
    (∫⁻ w,totalVariation (markedOutput A (representativeArray ρ (k+1)) w z)
        (markedOutput A (normalCantor ρ (k+1)) w (x,⟨t⟩)) ∂phaseLaw) ≤
        ENNReal.ofReal (2048*ξ/26*(2+1/b)) := by
  dsimp only
  have hR:((1/2:ℝ)^M)=Caloric.Actual.contractRho M:=by rw [one_div];rfl
  simp_rw [hR]
  rw [hR,normalGroup_eq_source (Caloric.Actual.sourceListRho_bounds hM).1] at hx
  obtain ⟨hρ,hSmall,hSep⟩:=Caloric.Actual.sourceListRho_bounds hM
  have hρ3:Caloric.Actual.contractRho M≤1/3:=by norm_num at hSmall;linarith
  let ρ:=Caloric.Actual.contractRho M
  let s:Caloric.Actual.RenewalReleaseState:=(t,x)
  have hs:s.2∈Caloric.Actual.actualSpatialGroup ρ e:=hx
  have hP:{normalRepresentative ρ (k+1) (Fin.lastCases false (fun j=>e j.castSucc)),
      normalRepresentative ρ (k+1) (Fin.lastCases true (fun j=>e j.castSucc))}
      =Caloric.Actual.actualNormalizedSibling ρ e:=rfl
  have hC0: IsClosed (Caloric.Actual.actualNormalizedSibling ρ e):=
    (Caloric.Actual.actualNormalizedSibling_compact ρ e).isClosed
  have hC1:IsClosed (Caloric.Actual.actualNormalizedRepresentativeArray (k+1) ρ):=
    (Caloric.Actual.actualNormalizedRepresentativeArray_compact _ _).isClosed
  have hC2:IsClosed (Caloric.Actual.actualRescaledCantor ρ (k+1)):=
    (Caloric.Actual.actualRescaledCantor_compact hρ (by linarith)).isClosed
  have hOut0 (w:Phase):
      markedOutput (normalGroup ρ (k+1)) (Caloric.Actual.actualNormalizedSibling ρ e) w
        (normalRepresentative ρ (k+1) e,⟨t⟩)=Caloric.Actual.actualNormalizedIsolatedOutput ρ ((e,s),w):=by
    rw [markedOutput_eq_source hρ hρ3 _ _ hC0,Caloric.Actual.actualNormalizedIsolatedOutput_point hρ hρ3,representative_eq_source]
    rfl
  have hOut1 (w:Phase):
      markedOutput (normalGroup ρ (k+1)) (Caloric.Actual.actualNormalizedRepresentativeArray (k+1) ρ) w
        (normalRepresentative ρ (k+1) e,⟨t⟩)=Caloric.Actual.actualNormalizedAllRepsOutput ρ ((e,s),w):=by
    rw [markedOutput_eq_source hρ hρ3 _ _ hC1,Caloric.Actual.actualNormalizedAllRepsOutput_point hρ hρ3,representative_eq_source]
    rfl
  have hOut2 (w:Phase):
      markedOutput (normalGroup ρ (k+1)) (Caloric.Actual.actualRescaledCantor ρ (k+1)) w
        (x,⟨t⟩)=Caloric.Actual.actualNormalizedCompactOutput hρ (by linarith) ((e,s),w):=by
    rw [markedOutput_eq_source hρ hρ3 _ _ hC2,Caloric.Actual.actualNormalizedCompactOutput_point hρ hρ3 _ _ hs]
    rfl
  dsimp only [ρ] at hP hOut0 hOut1 hOut2
  rw [hP,normalArray_eq_source,normalCantor_eq_source hρ,phaseLaw_eq_source]
  simp_rw [hOut0,hOut1,hOut2,totalVariation_eq_source]
  have hWidth : b=Caloric.Actual.contractB := by simp [b,Caloric.Actual.contractB,one_div]
  rw [hWidth]
  change _ ≤ ENNReal.ofReal (Caloric.Actual.contractB1 M) ∧ _ ≤ ENNReal.ofReal (Caloric.Actual.contractB2 M)
  exact ⟨Caloric.Actual.actualNormalized_b1 hM e s,Caloric.Actual.actualSourceB2Comparison_proved hM k e s hs⟩

/- Same-path actual finite-chain bridge, source-only until kernel replay. -/
private theorem phaseCycle_eq_source (w : Phase) (t : ℝ) :
    phaseCycle w t=Caloric.Actual.palmCycle w.1 (w.2+t) := by
  let j:=Caloric.Actual.palmCycle w.1 (w.2+t)
  have hj:=Caloric.Actual.palmCycle_spec w.1 (w.2+t)
  have hGreatest:IsGreatest {k:ℤ|onset w k≤t} j:=by
    constructor
    · change onset w j≤t
      unfold onset
      rw [palmPoint_eq_source];linarith [hj.1]
    · intro k hk
      by_contra! H
      have hmono:Caloric.Actual.palmOnset w.1 (j+1)≤Caloric.Actual.palmOnset w.1 k:=
        (Caloric.Actual.palmOnset_strictMono w.1).monotone (by omega)
      change onset w k≤t at hk
      unfold onset at hk
      rw [palmPoint_eq_source] at hk
      linarith [hj.2]
  exact hGreatest.csSup_eq
private theorem phasePast_eq_source (w : Phase) (t : ℝ) :
    phasePast w t=Caloric.Actual.renewalHistory t w := by
  unfold phasePast Caloric.Actual.renewalHistory Caloric.Actual.renewalPhaseShift Caloric.Actual.renewalBranch
    Caloric.Actual.renewalPastView Caloric.Actual.renewalPast Caloric.Actual.palmShift
  rw [phaseCycle_eq_source]
  dsimp only
  rw [onset_eq_source]
  apply Prod.ext
  · funext j
    change w.1 (_ + j.val) = w.1 (j.val + _)
    rw [add_comm]
  · unfold Caloric.Actual.renewalOnset;ring
private theorem past_eq_source {N : ℕ} (r : Fin N→ℝ) (hr:∀j,0<r j) (t : ℝ) :
    pastMeasurable r t=Caloric.Actual.renewalFamilyFiltration r hr t := by
  unfold pastMeasurable Caloric.Actual.renewalFamilyFiltration
  congr 1
  funext w j
  exact phasePast_eq_source (w j) (t/r j)
private theorem independent_to_source {n : ℕ} {X : Type*} {f : StageParam (n+1)→X}
    (h:newestIndependent f) : Caloric.Actual.renewalNewestIndependent f := by
  intro w w' t hsame
  exact h w w' (fun j=>hsame j.castSucc (by simp)) t
private theorem physicalScale_eq_source (B : ℕ) (a : ℝ≥0) (j : ℕ) :
    (a:ℝ)/(B:ℝ)^j=Caloric.Actual.renewalListScale B a j := by
  unfold Caloric.Actual.renewalListScale Caloric.Actual.anchorRad
  rw [div_eq_mul_inv,inv_pow]
private theorem tailTarget_eq_source {n B : ℕ} (hB:0<B) {a:ℝ≥0}(ha:0<a)
    (w:Family (n+1))(C:Set (Space 1))(m:ℕ):
    (tailTarget C (fun j:Fin (n+1)=>(a:ℝ)/(B:ℝ)^j.val) w m)ᶜ=
      Caloric.Actual.renewalTailDomain B a w C m := by
  apply compl_injective
  ext z
  rw [compl_compl,Set.mem_compl_iff,Caloric.Actual.renewalTailDomain_notMem_iff hB ha]
  simp only [tailTarget,Set.mem_setOf_eq,physicalScale_eq_source]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro _
  exact not_congr (windows_scaled_iff (Caloric.Actual.renewalListScale_pos hB ha _) (w j) z.2.val)
private theorem chainSampleLaw_eq_source (n : ℕ) :
    chainSampleLaw (n+1)=Caloric.Actual.renewalExperimentLaw n := by
  unfold chainSampleLaw Caloric.Actual.renewalExperimentLaw Caloric.Actual.renewalInputExternalLaw familyLaw
  rw [phaseLaw_eq_source,wiener_eq]
  rfl
private theorem chainWeight_eq_source {n : ℕ}(f:StageParam (n+1)→ℝ≥0∞) :
    chainWeight f=Caloric.Actual.renewalWeightedExperiment f := by
  unfold chainWeight Caloric.Actual.renewalWeightedExperiment
  rw [chainSampleLaw_eq_source]
  rfl
private theorem sampledLocation_eq_source {n : ℕ} (C : Set (Space 1)) (x0 : Space 1)
    (κ : Kernel (StageParam (n+1)) ℝ) (v : ChainSample (n+1)) :
    sampledLocation C x0 κ v=Caloric.Actual.renewalIncomingPoint κ C (x0 0) v := by
  unfold sampledLocation Caloric.Actual.renewalIncomingPoint Caloric.Actual.renewalKernelGroupQuantile
    Caloric.Actual.renewalGroupRetract Caloric.Actual.renewalKernelQuantile Caloric.Actual.renewalMeasureQuantile
    Caloric.Actual.renewalScalarCarrier
  have hPoint : realPoint = Caloric.Actual.renewalScalarPoint := by funext x; rfl
  simp only [hPoint,quantile,chainParam,Caloric.Actual.renewalExperimentParam]
  split_ifs <;> simp_all [Caloric.Actual.renewalScalarPoint_coord_inverse]
private theorem chainTime_eq_source {n B : ℕ} (hB:0<B) {a:ℝ≥0}(ha:0<a)
    (κ:Kernel (StageParam (n+1)) ℝ) (C:Set (Space 1))(hC:IsClosed C)(x0:Space 1)
    (v:ChainSample (n+1))(m:ℕ):
    chainTime C (fun j:Fin (n+1)=>(a:ℝ)/(B:ℝ)^j.val) v.1 (chainStart C x0 κ v) v.2.2.2 m=
      Caloric.Actual.renewalExperimentElapsed B a κ C (x0 0) m v := by
  unfold chainTime
  rw [tailTarget_eq_source hB ha,exitTime_eq .future (Caloric.Actual.renewalTailDomain_open B a v.1 hC m)]
  unfold chainStart
  rw [sampledLocation_eq_source]
  rfl
private theorem chainContact_eq_source {n B : ℕ} (hB:0<B) {a:ℝ≥0}(ha:0<a)
    (κ:Kernel (StageParam (n+1)) ℝ) (C:Set (Space 1))(hC:IsClosed C)(x0:Space 1)
    (v:ChainSample (n+1))(m:ℕ):
    (tailContact C (fun j:Fin (n+1)=>(a:ℝ)/(B:ℝ)^j.val) v.1 (chainStart C x0 κ v) v.2.2.2 m).2.val=
      v.2.1+(Caloric.Actual.renewalExperimentElapsed B a κ C (x0 0) m v).toReal := by
  unfold tailContact
  rw [chainTime_eq_source hB ha κ C hC,moving_eq]
  rfl
private theorem chainStep_eq_source {n B : ℕ} (hB:0<B) {a:ℝ≥0}(ha:0<a)
    (κ:Kernel (StageParam (n+1)) ℝ) (C:Set (Space 1))(hC:IsClosed C)(x0:Space 1)
    (v:ChainSample (n+1)):
    chainStep C (fun j:Fin (n+1)=>(a:ℝ)/(B:ℝ)^j.val) x0 κ v=
      Caloric.Actual.renewalActualStep (B:=B) a κ C (x0 0) v := by
  funext m i
  apply propext
  unfold chainStep Caloric.Actual.renewalActualStep Caloric.Actual.renewalChoosesOlder
  rw [chainContact_eq_source hB ha κ C hC]
  simp_rw [physicalScale_eq_source]
  apply and_congr_right
  intro _
  rw [windows_scaled_iff (Caloric.Actual.renewalListScale_pos hB ha _)]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  exact imp_congr_right (fun _=>not_congr (windows_scaled_iff
    (Caloric.Actual.renewalListScale_pos hB ha _) (v.1 j) _))
private theorem visits_eq_source {n B : ℕ} (hB:0<B) {a:ℝ≥0}(ha:0<a)
    (κ:Kernel (StageParam (n+1)) ℝ) (C:Set (Space 1))(hC:IsClosed C)(x0:Space 1)(i:Fin (n+1)):
    visitsIndex C (fun j:Fin (n+1)=>(a:ℝ)/(B:ℝ)^j.val) x0 κ i=
      Caloric.Actual.renewalVisits (B:=B) a κ C (x0 0) i := by
  unfold visitsIndex Caloric.Actual.renewalVisits Caloric.Actual.renewalActualChain
  simp_rw [chainStep_eq_source hB ha κ C hC]
private theorem finalListSubmeasure_eq_source {n B : ℕ} (hB:0<B) {a:ℝ≥0}(ha:0<a)
    (κ:Kernel (StageParam (n+1)) ℝ) (C:Set (Space 1))(hC:IsClosed C)(x0:Space 1)
    (f:StageParam (n+1)→ℝ≥0∞)(i:Fin (n+1)):
    finalListSubmeasure C (fun j:Fin (n+1)=>(a:ℝ)/(B:ℝ)^j.val) x0 κ f i=
      Caloric.Actual.renewalActualFinalSubmeasure (B:=B) a κ C (x0 0) i f := by
  unfold finalListSubmeasure Caloric.Actual.renewalActualFinalSubmeasure
  rw [chainWeight_eq_source]
  have hSet:finalListEvent C (fun j:Fin (n+1)=>(a:ℝ)/(B:ℝ)^j.val) x0 κ i=
    Caloric.Actual.renewalFinalList (B:=B) a κ C (x0 0) i:=by
    unfold finalListEvent Caloric.Actual.renewalFinalList Caloric.Actual.renewalActualChain
    simp_rw [chainStep_eq_source hB ha κ C hC]
  rw [hSet]
  unfold Caloric.Actual.renewalFinalListFinite
  simp_rw [chainTime_eq_source hB ha κ C hC,lt_top_iff_ne_top]
  congr 1
  funext v
  unfold tailContact Caloric.Actual.renewalExperimentRecord
  rw [chainTime_eq_source hB ha κ C hC,moving_eq]
  unfold chainStart
  rw [sampledLocation_eq_source]
  rfl

theorem lemma_9 (B n : ℕ) (hB : 32≤B) (hEven : Even B) (a : ℝ) (ha : 0<a)
    (C : Set (Space 1)) (hC : IsCompact C) (x0 : Space 1) (hx0 : x0∈C)
    (κ : Kernel (StageParam (n+1)) ℝ) [IsMarkovKernel κ]
    (f : StageParam (n+1)→ℝ≥0∞) (hf : Measurable f)
    (hκInd : newestIndependent (fun v=>κ v)) (hfInd : newestIndependent f)
    (hκPast : ∀ t, Measurable[pastMeasurable (fun j:Fin (n+1)=>a/(B:ℝ)^j.val) t] (fun w=>κ (w,t)))
    (hfPast : ∀ t, Measurable[pastMeasurable (fun j:Fin (n+1)=>a/(B:ℝ)^j.val) t] (fun w=>f (w,t)))
    (hClosed : ∀ w t (i:Fin (n+1)), i.val<n → t∈openWindows (a/(B:ℝ)^i.val) (w i) → f (w,t)=0)
    (i : Fin (n+1)) (hi : i.val<n) :
    let r : Fin (n+1)→ℝ := fun j=>a/(B:ℝ)^j.val
    let cost := ENNReal.ofReal (3/(27*65537:ℝ)*(65537*Real.sqrt ((B:ℝ)⁻¹))^(n-i.val))
    let ν := chainWeight f
    ν (visitsIndex C r x0 κ i) ≤ cost*ν univ ∧
      (finalListSubmeasure C r x0 κ f i) univ≤cost*ν univ := by
  obtain ⟨K,hK⟩:=hEven
  have hKK:16≤K:=by omega
  have hB':B=2*K:=by omega
  subst B
  rw [show K+K=2*K by omega] at hκPast hfPast hClosed ⊢
  let A:ℝ≥0:=⟨a,ha.le⟩
  have hA:0<A:=ha
  have hBpos:0<2*K:=by omega
  let r(j:Fin (n+1)):=Caloric.Actual.renewalListScale (2*K) A j.val
  have hr (j:Fin (n+1)):0<r j:=Caloric.Actual.renewalListScale_pos hBpos hA j.val
  have hR : r = (fun j : Fin (n+1) => a / ((2*K:ℕ):ℝ)^j.val) := funext (fun j=> (physicalScale_eq_source (2*K) A j.val).symm)
  have hκ:Caloric.Actual.renewalInputLawAdapted r hr κ:=by
    intro t
    rw [←past_eq_source r hr]
    rw [hR]
    exact hκPast t
  have hfp:Caloric.Actual.renewalInputDensityAdapted r hr f:=by
    intro t
    rw [←past_eq_source r hr]
    rw [hR]
    exact hfPast t
  have hOld:∀w t (j:Fin (n+1)),j.val<n→Caloric.Actual.renewalActualOpenAt (t/r j) (w j)→f (w,t)=0:=by
    intro w t j hj hOpen
    apply hClosed w t j hj
    change t ∈ openWindows ((fun j : Fin (n+1) => a / ((2*K:ℕ):ℝ)^j.val) j) (w j)
    rw [←hR]
    exact (windows_scaled_iff (hr j) (w j) t).mpr hOpen
  let w₀:Phase:=(fun _=>0,0)
  have hX:Caloric.Actual.renewalScalarPoint (x0 0)∈C:=by rwa [Caloric.Actual.renewalScalarPoint_coord_inverse]
  have hi':i<Fin.last n:=hi
  have Hv:=Caloric.Actual.renewalActualVisit_L1_bound hKK hA κ hκ (independent_to_source hκInd)
    hC ⟨x0,hx0⟩ hX w₀ f hf hfp (independent_to_source hfInd) hOld i hi'
  have Hf:=Caloric.Actual.renewalActualFinalSubmeasure_L1_bound hKK hA κ hκ (independent_to_source hκInd)
    hC ⟨x0,hx0⟩ hX w₀ f hf hfp (independent_to_source hfInd) hOld i hi'
  have hV:=Caloric.Actual.renewalVisits_measurable hBpos hA κ hC.isClosed (x0 0) i
  dsimp only
  have hAco : (A:ℝ)=a := rfl
  rw [←hAco]
  rw [chainWeight_eq_source,visits_eq_source hBpos hA κ C hC.isClosed,
    finalListSubmeasure_eq_source hBpos hA κ C hC.isClosed]
  unfold Caloric.Actual.renewalWeightedExperiment at *
  rw [withDensity_apply _ hV,←lintegral_indicator hV,withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  exact ⟨Hv,Hf⟩

/- Source-only, uncompiled exact literal physical joint-energy bridge. -/
private theorem groupMark_source {ρ : ℝ} {k : ℕ} (hρ : 0<ρ) (hρ3 : ρ≤1/3)
    (d : ℝ≥0) (hd : Real.sqrt (d:ℝ)=ρ^(k-1)) (x : Space 1) :
    groupMark (labelGroup ρ k) x=Caloric.Actual.renewalPhysicalCantorLabel ρ d (x 0) := by
  classical
  by_cases h:∃e:Word k,x∈labelGroup ρ k e
  · unfold groupMark
    rw [dif_pos h]
    have hx:=h.choose_spec
    rw [labelGroup_eq_source] at hx
    have he:=Caloric.Actual.renewalPhysicalCantorLabel_eq hρ hρ3 hd h.choose
      (x:=x 0) (by rwa [Caloric.Actual.renewalScalarPoint_coord_inverse])
    exact he.symm
  · unfold groupMark
    rw [dif_neg h]
    unfold Caloric.Actual.renewalPhysicalCantorLabel
    rw [Caloric.Actual.renewalScalarPoint_coord_inverse]
    unfold Caloric.Actual.actualSpatialLabel
    have hN : ((Real.sqrt (d:ℝ))⁻¹•x)∉Caloric.Actual.actualRescaledCantor ρ k := by
      intro hx
      obtain ⟨e,he⟩:=Set.mem_iUnion.mp hx
      rw [←Caloric.Actual.renewalNormalizedCarrier_group_eq hρ hd e] at he
      change Real.sqrt (d:ℝ)•((Real.sqrt (d:ℝ))⁻¹•x)∈Caloric.Actual.renewalPhysicalCantorGroup ρ e at he
      rw [smul_smul,mul_inv_cancel₀ (by rw [hd];exact (pow_pos hρ _).ne'),one_smul] at he
      exact h ⟨e,by rwa [labelGroup_eq_source]⟩
    rw [dif_neg hN]

private noncomputable def sourceLabel (M n : ℕ) (hM : 19≤M) : ℝ→Word n :=
  Caloric.Actual.renewalPhysicalCantorLabel (k:=n) (Caloric.Actual.contractRho M)
    (Caloric.Actual.renewalYoungestLength (2*Caloric.Actual.sourceListK M) 1 (n-1))
private theorem sourceLabel_measurable (M n : ℕ) (hM : 19≤M) :
    Measurable (sourceLabel M n hM) :=
  Caloric.Actual.renewalPhysicalCantorLabel_measurable
    (Caloric.Actual.sourceListRho_bounds hM).1
    (by have :=(Caloric.Actual.sourceListRho_bounds hM).2.1;norm_num at this;linarith) _
private theorem sourceLabel_groupMark (M n : ℕ) (hM : 19≤M) (x : Space 1) :
    groupMark (labelGroup (parameterRho M) n) x=sourceLabel M n hM (x 0) := by
  rw [parameterRho_eq]
  apply groupMark_source (Caloric.Actual.sourceListRho_bounds hM).1
    (by have :=(Caloric.Actual.sourceListRho_bounds hM).2.1;norm_num at this;linarith)
  rw [sourceB_eq M hM]
  exact Caloric.Actual.renewalSourceYoungestSqrt M (n-1)
private noncomputable def sourceStageLabelKernel (M n : ℕ) (hM : 19≤M) (η : Measure (ST 1))
    [IsFiniteMeasure η] : Kernel (Older n) (ℝ×Word n) :=
  Caloric.Actual.actualLocationLabelKernel (Caloric.Actual.literalSourceStageKernel M hM η n)
    (sourceLabel M n hM)
private instance (M n : ℕ) (hM : 19≤M) (η : Measure (ST 1)) [IsFiniteMeasure η] :
    IsFiniteKernel (sourceStageLabelKernel M n hM η) := by
  unfold sourceStageLabelKernel
  infer_instance

private theorem stageJoint_eq_source (M k : ℕ) (hM : 19≤M) (η : Measure (ST 1))
    [IsFiniteMeasure η] :
    stageJoint (parameterRho M) η k=
      (Caloric.Actual.renewalEnvironment k)⊗ₘsourceStageLabelKernel M k hM η := by
  let B:=2*Caloric.Actual.sourceListK M
  let C:=Caloric.Actual.renewalPhysicalCantor (Caloric.Actual.contractRho M)
  have hB:0<B:=by unfold B;have:=Caloric.Actual.sourceListK_ge16 hM;omega
  have hρ:0<Caloric.Actual.contractRho M:=(Caloric.Actual.sourceListRho_bounds hM).1
  have hρ1:Caloric.Actual.contractRho M<1:=by have:=(Caloric.Actual.sourceListRho_bounds hM).2.1;norm_num at this;linarith
  have hC:IsClosed C:=(Caloric.Actual.renewalPhysicalCantor_compact hρ.le hρ1).isClosed
  cases k with
  | zero =>
    let D: Set (ST 1):={z|z.1∈C}
    have hD:IsClosed D:=hC.preimage continuous_fst
    have hTarget (w:Older 0):stageTarget (parameterRho M) 0 w=D:=by
      ext z;simp [stageTarget,D,physicalCantor_eq_source,parameterRho_eq,C]
    have hT (v:Older 0×(ST 1×Paths 1)):
        stageTime (parameterRho M) 0 v=Caloric.Actual.exitTime .forward Dᶜ v.2.1 v.2.2:=by
      unfold stageTime;rw [hTarget,exitTime_eq .future hD.isOpen_compl];rfl
    -- Both zero-clock reports have the unique empty word. This also
    -- handles the unnormalized spatial zeroth-stage index exactly.
    let F(v:Older 0×(ST 1×Paths 1)):ListIn 0 0:=
      (v.1,((Caloric.Actual.actualPhysicalExitRecord Dᶜ v.2).2.val,fun i=>Fin.elim0 i))
    have hF:Measurable F:=measurable_fst.prodMk
      (((Caloric.Actual.continuous_timeValue.measurable.comp measurable_snd).comp
        ((Caloric.Actual.actualPhysicalExitRecord_measurable hD.isOpen_compl).comp measurable_snd)).prodMk measurable_const)
    have hA:MeasurableSet {v:Older 0×(ST 1×Paths 1)|stageTime (parameterRho M) 0 v<(∞ : ℝ≥0∞)}:=by
      simp_rw [hT,lt_top_iff_ne_top]
      exact measurable_snd (Caloric.Actual.actualPhysicalExitSuccess_measurable hD.isOpen_compl)
    have hR : (fun v=>(v.1,((stagePoint (parameterRho M) 0 v).2.val,
        groupMark (labelGroup (parameterRho M) 0) (stagePoint (parameterRho M) 0 v).1)))=F:=by
      funext v
      unfold F stagePoint
      rw [hT,moving_eq]
      congr 2
      exact Subsingleton.elim _ _
    unfold stageJoint stageInput
    rw [hR,wiener_eq,olderLaw_eq_source]
    ext S hS
    rw [Measure.map_apply hF hS,Measure.restrict_apply (hF hS),
      Measure.prod_apply ((hF hS).inter hA),Measure.compProd_apply hS]
    apply lintegral_congr
    intro w
    let S0: Set (ℝ×Word 0):=Prod.mk w⁻¹' S
    have hS0:MeasurableSet S0:=(measurable_const.prodMk measurable_id) hS
    unfold sourceStageLabelKernel Caloric.Actual.actualLocationLabelKernel
    have hQ : Measurable (fun z : ℝ×ℝ => (z.1,sourceLabel M 0 hM z.2)) := measurable_fst.prodMk ((sourceLabel_measurable M 0 hM).comp measurable_snd)
    rw [Kernel.map_apply' _ hQ _ hS0]
    unfold Caloric.Actual.literalSourceStageKernel Caloric.Actual.actualLiteralStageKernel
    rw [Kernel.const_apply,Caloric.Actual.actualStaticBaseScalar,
      Measure.map_apply (Caloric.Actual.renewalPhysicalReport_measurable _
        Caloric.Actual.renewalScalarReportCoord_measurable) (hQ hS0),
      Caloric.Actual.actualStaticBaseHit]
    change _ = (η.bind (Caloric.Actual.actualPhysicalHitKernel hD.isOpen_compl)) _
    rw [←mixedHit_forward_eq η D hD]
    unfold mixedHit
    simp_rw [wiener_eq,hT,exitTime_eq .future hD.isOpen_compl,moving_eq]
    change _ = (Measure.map (Caloric.Actual.actualPhysicalExitRecord Dᶜ)
      ((η.prod (Caloric.Actual.wienerMeasure 1)).restrict {v | Caloric.Actual.exitTime .forward Dᶜ v.1 v.2 < (⊤ : ℝ≥0∞)})) _
    have hPre := (Caloric.Actual.renewalPhysicalReport_measurable _
      Caloric.Actual.renewalScalarReportCoord_measurable) (hQ hS0)
    rw [Measure.map_apply (Caloric.Actual.actualPhysicalExitRecord_measurable hD.isOpen_compl) hPre,
      Measure.restrict_apply ((Caloric.Actual.actualPhysicalExitRecord_measurable hD.isOpen_compl) hPre)]
    congr 1
    ext v
    simp [F,S0,hT,Caloric.Actual.renewalPhysicalReport,Caloric.Actual.actualPhysicalExitRecord,
      Caloric.Actual.actualPhysicalExitSuccess,Subsingleton.elim (sourceLabel M 0 hM _) (fun i=>Fin.elim0 i)]
    intro _
    rfl
  | succ n =>
    let T:=Caloric.Actual.renewalTailRunTime (n:=n) B 1 C 0
    let Z:=Caloric.Actual.renewalMixedHitRecord (n:=n) B 1 C 0 Caloric.Actual.renewalScalarReportCoord
    let A:=Caloric.Actual.renewalMixedHitSuccess (n:=n) B 1 C 0
    let L:=sourceLabel M (n+1) hM
    let Q(v:ℝ×ℝ):ℝ×Word (n+1):=(v.1,L v.2)
    let F(v:Older (n+1)×(ST 1×Paths 1)):ListIn (n+1) (n+1):=(v.1,Q (Z v))
    have hA:=Caloric.Actual.renewalMixedHitSuccess_measurable (n:=n) hB (by norm_num:0<(1:ℝ≥0)) hC 0
    have hZ:=Caloric.Actual.renewalMixedHitRecord_measurable (n:=n) hB (by norm_num:0<(1:ℝ≥0)) hC 0
      Caloric.Actual.renewalScalarReportCoord Caloric.Actual.renewalScalarReportCoord_measurable
    have hQ:Measurable Q:=measurable_fst.prodMk ((sourceLabel_measurable M (n+1) hM).comp measurable_snd)
    have hF:Measurable F:=measurable_fst.prodMk (hQ.comp hZ)
    have he (v:Older (n+1)×(ST 1×Paths 1)):stageTime (parameterRho M) (n+1) v=T v:=by
      unfold stageTime T Caloric.Actual.renewalTailRunTime
      rw [stageTarget_tail_eq M hM,exitTime_eq .future (Caloric.Actual.renewalTailDomain_open B 1 v.1 hC 0)]
      rfl
    have hR : (fun v=>(v.1,((stagePoint (parameterRho M) (n+1) v).2.val,
        groupMark (labelGroup (parameterRho M) (n+1)) (stagePoint (parameterRho M) (n+1) v).1)))=F:=by
      funext v
      unfold F Q
      rw [sourceLabel_groupMark]
      unfold stagePoint
      rw [he,moving_eq]
      rfl
    unfold stageJoint stageInput
    rw [hR,wiener_eq,olderLaw_eq_source]
    simp_rw [he,lt_top_iff_ne_top]
    change Measure.map F (((Caloric.Actual.renewalEnvironment (n+1)).prod (η.prod (Caloric.Actual.wienerMeasure 1))).restrict A)=_
    ext S hS
    rw [Measure.map_apply hF hS,Measure.restrict_apply (hF hS),
      Measure.prod_apply ((hF hS).inter hA),Measure.compProd_apply hS]
    apply lintegral_congr
    intro w
    let S0: Set (ℝ×Word (n+1)):=Prod.mk w⁻¹' S
    have hS0:MeasurableSet S0:=(measurable_const.prodMk measurable_id) hS
    unfold sourceStageLabelKernel Caloric.Actual.actualLocationLabelKernel
    rw [Kernel.map_apply' _ hQ _ hS0]
    unfold Caloric.Actual.literalSourceStageKernel Caloric.Actual.actualLiteralStageKernel Caloric.Actual.renewalMixedHitKernel
    rw [Caloric.Actual.actualRenewalHitKernel_apply _ _ _ _ hZ _ (hQ hS0)]
    congr 1
    ext v
    simp [F,S0,A,Z,B,C,and_comm]

private theorem stageAC_equiv (M k : ℕ) (hM : 19≤M) (η : Measure (ST 1)) [IsFiniteMeasure η] :
    stageJoint (parameterRho M) η k ≪ listInReference k k ↔
      ∀ᵐ w ∂Caloric.Actual.renewalEnvironment k,
        (Caloric.Actual.literalSourceStageKernel M hM η k w).fst≪(volume:Measure ℝ) := by
  let L:=sourceStageLabelKernel M k hM η
  have hm (w : Older k) : L.fst w=(Caloric.Actual.literalSourceStageKernel M hM η k).fst w :=
    Caloric.Actual.actualLocationLabelKernel_time_marginal _ _ (sourceLabel_measurable M k hM) w
  rw [stageJoint_eq_source M k hM η]
  change (_⊗ₘL)≪_ ↔ _
  constructor
  · intro h
    have hh:=Caloric.Actual.actualLabeledHit_conditional_ac (Caloric.Actual.renewalEnvironment k) L h
    filter_upwards [hh] with w hw
    rwa [hm w] at hw
  · intro h
    have hh:∀ᵐw∂Caloric.Actual.renewalEnvironment k,L.fst w≪(volume:Measure ℝ):=by
      filter_upwards [h] with w hw
      rwa [hm w]
    rw [Caloric.Actual.actualLabeledHit_joint_density _ L hh]
    exact withDensity_absolutelyContinuous _ _

private theorem stageEnergy_eq_source (M k : ℕ) (hM : 19≤M) (η : Measure (ST 1)) [IsFiniteMeasure η]
    (hAC : stageJoint (parameterRho M) η k≪listInReference k k) (q : ℝ) :
    stageEnergy (parameterRho M) η k q=Caloric.Actual.literalSourceStageEnergy M hM η k q := by
  let L:=sourceStageLabelKernel M k hM η
  let ν:=listInReference k k
  let g:=Caloric.Actual.actualLabelTimeDensity L
  letI : SigmaFinite ν := by
    change SigmaFinite ((Caloric.Actual.renewalEnvironment k).prod ((volume:Measure ℝ).prod (Measure.count:Measure (Word k))))
    infer_instance
  letI : IsFiniteMeasure (stageJoint (parameterRho M) η k) := by
    rw [stageJoint_eq_source M k hM η]
    exact inferInstance
  have hL:∀ᵐw∂Caloric.Actual.renewalEnvironment k,L.fst w≪(volume:Measure ℝ):=by
    filter_upwards [(stageAC_equiv M k hM η).1 hAC] with w hw
    unfold L sourceStageLabelKernel
    rwa [Caloric.Actual.actualLocationLabelKernel_time_marginal _ _ (sourceLabel_measurable M k hM)]
  have hEq:stageJoint (parameterRho M) η k=ν.withDensity g:=by
    rw [stageJoint_eq_source M k hM η]
    exact Caloric.Actual.actualLabeledHit_joint_density _ L hL
  have hR:(stageJoint (parameterRho M) η k).rnDeriv ν=ᵐ[ν]g:=by
    apply (withDensity_eq_iff_of_sigmaFinite
      (Measure.measurable_rnDeriv _ _).aemeasurable
      (Caloric.Actual.actualLabelTimeDensity_measurable L).aemeasurable).1
    rw [Measure.withDensity_rnDeriv_eq _ _ hAC,hEq]
  unfold stageEnergy
  calc
    _=∫⁻v,g v ^ q∂ν:=lintegral_congr_ae (hR.mono fun v hv=>congrArg (fun a:ℝ≥0∞=>a^q) hv)
    _=_:=by
      rw [show ν=(Caloric.Actual.renewalEnvironment k).prod ((volume:Measure ℝ).prod (Measure.count:Measure (Word k))) from rfl,
        lintegral_prod _ ((Caloric.Actual.actualLabelTimeDensity_measurable L).pow_const q).aemeasurable]
      rfl

private theorem actualPropTwo_for_row (M : ℕ) (hM : M=43∨M=66) (η : Measure (ST 1))
    [IsFiniteMeasure η] (hAC : stageJoint (parameterRho M) η 0≪listInReference 0 0)
    (hE : stageEnergy (parameterRho M) η 0 (1+clockTheta M)<(∞ : ℝ≥0∞)) :
    Caloric.Actual.actualLiteralPropTwoConclusion M (by omega:19≤M) η (clockTheta M) (clockGamma M) := by
  let w₀ : Phase := (fun _=>0,0)
  have hA:=(stageAC_equiv M 0 (by omega:19≤M) η).1 hAC
  have hB:=stageEnergy_eq_source M 0 (by omega:19≤M) η hAC (1+clockTheta M)
  rw [hB] at hE
  rcases hM with rfl|rfl
  · simpa [clockTheta,clockGamma,Caloric.Actual.fixedTheta,Caloric.Actual.fixedGamma] using
      Caloric.Actual.actualLiteralPropTwo_fixed η w₀ hA (ne_of_lt hE)
  · have hTheta : clockTheta 66 = Caloric.Actual.allPoleTheta := by norm_num [clockTheta,Caloric.Actual.allPoleTheta,one_div]
    rw [hTheta] at hE
    simpa [clockTheta,clockGamma,Caloric.Actual.allPoleTheta,Caloric.Actual.allPoleGamma,one_div] using
      Caloric.Actual.actualLiteralPropTwo_allpole η w₀ hA (ne_of_lt hE)
-- Prevent imported proof-only instances from selecting a different
-- (definitionally equal) Borel structure in the strict comparison type.
attribute [-instance] Caloric.Actual.instMeasurableSpaceParTime Caloric.Actual.instBorelSpaceParTime in
theorem proposition_2 (M : ℕ) (hM : M=43∨M=66) (η : Measure (ST 1)) [IsFiniteMeasure η]
    (hAC : stageJoint (parameterRho M) η 0 ≪ listInReference 0 0)
    (hE : stageEnergy (parameterRho M) η 0 (1+clockTheta M)<(∞ : ℝ≥0∞)) :
    let ρ := parameterRho M
    let q := 1+clockTheta M
    let γ := clockGamma M
    (∀ k, stageJoint ρ η k ≪ listInReference k k) ∧
      ∀ k, stageEnergy ρ η (k+1) q≤ENNReal.ofReal (1-γ)*stageEnergy ρ η k q := by
  dsimp only
  have hAll:=actualPropTwo_for_row M hM η hAC hE
  have hStage (k:ℕ): stageJoint (parameterRho M) η k≪listInReference k k:=
    (stageAC_equiv M k (by omega:19≤M) η).2 (hAll k).1
  refine ⟨hStage,fun k=>?_⟩
  rw [stageEnergy_eq_source M (k+1) (by omega:19≤M) η (hStage (k+1)),
    stageEnergy_eq_source M k (by omega:19≤M) η (hStage k)]
  exact (hAll k).2.2.1

-- Prevent imported proof-only instances from selecting a different
-- (definitionally equal) Borel structure in the strict comparison type.
attribute [-instance] Caloric.Actual.instMeasurableSpaceParTime Caloric.Actual.instBorelSpaceParTime in
theorem lemma_10 (M : ℕ) (hM : M=43∨M=66) (η : Measure (ST 1)) [IsProbabilityMeasure η]
    (hAC : stageJoint (parameterRho M) η 0 ≪ listInReference 0 0)
    (hE : stageEnergy (parameterRho M) η 0 (1+clockTheta M)<(∞ : ℝ≥0∞)) :
    let ρ := parameterRho M
    let s := exponent M (clockTheta M) (clockGamma M)
    let A := logPower (clockTheta M)
    ∀ᵐ w ∂allClockLaw,
      let μ := (mixedHit η .future (infiniteTarget ρ w)).restrict {z | z.2.val<7}
      μ ≪ gaugeMeasure s A ∧
      ∃ σ : ℕ→Measure (ST 1), Monotone σ ∧ (∀ N,σ N≤μ) ∧
        (∀ E : Set (ST 1), MeasurableSet E→(⨆ N,σ N E)=μ E) ∧
        ∀ N, ∃ C>0, ∃ δ>0, ∀ z:ST 1, ∀ r>0, r<δ→
          σ N (Metric.ball z r)≤ENNReal.ofReal (C*sourceGauge s A r) := by
  dsimp only
  have hM':19≤M:=by omega
  let θ:=clockTheta M
  let γ:=clockGamma M
  let E0:ℝ:=(stageEnergy (parameterRho M) η 0 (1+θ)).toReal
  let w₀:Phase:=(fun _=>0,0)
  have hθ:0<θ:=by rcases hM with rfl|rfl <;> norm_num [θ,clockTheta]
  have hθ1:θ≤1:=by rcases hM with rfl|rfl <;> norm_num [θ,clockTheta]
  have hγ:0<γ:=by rcases hM with rfl|rfl <;> norm_num [γ,clockGamma,clockTheta]
  have hγ1:γ<1:=by rcases hM with rfl|rfl <;> norm_num [γ,clockGamma,clockTheta]
  have hE0 : 0≤E0 := ENNReal.toReal_nonneg
  have hBase:Caloric.Actual.literalSourceStageEnergy M hM' η 0 (1+θ)≤ENNReal.ofReal E0:=by
    rw [←stageEnergy_eq_source M 0 hM' η hAC,show E0=(stageEnergy (parameterRho M) η 0 (1+θ)).toReal from rfl,
      ENNReal.ofReal_toReal hE.ne]
  have hAll:=actualPropTwo_for_row M hM η hAC hE
  have hSel:=Caloric.Actual.actual_selection_literal hM η w₀ hθ hθ1 hγ hγ1 hE0 hAll hBase
  have hGauge:=Caloric.Actual.actual_selection_literal_gauge hM η w₀ hθ hθ1 hγ hγ1 hE0 hAll hBase
  rw [allClockLaw_eq_source]
  let C:=Caloric.Actual.renewalPhysicalCantor (Caloric.Actual.contractRho M)
  let B:=2*Caloric.Actual.sourceListK M
  have hC:IsClosed C:=(Caloric.Actual.renewalPhysicalCantor_compact
    (Caloric.Actual.sourceListRho_bounds hM').1.le (by
      have :=(Caloric.Actual.sourceListRho_bounds hM').2.1;norm_num at this;linarith)).isClosed
  have hB:0<B:=by unfold B;have:=Caloric.Actual.sourceListK_ge16 hM';omega
  filter_upwards [hSel,hGauge] with w hw hg
  have hΩ:=Caloric.Actual.renewalInfiniteDomain_open B 1 w hC
  have hD: IsClosed (infiniteTarget (parameterRho M) w):=by
    rw [infiniteTarget_eq_source M hM' w];exact hΩ.isClosed_compl
  have hHit : mixedHit η .future (infiniteTarget (parameterRho M) w) =
      η.bind (Caloric.Actual.actualPhysicalHitKernel hΩ) := by
    rw [infiniteTarget_eq_source M hM' w]
    change mixedHit η .future (Caloric.Actual.renewalInfiniteDomain B 1 w C)ᶜ = _
    rw [mixedHit_forward_eq η _ hΩ.isClosed_compl]
    have hk : ∀ {D E : Set (ST 1)} (h : D=E) (hd : IsOpen D) (he : IsOpen E),
        Caloric.Actual.actualPhysicalHitKernel hd = Caloric.Actual.actualPhysicalHitKernel he := by
      intro D E h hd he; subst E; rfl
    rw [hk (compl_compl _) _ hΩ]
  rw [hHit,gaugeMeasure_eq_source]
  refine ⟨hg,?_⟩
  dsimp only at hw
  rw [Caloric.Actual.actualSelectionLimitLaw_eq hB (by norm_num:0<(1:ℝ≥0)) hC w η] at hw
  exact hw

/- Genuine source-only independent entrance density and both directions. -/
private theorem entranceLaw_eq_source (C : Set (Space 1)) (hCn : C.Nonempty)
    (hLeft : ∀x∈C,x 0≤0) : entranceLaw C 0=Caloric.Actual.allPoleEntranceLaw C := by
  let W:=entranceWeight C
  let Z:=∫ y,W y
  have hW:∀x,0≤W x:=fun x=>mul_nonneg (Caloric.Actual.heatKernel_nonneg x 1)
    (le_min zero_le_one (sq_nonneg _))
  have hWm:Measurable W := by
    unfold W entranceWeight
    change Measurable (fun x:Space 1=>Caloric.Actual.heatKernel x 1*min 1 ((Metric.infDist x C)^2))
    exact ((Caloric.Actual.heatKernel_measurable.comp (measurable_id.prodMk measurable_const))).mul
      (measurable_const.min ((Metric.continuous_infDist_pt (s:=C)).measurable.pow_const 2))
  have hraw : (fun x=>ENNReal.ofReal (W x))=Caloric.Actual.allPoleEntranceRaw C:=rfl
  have hZfin:Caloric.Actual.allPoleEntranceZ C<(∞ : ℝ≥0∞):=
    (Caloric.Actual.allPoleEntranceZ_le_one C).trans_lt ENNReal.one_lt_top
  have hWi:Integrable W := by
    refine ⟨hWm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hW)).2 ?_⟩
    rw [hraw]
    exact hZfin
  have hZ : ENNReal.ofReal Z=Caloric.Actual.allPoleEntranceZ C:=by
    rw [show Z=∫ x,W x from rfl,ofReal_integral_eq_lintegral_ofReal hWi (ae_of_all _ hW),hraw]
    rfl
  have hZpos:0<Z:=ENNReal.ofReal_pos.mp (hZ.symm ▸ (by
    exact (by norm_num : (0:ℝ≥0∞)<ENNReal.ofReal (1/12:ℝ)).trans
      (Caloric.Actual.allPoleEntranceZ_lower hCn hLeft)))
  have hD : (fun x=>ENNReal.ofReal (W x/Z))=Caloric.Actual.allPoleEntranceWeight C := by
    funext x
    rw [div_eq_mul_inv,ENNReal.ofReal_mul (hW x),ENNReal.ofReal_inv_of_pos hZpos,hZ,mul_comm]
    rfl
  unfold entranceLaw Caloric.Actual.allPoleEntranceLaw
  change Measure.map (fun y:Space 1=>(y,(⟨0⟩:Time))) (volume.withDensity (fun x=>ENNReal.ofReal (W x/Z)))=_
  rw [hD]
  rfl
private theorem entranceLaw_eq_backward_source (C : Set (Space 1)) (hCn : C.Nonempty)
    (hLeft : ∀x∈C,x 0≤0) : entranceLaw C 7=Measure.map (Caloric.Actual.actualBlockReflect 7)
      (Caloric.Actual.allPoleEntranceLaw C) := by
  rw [←entranceLaw_eq_source C hCn hLeft]
  unfold entranceLaw
  dsimp only
  have hm : Measurable (fun y : Space 1 => (y,(⟨0⟩:Time))) := measurable_id.prodMk measurable_const
  rw [Measure.map_map (Caloric.Actual.actualBlockReflect_continuous 7).measurable hm]
  congr 1
  funext x
  simp [Function.comp_def,Caloric.Actual.actualBlockReflect,Caloric.Actual.timeValue,Caloric.Actual.timeMake]
  change (7:ℝ)=7-0
  ring
private theorem boundedBlock_eq_source (w : AllClocks) :
    boundedBlock (parameterRho 66) w=Caloric.Actual.sourceAllPoleBlock w := by
  unfold boundedBlock Caloric.Actual.sourceAllPoleBlock Caloric.Actual.actualSourceBlock
  rw [infiniteTarget_eq_source 66 (by norm_num) w]
  unfold Caloric.Actual.renewalInfiniteDomain Caloric.Actual.sourceAllPoleCantor Caloric.Actual.sourceAllPoleB
  rw [compl_compl]
  rfl
private theorem referenceBlockLaw_eq_source (w : AllClocks) (c : Orientation) :
    referenceBlockLaw (parameterRho 66) w c=Caloric.Actual.sourceAllPoleReference w (clock c) := by
  have hC: (physicalCantor (parameterRho 66)).Nonempty := by
    rw [physicalCantor_eq_source,parameterRho_eq]
    exact Caloric.Actual.renewalPhysicalCantor_nonempty _
  have hLeft:∀x∈physicalCantor (parameterRho 66),x 0≤0 := by
    rw [physicalCantor_eq_source,parameterRho_eq]
    exact fun x hx=>Caloric.Actual.renewalPhysicalCantor_nonpositive
      (Caloric.Actual.sourceListRho_bounds (by norm_num:19≤66)).1.le hx
  have hD:IsClosed (Caloric.Actual.sourceAllPoleBlock w):=
    (Caloric.Actual.sourceAllPoleBlock_compact w).isClosed
  unfold referenceBlockLaw
  rw [boundedBlock_eq_source]
  cases c with
  | future =>
    simp only [if_true]
    rw [mixedHit_forward_eq _ _ hD,entranceLaw_eq_source _ hC hLeft]
    rw [physicalCantor_eq_source,parameterRho_eq]
    rfl
  | past =>
    simp only [if_neg (by decide : Orientation.past ≠ Orientation.future)]
    rw [mixedHit_backward_eq _ _ hD,entranceLaw_eq_backward_source _ hC hLeft,
      physicalCantor_eq_source,parameterRho_eq]
    unfold clock Caloric.Actual.sourceAllPoleReference Caloric.Actual.actualBlockBackwardReference
    congr 1
    ext z S hS
    rw [Caloric.Actual.actualBackwardHitKernel_caloric,Caloric.Actual.actualBackwardHitKernel_caloric]
private theorem allpoleTheta_eq : clockTheta 66=Caloric.Actual.allPoleTheta := by
  norm_num [clockTheta,Caloric.Actual.allPoleTheta]
private theorem allpoleGamma_eq : clockGamma 66=Caloric.Actual.allPoleGamma := by
  norm_num [clockGamma,Caloric.Actual.allPoleGamma,Caloric.Actual.allPoleTheta,clockTheta]
theorem lemma_11 :
    let ρ := parameterRho 66
    let s := exponent 66 (clockTheta 66) (clockGamma 66)
    let A := logPower (clockTheta 66)
    ∃ w : AllClocks, ∀ c : Orientation, ∀ z∉boundedBlock ρ w,
      physicalExit c (boundedBlock ρ w)ᶜ z ≪ referenceBlockLaw ρ w c ∧
      referenceBlockLaw ρ w c ≪ gaugeMeasure s A := by
  dsimp only
  obtain ⟨w,hw⟩:=Caloric.Actual.actual_source_allpoles_block_gauge
  refine ⟨w,?_⟩
  intro c z hz
  rw [boundedBlock_eq_source] at hz
  have hD: IsClosed (Caloric.Actual.sourceAllPoleBlock w):=
    (Caloric.Actual.sourceAllPoleBlock_compact w).isClosed
  have H:=hw (clock c) z hz
  rw [boundedBlock_eq_source,exit_eq c hD.isOpen_compl,referenceBlockLaw_eq_source,
    gaugeMeasure_eq_source,allpoleTheta_eq,allpoleGamma_eq]
  exact H

theorem normalized_contact_remark (n : ℕ) (a : ℝ) (ha : 0<a) (F : ℝ×Space n→ℝ)
    (hF : ∀ r∈positiveValueSlope (n:=n) a,DifferentiableAt ℝ F r)
    (h0 : F (0,0)=0) (hCont : ContinuousWithinAt F (positiveValueSlope a) (0,0))
    (hDet : ∀ v : Ordinary n→ℝ, ContDiff ℝ 2 v → ∀ z : Ordinary n,
      (v z,spatialGrad v z)∈positiveValueSlope a → spatialHess v z=0 →
      LinearMap.det ((fderiv ℝ (alteredVertex a F v) z).toLinearMap)=1+timePartial v z/a) :
    ∀ r∈positiveValueSlope a, F r=(r.1-‖r.2‖^2/(2*a))/a := by
  apply Caloric.Actual.normalized_contact_time_shift_actual_unique ha F hF h0 hCont
  intro v hv z hz hH
  have hMap : alteredVertex a F v = Caloric.Actual.alteredContactMap a F v := by
    funext x
    simp only [alteredVertex,Caloric.Actual.alteredContactMap,grad_eq]
  simpa only [hMap,timePartial_phys_eq hv] using
    hDet v hv z hz (by rw [hessian_eq hv];exact hH)
private theorem tangential_eq_source {n : ℕ} (i : Fin (n+1)) (x : Space (n+1)) :
    tangential i x=Caloric.Actual.actualCoordinateDrop i x := rfl
private theorem halfDensity_eq_source {n : ℕ} {b : ℝ} (hb : 0<b) (u : ℝ) (y : Space n) :
    halfDensity b u y=Caloric.Actual.rayDensity b u*Caloric.Actual.heatKernel y u := by
  by_cases hU:0<u
  · unfold halfDensity
    rw [if_pos hU,Caloric.Actual.actual_halfspace_density_formula hb hU]
    push_cast <;> rfl
  · simp [halfDensity,Caloric.Actual.heatKernel,hU]
theorem halfspace_benchmark (n : ℕ) (i : Fin (n+1)) (b : ℝ) (hb : 0<b)
    (c : Orientation) (z : ST (n+1)) :
    let μ := physicalExit c {x | x.1 i < z.1 i+b} z
    μ univ=1 ∧ upperDim μ=(n:ℝ≥0∞)+2 ∧
    (∀ u>0, ∀ y:Space n, 0<halfDensity b u y) ∧
    ∀ H : ℝ×Space n→ℝ≥0∞, Measurable H →
      (∫⁻ w,H (elapsed c z w,tangential i w.1) ∂μ) =
        ∫⁻ u, ∫⁻ y,H (u,y)*ENNReal.ofReal (halfDensity b u (y-tangential i z.1)) ∂volume ∂volume := by
  let D:=Caloric.Actual.rayDomain i (z.1 i+b)
  have hD:=Caloric.Actual.rayDomain_open i (z.1 i+b)
  have hMu : physicalExit c {x | x.1 i < z.1 i+b} z =
      Caloric.Actual.caloricMeasure (Caloric.Actual.wienerMeasure (n+1)) (clock c) D z := exit_eq c hD z
  dsimp only
  rw [hMu]
  refine ⟨?_,?_,?_,?_⟩
  · have h0:=Caloric.Actual.actual_halfspace_caloric_mass_one i hb (clock c)
    unfold Caloric.Actual.caloricMeasure at h0 ⊢
    rw [Measure.map_apply (Caloric.Actual.exitPoint_measurable hD z) MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
    rw [Measure.map_apply (Caloric.Actual.exitPoint_measurable (Caloric.Actual.rayDomain_open i b) _) MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply_univ] at h0
    have hFin : Caloric.Actual.finiteExitSet (clock c) D z =
        Caloric.Actual.finiteExitSet (clock c) (Caloric.Actual.rayDomain i b) (Caloric.Actual.rayPole (n+1)) := by
      ext p
      change Caloric.Actual.exitTime (clock c) (Caloric.Actual.rayDomain i (z.1 i+b)) z p ≠ ⊤ ↔ _
      rw [Caloric.Actual.actual_halfspaceHeight_exitTime]
      rfl
    rw [hFin]
    exact h0
  · rw [upperDim_eq,Caloric.Actual.actual_halfspace_dimension_at_pole i hb (clock c) z,Nat.cast_add]
    norm_num
  · intro u hu y
    rw [halfDensity_eq_source hb]
    exact Caloric.Actual.actual_halfspace_density_strict_pos hb hu y
  · intro H hH
    rw [show (∫⁻w,H (elapsed c z w,tangential i w.1)∂Caloric.Actual.caloricMeasure (Caloric.Actual.wienerMeasure (n+1)) (clock c) D z)=
      ∫⁻w,H (Caloric.Actual.halfspaceReportAt i z w)∂Caloric.Actual.caloricMeasure (Caloric.Actual.wienerMeasure (n+1)) (clock c) D z from by
        let R := Caloric.Actual.exitPoint (clock c) D z
        let ν := (Caloric.Actual.wienerMeasure (n+1)).restrict (Caloric.Actual.finiteExitSet (clock c) D z)
        have hR : Measurable R := Caloric.Actual.exitPoint_measurable hD z
        have ht : Measurable (fun w : ST (n+1) => w.2.val) := Caloric.Actual.continuous_timeValue.measurable.comp measurable_snd
        have hT : Measurable (fun w : ST (n+1) => elapsed c z w) := by
          cases c
          · exact measurable_const.sub ht
          · exact ht.sub measurable_const
        have hS : Measurable (fun w:ST (n+1)=>tangential i w.1) := by
          simp_rw [tangential_eq_source]
          exact (Caloric.Actual.actualCoordinateDrop_continuous i).measurable.comp measurable_fst
        have hMeas: Measurable (fun w:ST (n+1)=>H (elapsed c z w,tangential i w.1)) := hH.comp (hT.prodMk hS)
        have hMeas2 : Measurable (fun w:ST (n+1)=>H (Caloric.Actual.halfspaceReportAt i z w)) := hH.comp (Caloric.Actual.halfspaceReportAt_measurable i z)
        change (∫⁻ w,H (elapsed c z w,tangential i w.1) ∂Measure.map R ν) =
          ∫⁻ w,H (Caloric.Actual.halfspaceReportAt i z w) ∂Measure.map R ν
        rw [lintegral_map hMeas hR,lintegral_map hMeas2 hR]
        apply lintegral_congr
        intro p
        congr 1
        unfold R Caloric.Actual.halfspaceReportAt Caloric.Actual.exitPoint
        cases c <;>
          simp [elapsed,tangential_eq_source,clock,Caloric.Actual.trajectory,Caloric.Actual.clockTime,
            abs_of_nonneg (show 0≤((Caloric.Actual.exitTime _ D z p).toNNReal:ℝ) from NNReal.coe_nonneg _)]
        all_goals
          have hm (t:ℝ) : (Caloric.Actual.timeMake t).val=t := Caloric.Actual.timeValue_make t
          rw [hm]
          have hzval : Caloric.Actual.timeValue z.2 = z.2.val := rfl
          rw [hzval]
          ring]
    rw [Caloric.Actual.actual_halfspace_density_at_pole_test i hb (clock c) z hH]
    simp_rw [halfDensity_eq_source hb,tangential_eq_source]

theorem parameter_exponents :
    2+1/4170 < exponent 43 (clockTheta 43) (clockGamma 43) ∧
    2+1/26000 < exponent 66 (clockTheta 66) (clockGamma 66) := by
  constructor
  · have H:=Caloric.fixedPole_excess
    norm_num [exponent,clockTheta,clockGamma,one_div] at H ⊢
    rw [neg_div] at H
    linarith only [H]
  · have H:=Caloric.regularDomain_excess
    norm_num [exponent,clockTheta,clockGamma,one_div] at H ⊢
    rw [neg_div] at H
    linarith only [H]

end PalomarQ22
