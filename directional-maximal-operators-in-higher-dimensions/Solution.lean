module

public import Mathlib
public import Directional.ActualFullPaper

/-! # Directional maximal operators in higher dimensions
Proofs for Hexagon 2612.07154v2 using the independent statement models.
Rank variables store depth plus one in the extended natural numbers. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ContDiff

namespace PalomarR112

/-- The Euclidean ambient space with Lebesgue measure. -/
abbrev Vec (D : ℕ) := EuclideanSpace ℝ (Fin D)

/-- Real linear observations. -/
abbrev Form (D : ℕ) := Vec D →ₗ[ℝ] ℝ

variable {D m n : ℕ}

/-- A set of representatives on the unit sphere. -/
def UnitSet (S : Set (Vec D)) : Prop := ∀ u ∈ S, ‖u‖ = 1

/-- All nonzero vectors parallel to an allowed axis, with both orientations. -/
def parallelSet (S : Set (Vec D)) : Set (Vec D) :=
  {v | v ≠ 0 ∧ ∃ u ∈ S, ∃ a : ℝ, a • u = v}

/-- Each geometric axis is represented by its two unit vectors. -/
def CountableAxes (S : Set (Vec D)) : Prop :=
  {v ∈ parallelSet S | ‖v‖ = 1}.Countable

/-- A solid circular cylinder with a unit axis and a radius at most its length. -/
structure Tube (D : ℕ) where
  center : Vec D
  axis : Vec D
  length : ℝ
  radius : ℝ
  unit : ‖axis‖ = 1
  pos : 0 < radius
  thin : radius ≤ length

/-- Axial expansion by A about the midpoint, keeping the closed transverse disk. -/
def body (A : ℝ) (P : Tube D) : Set (Vec D) :=
  {x | ∃ t : ℝ, |t| ≤ A * P.length / 2 ∧
    ∃ v : Vec D, ⟪v, P.axis⟫_ℝ = 0 ∧ ‖v‖ ≤ P.radius ∧ x = P.center + t • P.axis + v}

/-- The union after a simultaneous axial expansion. -/
def tubes (F : Set (Tube D)) (A : ℝ) : Set (Vec D) := ⋃ P ∈ F, body A P

/-- The extended volume ratio allows an infinite numerator. -/
def gain (F : Set (Tube D)) (A : ℝ) : ℝ≥0∞ := volume (tubes F A) / volume (tubes F 1)

/-- The scale and measurability conditions of (1.2) for one family. -/
def Configuration (S : Set (Vec D)) (A δ : ℝ) (F : Set (Tube D)) : Prop :=
  (∀ P ∈ F, P.axis ∈ parallelSet S ∧ 1 ≤ P.length ∧ P.radius ≤ δ) ∧
  NullMeasurableSet (tubes F 1) volume ∧ NullMeasurableSet (tubes F A) volume ∧
  0 < volume (tubes F 1) ∧ volume (tubes F 1) < ⊤

/-- Existence of a finite family with the indicated lower bound for the ratio. -/
def Realizes (S : Set (Vec D)) (A δ b : ℝ) : Prop :=
  ∃ F : Set (Tube D), F.Finite ∧ Configuration S A δ F ∧ ENNReal.ofReal b ≤ gain F A

/-- Kakeya-type sets, optionally requiring finite witnesses at each stage. -/
def Kakeya (S : Set (Vec D)) (finiteOnly : Bool := false) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∃ δ : ℕ → ℝ, (∀ j, 0 < δ j) ∧ Antitone δ ∧
    Tendsto δ atTop (𝓝 0) ∧ ∃ F : ℕ → Set (Tube D),
    (∀ j, Configuration S A (δ j) (F j) ∧ (finiteOnly = true → (F j).Finite)) ∧
    Tendsto (fun j => gain (F j) A) atTop (𝓝 ⊤)

/-- Maximal centered averages over line segments in all allowed axes. -/
def lineMax (S : Set (Vec D)) (g : Vec D → ℝ≥0∞) (x : Vec D) : ℝ≥0∞ :=
  ⨆ u ∈ S, ⨆ (_ : u ≠ 0), ⨆ t : ℝ, ⨆ (_ : 0 < t),
    (∫⁻ s in Icc (-t) t, g (x + s • u)) / ENNReal.ofReal (2 * t)

/-- Uncentered averages over all allowed cylinders containing the test point. -/
def tubeMax (S : Set (Vec D)) (g : Vec D → ℝ≥0∞) (x : Vec D) : ℝ≥0∞ :=
  ⨆ P : Tube D, ⨆ (_ : P.axis ∈ parallelSet S), ⨆ (_ : x ∈ body 1 P),
    (∫⁻ y in body 1 P, g y) / volume (body 1 P)

/-- Centered ball maximal operator. -/
def ballMax (g : Vec D → ℝ≥0∞) (x : Vec D) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ (_ : 0 < r), (∫⁻ y in Metric.ball x r, g y) / volume (Metric.ball x r)

/-- The two operators in (1.1). -/
inductive Kind where
  | line
  | tube

/-- Apply the selected positive maximal operator. -/
def maximal (t : Kind) (S : Set (Vec D)) (g : Vec D → ℝ≥0∞) : Vec D → ℝ≥0∞ :=
  match t with
  | .line => lineMax S g
  | .tube => tubeMax S g

/-- Uniform restricted weak type on all finite subfamilies, including the case p = 1. -/
def Restricted (t : Kind) (S : Set (Vec D)) (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ U ⊆ S, U.Finite → ∀ E : Set (Vec D),
    NullMeasurableSet E volume → 0 < volume E → volume E < ⊤ → ∀ α : ℝ, 0 < α →
    volume {x | ENNReal.ofReal α < maximal t U (E.indicator (fun _ => 1)) x} ≤
      ENNReal.ofReal ((C / α) ^ p) * volume E

/-- A strong estimate for the actual pointwise operator on a specified family. -/
def StrongAt (t : Kind) (S : Set (Vec D)) (p C : ℝ) : Prop :=
  ∀ f : Vec D → ℂ, MemLp f (ENNReal.ofReal p) volume →
    eLpNorm (maximal t S (fun x => ‖f x‖ₑ)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume

/-- The finite-subfamily convention of the introduction. -/
def Strong (t : Kind) (S : Set (Vec D)) (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ U ⊆ S, U.Finite → StrongAt t U p C

/-- Condition (3) of the 2014 proposed equivalence. -/
def BothUnbounded (S : Set (Vec D)) : Prop := ∀ p : ℝ, 1 < p → ∀ t, ¬ Strong t S p

/-- Simultaneous estimate (1.8) for the full family and each finite subset. -/
def SumEstimate (S : Set (Vec D)) (p C : ℝ) : Prop :=
  ∀ U ⊆ S, (U = S ∨ U.Finite) → ∀ f : Vec D → ℂ, MemLp f (ENNReal.ofReal p) volume →
    eLpNorm (lineMax U (fun x => ‖f x‖ₑ)) (ENNReal.ofReal p) volume +
      eLpNorm (tubeMax U (fun x => ‖f x‖ₑ)) (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume

/-- Binary words of length n. -/
abbrev Word (n : ℕ) := Fin n → Fin 2

/-- The prefix preceding the digit in position i. -/
def wordPrefix (s : Word n) (i : Fin n) : List (Fin 2) := (List.ofFn s).take i.val

/-- Definition 1.1 with a specified leaf map and a common denominator. -/
def Tree (η : ℝ) (S : Set (Vec D)) (h : Form D) (u : Word n → Vec D) : Prop :=
  (∀ s, u s ∈ S ∧ h (u s) ≠ 0) ∧
    ∃ l : List (Fin 2) → Form D, ∀ s : Word n, ∀ i : Fin n,
      |l (wordPrefix s i) (u s) / h (u s) - ((s i).val : ℝ)| ≤ η

/-- Weight equals depth plus one, with zero for the empty supremum. -/
def weight (η : ℝ) (S : Set (Vec D)) (h : Form D) : ℕ∞ :=
  ⨆ j : ℕ, ⨆ u : Word j → Vec D, ⨆ (_ : Tree η S h u), ((j + 1 : ℕ) : ℕ∞)

/-- Adaptive rank plus one, taking the supremum over all common denominators. -/
def rankW (η : ℝ) (S : Set (Vec D)) : ℕ∞ := ⨆ h : Form D, weight η S h

/-- A scalar tree allows a separate affine rescaling at each proper prefix. -/
def ScalarTree (η : ℝ) (U : Set ℝ) (u : Word n → ℝ) : Prop :=
  (∀ s, u s ∈ U) ∧ ∃ a b : List (Fin 2) → ℝ, ∀ s : Word n, ∀ i : Fin n,
    |a (wordPrefix s i) * u s + b (wordPrefix s i) - ((s i).val : ℝ)| ≤ η

/-- Scalar depth plus one. -/
def scalarW (η : ℝ) (U : Set ℝ) : ℕ∞ :=
  ⨆ j : ℕ, ⨆ u : Word j → ℝ, ⨆ (_ : ScalarTree η U u), ((j + 1 : ℕ) : ℕ∞)

/-- Quotient values, deleting every zero of the denominator. -/
def ratios (S : Set (Vec D)) (L H : Form D) : Set ℝ :=
  {t | ∃ u ∈ S, H u ≠ 0 ∧ t = L u / H u}

/-- Fixed-observation rank plus one. -/
def fixedW (η : ℝ) (S : Set (Vec D)) : ℕ∞ :=
  ⨆ L : Form D, ⨆ H : Form D, scalarW η (ratios S L H)

/-- Integer depth sufficient for n refined levels when each band uses B parts. -/
def height (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => B * (height B j + 1)

/-- A cover by at most K subsets. Empty parts are allowed. -/
def Pieces {α : Type*} (K : ℕ) (S : Set α) (P : Set α → Prop) : Prop :=
  ∃ U : Fin K → Set α, (∀ i, U i ⊆ S ∧ P (U i)) ∧ ∀ x ∈ S, ∃ i, x ∈ U i

/-- Definition 2.1. Both endpoints of every open gap are division points, including
the limit of the controlling sequence. Points on the division set are retained. -/
def Lac (lam : ℝ) : ℕ → Set ℝ → Prop
  | 0, U => U.Subsingleton
  | q + 1, U =>
    ∃ a : ℝ, ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 a) ∧
      (∀ j, |b (j + 1) - a| ≤ lam * |b j - a|) ∧
      let P := insert a (Set.range b)
      (∃ l ∈ P, ∃ r ∈ P, l < r ∧ U ⊆ Ioo l r) ∧
      ∀ l ∈ P, ∀ r ∈ P, l < r → Disjoint (Ioo l r) P → Lac lam q (U ∩ Ioo l r)

/-- Uniform annular order with one common upper bound for all branching numbers
and for the terminal cardinalities. -/
def Ann (K : ℕ) : ℕ → Set ℝ → Prop
  | 0, U => ∃ F : Finset ℝ, F.card ≤ K ∧ U ⊆ ↑F
  | q + 1, U => Pieces K U fun V => ∃ a : ℝ, ∀ j : ℤ,
      Ann K q {t ∈ V | (2 : ℝ) ^ j ≤ |t - a| ∧ |t - a| < 2 ^ (j + 1)}

/-- Complete-gap covers for bounded subsets of all quotient observations. -/
def RatioCover (S : Set (Vec D)) (q K : ℕ) (lam : ℝ) : Prop :=
  ∀ L H : Form D, ∀ U ⊆ ratios S L H, Bornology.IsBounded U → Pieces K U (Lac lam q)

/-- Unit-distance section of the positive cone with normal ν. -/
def sectionSet (S : Set (Vec D)) (ν : Vec D) : Set (Vec D) :=
  {x | ⟪ν, x⟫_ℝ = 1 ∧ ∃ u ∈ S, ∃ a : ℝ, 0 < a ∧ x = a • u}

/-- Complete-gap covers of section coordinates, uniform in every choice of chart. -/
def SectionAt (S : Set (Vec D)) (q K : ℕ) (lam : ℝ) : Prop :=
  ∀ ν e x₀ : Vec D, ‖ν‖ = 1 → ‖e‖ = 1 → ⟪e, ν⟫_ℝ = 0 → ⟪ν, x₀⟫_ℝ = 1 →
    ∀ U ⊆ sectionSet S ν, IsCompact (closure U) →
      Pieces K ((fun x => ⟪e, x - x₀⟫_ℝ) '' U) (Lac lam q)

/-- Existence of a single triple of cover parameters before any section is selected. -/
def SectionCover (S : Set (Vec D)) : Prop :=
  ∃ q K : ℕ, ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ SectionAt S q K lam


/-- A leaf assignment with a common eligibility condition and one test per binary prefix. -/
def r112Paths {X L : Type} (ok : X → Prop) (test : L → X → ℝ → Prop)
    (n : ℕ) (S : Set X) : Prop :=
  ∃ u : Word n → X, (∀ s, u s ∈ S ∧ ok (u s)) ∧
    ∃ l : List (Fin 2) → L, ∀ s : Word n, ∀ i : Fin n,
      test (l (wordPrefix s i)) (u s) ((s i).val : ℝ)

/-- Removing the initial digit removes the first entry of every nonempty prefix. -/
lemma r112Prefix (a : Fin 2) (s : Word n) (i : Fin n) :
    wordPrefix (Fin.cons a s) i.succ = a :: wordPrefix s i := by
  simp [wordPrefix, List.ofFn_cons]

/-- A binary tree of positive depth consists of a root test and two trees
with the respective restrictions of that test on their leaves. -/
lemma r112PathsSucc {X L : Type} (ok : X → Prop) (test : L → X → ℝ → Prop)
    (n : ℕ) (S : Set X) :
    r112Paths ok test (n+1) S ↔ ∃ a : L,
      r112Paths ok test n {x | x ∈ S ∧ ok x ∧ test a x 0} ∧
      r112Paths ok test n {x | x ∈ S ∧ ok x ∧ test a x 1} := by
  constructor
  · rintro ⟨u,hu,l,hl⟩
    have child (b : Fin 2) :
        r112Paths ok test n {x | x ∈ S ∧ ok x ∧ test (l []) x (b.val : ℝ)} := by
      refine ⟨fun s => u (Fin.cons b s),?_,fun t => l (b :: t),?_⟩
      · intro s
        have h := hu (Fin.cons b s)
        refine ⟨⟨h.1,h.2,?_⟩,h.2⟩
        simpa [wordPrefix] using hl (Fin.cons b s) 0
      · intro s i
        simpa only [r112Prefix,Fin.cons_succ] using hl (Fin.cons b s) i.succ
    exact ⟨l [],by simpa using child 0,by simpa using child 1⟩
  · rintro ⟨a,h₀,h₁⟩
    have child (b : Fin 2) :
        r112Paths ok test n {x | x ∈ S ∧ ok x ∧ test a x (b.val : ℝ)} := by
      fin_cases b
      · simpa using h₀
      · simpa using h₁
    unfold r112Paths at child
    choose u hu l hl using child
    let v : Word (n+1) → X := fun s => u (s 0) (Fin.tail s)
    let f : List (Fin 2) → L := fun t => match t with
      | [] => a
      | b :: w => l b w
    refine ⟨v,?_,f,?_⟩
    · intro s
      exact ⟨(hu (s 0) (Fin.tail s)).1.1,(hu (s 0) (Fin.tail s)).2⟩
    · intro s i
      rw [← Fin.cons_self_tail s]
      cases i using Fin.cases with
      | zero =>
        simpa only [v,Fin.cons_zero,Fin.tail_cons,wordPrefix,Fin.val_zero,List.take_zero,f]
          using (hu (s 0) (Fin.tail s)).1.2.2
      | succ j =>
        simpa only [r112Prefix,v,Fin.cons_zero,Fin.tail_cons,Fin.cons_succ,f]
          using hl (s 0) (Fin.tail s) j

/-- The zero-depth condition requires exactly one eligible leaf. -/
lemma r112PathsZero {X L : Type} [Inhabited L] (ok : X → Prop) (test : L → X → ℝ → Prop)
    (S : Set X) : r112Paths ok test 0 S ↔ ∃ x ∈ S, ok x := by
  constructor
  · rintro ⟨u,h,_⟩
    exact ⟨u Fin.elim0,h Fin.elim0⟩
  · rintro ⟨x,hx,ho⟩
    exact ⟨fun _ => x,fun _ => ⟨hx,ho⟩,fun _ => default,fun _ i => Fin.elim0 i⟩

/-- The common-denominator recursive tree and the prefix formulation have
the same witnesses at every depth, including depth zero. -/
lemma r112TreeIff (η : ℝ) (S : Set (Vec D)) (h : Form D) (n : ℕ) :
    (∃ u : Word n → Vec D, Tree η S h u) ↔ Directional.HasTree h η n S := by
  let ok := fun x => h x ≠ 0
  let test := fun (l : Form D) x (i : ℝ) => |l x / h x - i| ≤ η
  change r112Paths ok test n S ↔ _
  induction n generalizing S with
  | zero => exact r112PathsZero ok test S
  | succ n ih =>
    rw [r112PathsSucc,Directional.HasTree]
    exact exists_congr fun l => and_congr (ih _) (ih _)

/-- Scalar affine tests at prefixes are equivalent to the recursive scalar bands. -/
lemma r112ScalarTreeIff (η : ℝ) (U : Set ℝ) (n : ℕ) :
    (∃ u : Word n → ℝ, ScalarTree η U u) ↔ Directional.ScalarTree η n U := by
  let ok := fun _ : ℝ => True
  let test := fun (l : ℝ × ℝ) (x i : ℝ) => |l.1 * x + l.2 - i| ≤ η
  have he : (∃ u : Word n → ℝ, ScalarTree η U u) ↔ r112Paths ok test n U := by
    constructor
    · rintro ⟨u,hu,a,b,h⟩
      exact ⟨u,fun s => ⟨hu s,trivial⟩,fun t => (a t,b t),h⟩
    · rintro ⟨u,hu,l,h⟩
      exact ⟨u,fun s => (hu s).1,fun t => (l t).1,fun t => (l t).2,h⟩
  apply he.trans
  clear he
  induction n generalizing U with
  | zero =>
    rw [r112PathsZero,Directional.ScalarTree]
    exact ⟨fun ⟨x,hx,_⟩ => ⟨x,hx⟩,fun ⟨x,hx⟩ => ⟨x,hx,trivial⟩⟩
  | succ n ih =>
    rw [r112PathsSucc,Directional.ScalarTree]
    have hband (a b i : ℝ) : {x | x ∈ U ∧ ok x ∧ test (a,b) x i} =
        Directional.scalarBand a b η i U := by
      ext x
      simp [ok,test,Directional.scalarBand]
    constructor
    · rintro ⟨⟨a,b⟩,h₀,h₁⟩
      rw [hband] at h₀ h₁
      exact ⟨a,b,(ih _).mp h₀,(ih _).mp h₁⟩
    · rintro ⟨a,b,h₀,h₁⟩
      refine ⟨(a,b),?_⟩
      rw [hband,hband]
      exact ⟨(ih _).mpr h₀,(ih _).mpr h₁⟩

/-- The extended weights agree even when no denominator is eligible or
arbitrarily deep trees occur. -/
lemma r112WeightEq (η : ℝ) (S : Set (Vec D)) (h : Form D) :
    weight η S h = Directional.treeWeight h η S := by
  classical
  apply le_antisymm
  · unfold weight
    refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => ?_
    exact Directional.depth_le_weight ((r112TreeIff η S h n).mp ⟨u,hu⟩)
  · unfold Directional.treeWeight
    refine iSup_le fun n => ?_
    split_ifs with ht
    · obtain ⟨u,hu⟩ := (r112TreeIff η S h n).mpr ht
      unfold weight
      exact le_iSup_of_le n (le_iSup_of_le u (le_iSup_of_le hu le_rfl))
    · exact zero_le

/-- The affine scalar depth uses exactly the same extended-natural convention
as the weight of the projective lift. -/
lemma r112ScalarWeightEq (η : ℝ) (U : Set ℝ) :
    scalarW η U = Directional.scalarWeight η U := by
  classical
  apply le_antisymm
  · unfold scalarW
    refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => ?_
    exact Directional.depth_le_weight ((Directional.scalarTree_iff_projective η n U).mp
      ((r112ScalarTreeIff η U n).mp ⟨u,hu⟩))
  · unfold Directional.scalarWeight Directional.treeWeight
    refine iSup_le fun n => ?_
    split_ifs with ht
    · obtain ⟨u,hu⟩ := (r112ScalarTreeIff η U n).mpr
        ((Directional.scalarTree_iff_projective η n U).mpr ht)
      unfold scalarW
      exact le_iSup_of_le n (le_iSup_of_le u (le_iSup_of_le hu le_rfl))
    · exact zero_le

/-- Taking the supremum over all denominators preserves the weight identity. -/
lemma r112RankEq (η : ℝ) (S : Set (Vec D)) :
    rankW η S = Directional.adaptiveWeight η S := by
  unfold rankW Directional.adaptiveWeight
  exact iSup_congr (fun h => r112WeightEq η S h)

/-- The numerical recursion for the precision threshold is unchanged. -/
lemma r112HeightEq (B n : ℕ) : height B n = Directional.preciseDepth B n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [height,Directional.preciseDepth,ih]

/-- Both formulations of real boundedness give the same absolute value bound. -/
lemma geoBoundedIff {U : Set ℝ} : Bornology.IsBounded U ↔ Directional.BoundedReal U := by
  simp only [isBounded_iff_forall_norm_le, Real.norm_eq_abs, Directional.BoundedReal]

/-- Restrict superfluous covering pieces to the input set at each level. -/
lemma geoAnnIff {K q : ℕ} {U : Set ℝ} : Ann K q U ↔ Directional.AnnOrder q K U := by
  classical
  induction q generalizing U with
  | zero =>
    rw [Ann, Directional.AnnOrder]
    constructor
    · rintro ⟨F, hF, hU⟩
      refine (encard_le_encard hU).trans ?_
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact ENat.coe_le_coe.mpr hF
    · intro h
      have hf : U.Finite := (encard_le_coe_iff_finite_ncard_le.mp h).1
      rw [hf.encard_eq_coe_toFinset_card] at h
      exact ⟨hf.toFinset, ENat.coe_le_coe.mp h, by simp⟩
  | succ q ih =>
    rw [Ann, Directional.AnnOrder]
    constructor
    · rintro ⟨P, hP, hU⟩
      choose a ha using fun i => (hP i).2
      exact ⟨P, a, fun x hx => mem_iUnion.mpr (hU x hx), fun i j => (ih (U := _)).mp (ha i j)⟩
    · rintro ⟨P, a, hU, hP⟩
      refine ⟨fun i => P i ∩ U, fun i => ⟨inter_subset_right, a i, fun j => ?_⟩, ?_⟩
      · apply (ih (U := _)).mpr
        exact Directional.annOrder_monoSet (hP i j) (fun _ hx => ⟨hx.1.1, hx.2⟩)
      · intro x hx
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hU hx)
        exact ⟨i, hi, hx⟩

/-- Empty pieces have a nondegenerate enclosing interval at every positive order. -/
lemma geoLacEmpty {lam : ℝ} (hlam : 0 < lam) (q : ℕ) : Lac lam q ∅ := by
  induction q with
  | zero => exact Set.subsingleton_empty
  | succ q ih =>
    let b : ℕ → ℝ := fun j => if j = 0 then 1 else 0
    have hb : Tendsto b atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
      simp [b, show j ≠ 0 by omega]
    rw [Lac]
    refine ⟨0, b, hb, ?_, ⟨0, Set.mem_insert _ _, 1,
      Set.mem_insert_of_mem _ ⟨0, rfl⟩, zero_lt_one, empty_subset _⟩, ?_⟩
    · intro j
      rw [show b (j + 1) = 0 by simp [b], sub_zero, abs_zero]
      exact mul_nonneg hlam.le (abs_nonneg _)
    · intro l hl r hr hlr hd
      simpa only [empty_inter] using ih

/-- Compactness of the division set identifies interval gaps with the connected
components based at individual nondivision points. -/
lemma geoLacIff {lam : ℝ} (hlam : 0 < lam) {q : ℕ} {U : Set ℝ} :
    Lac lam q U ↔ Directional.LiteralGapClass lam q U := by
  induction q generalizing U with
  | zero => rfl
  | succ q ih =>
    constructor
    · rintro ⟨a, v, hv, hd, ⟨l, hl, r, hr, hlr, hU⟩, hgap⟩
      let P := Directional.divisionSet a v
      have hP : IsCompact P := hv.isCompact_insert_range
      obtain ⟨L, hL⟩ := hP.exists_isLeast ⟨l, hl⟩
      obtain ⟨R, hR⟩ := hP.exists_isGreatest ⟨r, hr⟩
      refine ⟨a, v, L, R, hv, hd, hL.1, hR.1, fun z hz => ⟨hL.2 hz, hR.2 hz⟩,
        fun x hx => ⟨lt_of_le_of_lt (hL.2 hl) (hU hx).1, lt_of_lt_of_le (hU hx).2 (hR.2 hr)⟩, ?_⟩
      intro x hx hxP
      obtain ⟨u, hu⟩ := (hP.inter_right (isClosed_Iic (a := x))).exists_isGreatest
        ⟨l, hl, (hU hx).1.le⟩
      obtain ⟨w, hw⟩ := (hP.inter_right (isClosed_Ici (a := x))).exists_isLeast
        ⟨r, hr, (hU hx).2.le⟩
      have hux : u < x := lt_of_le_of_ne hu.1.2 (fun he => hxP (he ▸ hu.1.1))
      have hxw : x < w := lt_of_le_of_ne hw.1.2 (fun he => hxP (he.symm ▸ hw.1.1))
      have hdis : Disjoint (Ioo u w) P := by
        apply Set.disjoint_left.mpr
        intro z hz hzp
        rcases le_total z x with h | h
        · exact hz.1.not_ge (hu.2 ⟨hzp, h⟩)
        · exact hz.2.not_ge (hw.2 ⟨hzp, h⟩)
      apply Directional.literalGap_mono ((ih (U := _)).mp (hgap u hu.1.1 w hw.1.1 (hux.trans hxw) hdis))
      intro y hy
      have hn : ∀ ⦃t : ℝ⦄, t ∈ Icc (min x y) (max x y) → t ∈ P → False :=
        Set.disjoint_left.mp hy.2
      refine ⟨hy.1, ?_, ?_⟩
      · exact lt_of_not_ge (fun h => hn (show u ∈ Icc (min x y) (max x y) from
          ⟨(min_le_right _ _).trans h, hux.le.trans (le_max_left _ _)⟩) hu.1.1)
      · exact lt_of_not_ge (fun h => hn (show w ∈ Icc (min x y) (max x y) from
          ⟨(min_le_left _ _).trans hxw.le, h.trans (le_max_right _ _)⟩) hw.1.1)
    · intro h
      by_cases hne : U.Nonempty
      · obtain ⟨x, hx⟩ := hne
        obtain ⟨a, v, l, r, hv, hd, hl, hr, _, hU, hgap⟩ := h
        refine ⟨a, v, hv, hd, ⟨l, hl, r, hr, (hU hx).1.trans (hU hx).2, hU⟩, ?_⟩
        intro u hu w hw huw hdis
        by_cases hn : (U ∩ Ioo u w).Nonempty
        · obtain ⟨y, hy, hyI⟩ := hn
          apply (ih (U := _)).mpr
          apply Directional.literalGap_mono (hgap y hy (Set.disjoint_left.mp hdis hyI))
          intro z hz
          refine ⟨hz.1, Set.disjoint_left.mpr ?_⟩
          intro t ht
          exact Set.disjoint_left.mp hdis
            ⟨(lt_min hyI.1 hz.2.1).trans_le ht.1, ht.2.trans_lt (max_lt hyI.2 hz.2.2)⟩
        · rw [Set.not_nonempty_iff_eq_empty.mp hn]
          exact geoLacEmpty hlam q
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        exact geoLacEmpty hlam (q + 1)

/-- Restriction to the covered set preserves the number of complete-gap classes. -/
lemma geoCoverIff {lam : ℝ} (hlam : 0 < lam) {K q : ℕ} {U : Set ℝ} :
    Pieces K U (Lac lam q) ↔ Directional.LiteralGapCover lam q K U := by
  constructor
  · rintro ⟨P, hP, hU⟩
    exact ⟨P, fun i => (geoLacIff hlam).mp (hP i).2, fun x hx => mem_iUnion.mpr (hU x hx)⟩
  · rintro ⟨P, hP, hU⟩
    refine ⟨fun i => P i ∩ U, fun i => ⟨inter_subset_right,
      (geoLacIff hlam).mpr (Directional.literalGap_mono (hP i) inter_subset_left)⟩, ?_⟩
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hU hx)
    exact ⟨i, hi, hx⟩

/-- The nonzero vectors in the line supremum are exactly the allowed representatives. -/
lemma main112_lineMax (S : Set (Vec D)) (hS : 0 ∉ S) :
    lineMax S = Directional.lineMax S := by
  funext f x
  apply le_antisymm
  · refine iSup_le fun u => iSup_le fun hu => iSup_le fun _ =>
      iSup_le fun t => iSup_le fun ht => ?_
    rw [ENNReal.div_eq_inv_mul]
    exact Directional.lineAverage_le S f x hu ht
  · refine iSup_le fun u => iSup_le fun t => ?_
    have hu : u.val ≠ 0 := fun he => hS (he ▸ u.property)
    unfold lineMax
    refine le_iSup_of_le u.val (le_iSup_of_le u.property (le_iSup_of_le hu
      (le_iSup_of_le t.val (le_iSup_of_le t.property ?_))))
    rw [ENNReal.div_eq_inv_mul] <;> exact le_rfl

/-- The existential disk description is the orthogonal decomposition along a unit axis. -/
lemma main112_body (P : Tube D) (A : ℝ) :
    body A P = {x | |⟪P.axis, x - P.center⟫_ℝ| ≤ A * P.length / 2 ∧
      ‖x - P.center - ⟪P.axis, x - P.center⟫_ℝ • P.axis‖ ≤ P.radius} := by
  have hu : ⟪P.axis, P.axis⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, P.unit, one_pow]
  ext x
  constructor
  · rintro ⟨t, ht, v, hv, hv', rfl⟩
    have he : P.center + t • P.axis + v - P.center = t • P.axis + v := by abel
    have ho : ⟪P.axis, v⟫_ℝ = 0 := (real_inner_comm _ _).trans hv
    simp only [Set.mem_setOf_eq, he, inner_add_right, real_inner_smul_right,
      hu, ho, mul_one, add_zero, add_sub_cancel_left]
    exact ⟨ht, hv'⟩
  · rintro ⟨ht, hv⟩
    refine ⟨⟪P.axis, x - P.center⟫_ℝ, ht,
      x - P.center - ⟪P.axis, x - P.center⟫_ℝ • P.axis, ?_, hv, by abel⟩
    rw [real_inner_comm, inner_sub_right, real_inner_smul_right, hu, mul_one, sub_self]

/-- Encode a cylinder by its displacement vector. -/
def main112_encode (P : Tube D) : Directional.ActualTube (Vec D) :=
  ⟨P.center, P.length • P.axis, P.radius⟩

/-- The displacement length is the full axial length. -/
lemma main112_length (P : Tube D) : ‖(main112_encode P).displacement‖ = P.length := by
  change ‖P.length • P.axis‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (P.pos.trans_le P.thin), P.unit, mul_one]

/-- Every encoded cylinder is proper, including the radius-equals-length endpoint. -/
lemma main112_proper (P : Tube D) : Directional.tubeProper (main112_encode P) := by
  unfold Directional.tubeProper
  rw [main112_length]
  exact ⟨P.pos.trans_le P.thin, P.pos, P.thin⟩

/-- Encoding preserves every axial dilation with the same closed boundary. -/
lemma main112_encode_body (P : Tube D) (A : ℝ) :
    (main112_encode P).set A = body A P := by
  have hp := P.pos.trans_le P.thin
  have hv := norm_pos_iff.mp (main112_proper P).1
  have he : Directional.tubeUnitAxis (main112_encode P).displacement = P.axis := by
    rw [Directional.tubeUnitAxis, main112_length]
    change P.length⁻¹ • (P.length • P.axis) = P.axis
    rw [inv_smul_smul₀ hp.ne']
  rw [Directional.ActualTube.set, Directional.circularTube_unit_equiv hv,
    he, main112_length, main112_body] <;> rfl

/-- Parallelism of the given unit axis yields an allowed displacement. -/
lemma main112_encode_allowed {S : Set (Vec D)} {P : Tube D} (ha : P.axis ∈ parallelSet S) :
    Directional.axisAllowed S (main112_encode P).displacement := by
  obtain ⟨hv, u, hu, a, he⟩ := ha
  have hne : a ≠ 0 := by
    rintro rfl
    exact hv (he.symm.trans (zero_smul _ _))
  refine ⟨u, hu, P.length * a, mul_ne_zero (P.pos.trans_le P.thin).ne' hne, ?_⟩
  change P.length • P.axis = _
  rw [mul_smul, he]

/-- Recover the independent cylinder data from a proper displacement cylinder. -/
def main112_decode (P : Directional.ActualTube (Vec D)) (h : Directional.tubeProper P) : Tube D :=
  ⟨P.center, Directional.tubeUnitAxis P.displacement, ‖P.displacement‖, P.radius,
    Directional.tubeUnitAxis_norm (norm_pos_iff.mp h.1), h.2.1, h.2.2⟩

/-- Decoding preserves all dilations simultaneously. -/
lemma main112_decode_body (P : Directional.ActualTube (Vec D)) (h : Directional.tubeProper P)
    (A : ℝ) : body A (main112_decode P h) = P.set A := by
  rw [main112_body, Directional.ActualTube.set,
    Directional.circularTube_unit_equiv (norm_pos_iff.mp h.1)] <;> rfl

/-- A nonzero allowed displacement gives an allowed normalized axis. -/
lemma main112_decode_allowed {S : Set (Vec D)} {P : Directional.ActualTube (Vec D)}
    (h : Directional.tubeProper P) (ha : Directional.axisAllowed S P.displacement) :
    (main112_decode P h).axis ∈ parallelSet S := by
  obtain ⟨u, hu, a, _, he⟩ := ha
  refine ⟨norm_ne_zero_iff.mp (by rw [(main112_decode P h).unit]; exact one_ne_zero),
    u, hu, ‖P.displacement‖⁻¹ * a, ?_⟩
  rw [mul_smul, ← he] <;> rfl

/-- Both descriptions have identical suprema, for every nonnegative integrand. -/
lemma main112_tubeMax (S : Set (Vec D)) :
    tubeMax S = Directional.tubeMax volume S := by
  funext f x
  apply le_antisymm
  · refine iSup_le fun P => iSup_le fun ha => iSup_le fun hx => ?_
    unfold Directional.tubeMax
    refine le_iSup_of_le ⟨main112_encode P, main112_proper P, main112_encode_allowed ha,
      by rw [main112_encode_body]; exact hx⟩ ?_
    change _ ≤ Directional.tubeAverage volume f (main112_encode P)
    rw [Directional.tubeAverage, main112_encode_body, ENNReal.div_eq_inv_mul]
  · refine iSup_le fun Q => ?_
    obtain ⟨P, hp, ha, hx⟩ := Q
    have hm : x ∈ body 1 (main112_decode P hp) := by rw [main112_decode_body]; exact hx
    unfold tubeMax
    refine le_iSup_of_le (main112_decode P hp) (le_iSup_of_le (main112_decode_allowed hp ha)
      (le_iSup_of_le hm ?_))
    change Directional.tubeAverage volume f P ≤ _
    rw [Directional.tubeAverage, main112_decode_body, ENNReal.div_eq_inv_mul]

/-- Finite physical families keep their real gain when both volumes are read in ENNReal. -/
lemma main112_of_finite_tubes {S : Set (Vec D)} {A δ b : ℝ}
    (T : Finset (Directional.ActualTube (Vec D)))
    (hT : ∀ P ∈ T, P.admissible δ ∧ Directional.axisAllowed S P.displacement)
    (hp : 0 < volume.real (Directional.tubeUnion T 1))
    (hg : b ≤ volume.real (Directional.tubeUnion T A) / volume.real (Directional.tubeUnion T 1)) :
    Realizes S A δ b := by
  classical
  have hP (P : ↥T) : Directional.tubeProper P.val := by
    have h := (hT P.val P.property).1
    exact ⟨zero_lt_one.trans_le h.1, h.2.1, h.2.2.2⟩
  let F : Set (Tube D) := Set.range fun P : ↥T => main112_decode P.val (hP P)
  have he (a : ℝ) : tubes F a = Directional.tubeUnion T a := by
    ext x
    simp only [tubes, F, Set.mem_iUnion, Directional.tubeUnion]
    constructor
    · rintro ⟨_, ⟨P, rfl⟩, hx⟩
      rw [main112_decode_body] at hx
      exact ⟨P.val, P.property, hx⟩
    · rintro ⟨P, h, hx⟩
      refine ⟨_, ⟨⟨P, h⟩, rfl⟩, ?_⟩
      rw [main112_decode_body]
      exact hx
  have hfin (a : ℝ) : volume (Directional.tubeUnion T a) < ⊤ :=
    (Directional.tubeUnion_bounded T a).measure_lt_top
  refine ⟨F, Set.finite_range _, ?_, ?_⟩
  · unfold Configuration
    rw [he, he]
    refine ⟨?_, (Directional.tubeUnion_measurable T 1).nullMeasurableSet,
      (Directional.tubeUnion_measurable T A).nullMeasurableSet,
      (ENNReal.toReal_pos_iff.mp hp).1, hfin 1⟩
    rintro _ ⟨P, rfl⟩
    obtain ⟨hadm, ha⟩ := hT P.val P.property
    exact ⟨main112_decode_allowed (hP P) ha, hadm.1, hadm.2.2.1⟩
  · rw [gain, he, he, ← ENNReal.ofReal_toReal (hfin A).ne,
      ← ENNReal.ofReal_toReal (hfin 1).ne,
      ← ENNReal.ofReal_div_of_pos (show 0 < (volume (Directional.tubeUnion T 1)).toReal from hp)]
    exact ENNReal.ofReal_le_ofReal hg

/-- Realization keeps the original input subset and the exact absolute gain. -/
lemma main112_realizes {S : Set (Vec D)} {n : ℕ} {δ : ℝ}
    (h : Directional.GeometricTubeWitness S n δ) :
    ∃ W : Finset (Vec D), (W : Set (Vec D)) ⊆ S ∧ W.card ≤ 2 ^ n ∧
      Realizes (W : Set (Vec D)) 12 δ ((1 / 256 : ℝ) * Real.log (n + 1 : ℝ)) := by
  obtain ⟨W, hW, hc, T, _, ht, hp, hg⟩ := h
  refine ⟨W, hW, hc, main112_of_finite_tubes T ht hp ?_⟩
  refine le_trans ?_ hg
  exact le_of_eq (by ring)

/-- Enlarging the set of axes preserves a fixed finite realization. -/
lemma main112_realizes_mono {S U : Set (Vec D)} {A δ b : ℝ} (hSU : S ⊆ U)
    (h : Realizes S A δ b) : Realizes U A δ b := by
  obtain ⟨F, hf, ⟨ha, hv⟩, hg⟩ := h
  refine ⟨F, hf, ⟨?_, hv⟩, hg⟩
  intro P hP
  obtain ⟨⟨hn, u, hu, a, he⟩, hlen⟩ := ha P hP
  exact ⟨⟨hn, u, hSU hu, a, he⟩, hlen⟩

/-- Infinite adaptive rank gives finite witnesses at every dyadic radius. -/
lemma main112_kakeya_finite (hD : 2 ≤ D) {S : Set (Vec D)} {η : ℝ}
    (hη : 0 < η) (hη' : η < 1 / 2) (hR : Directional.adaptiveWeight η S = ⊤) :
    Kakeya S true := by
  let δ := fun j : ℕ => (1 / 2 : ℝ) ^ (j + 2)
  have hex (j : ℕ) : Realizes S 12 (δ j) ((1 / 256 : ℝ) * Real.log ((j + 2 : ℕ) + 1 : ℝ)) := by
    obtain ⟨W, hW, _, h⟩ := main112_realizes
      (Directional.actual_infinite_rank_dyadic hD S hη hη' hR (j+2) (by omega))
    exact main112_realizes_mono hW h
  unfold Realizes at hex
  choose F hF hc hg using hex
  refine ⟨12, by norm_num, δ, fun j => by dsimp [δ]; positivity, ?_, ?_, F,
    fun j => ⟨hc j, fun _ => hF j⟩, ?_⟩
  · intro j k hjk
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num)).comp (tendsto_add_atTop_nat 2)
  · refine tendsto_nhds_top_mono' (ENNReal.tendsto_ofReal_atTop.comp
      (Directional.log_gain_tendsto.comp (tendsto_add_atTop_nat 2))) ?_
    intro j
    simpa only [Function.comp_apply, one_div, div_eq_mul_inv, mul_comm,one_mul] using hg j

/-- A general Kakeya family encodes into displacement cylinders without countability. -/
lemma main112_kakeya {S : Set (Vec D)} (h : Kakeya S) :
    Directional.HasKakeyaType volume S := by
  obtain ⟨A, hA, δ, hδ, ha, ht, F, hF, hg⟩ := h
  let T := fun n => main112_encode '' F n
  have he (n : ℕ) (a : ℝ) : Directional.allTubeUnion (T n) a = tubes (F n) a := by
    ext x
    simp only [Directional.allTubeUnion, T, Set.mem_iUnion, tubes, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨P, hP, rfl⟩, hx⟩
      rw [main112_encode_body] at hx
      exact ⟨P, hP, hx⟩
    · rintro ⟨P, hP, hx⟩
      exact ⟨main112_encode P, ⟨P, hP, rfl⟩, by rw [main112_encode_body]; exact hx⟩
  refine ⟨A, δ, T, hA, hδ, ha, ht, ?_, ?_, ?_⟩
  · rintro n _ ⟨P, hP, rfl⟩
    obtain ⟨hax, hlen, hrad⟩ := (hF n).1.1 P hP
    refine ⟨?_, main112_encode_allowed hax⟩
    rw [Directional.ActualTube.admissible, main112_length]
    exact ⟨hlen, P.pos, hrad, P.thin⟩
  · intro n
    rw [he, he]
    obtain ⟨_, h1, h2, h3, h4⟩ := (hF n).1
    exact ⟨h1, h2, h3, h4.ne⟩
  · intro K
    filter_upwards [hg.eventually (eventually_gt_nhds (ENNReal.ofReal_lt_top (r := K)))] with n hn
    rw [he, he]
    exact le_of_lt hn

/-- Every restricted weak estimate is a genuine finite-direction indicator estimate. -/
lemma main112_restricted {S : Set (Vec D)} (hS : 0 ∉ S) {p : ℝ} (hp : 1 ≤ p)
    {t : Kind} (ht : Restricted t S p) : Directional.SomeUniformWeak S := by
  obtain ⟨C, hC, h⟩ := ht
  refine ⟨p, C, hp, hC.le, ?_⟩
  cases t with
  | line =>
    left
    intro W hW E hE he hf α hα
    have hw := h _ hW W.finite_toSet E hE he (lt_top_iff_ne_top.mpr hf) α hα
    rw [maximal.eq_def, main112_lineMax (↑W : Set (Vec D)) (fun hz => hS (hW hz))] at hw
    exact hw
  | tube =>
    right
    intro W hW E hE he hf α hα
    have hw := h _ hW W.finite_toSet E hE he (lt_top_iff_ne_top.mpr hf) α hα
    rw [maximal.eq_def, main112_tubeMax] at hw
    exact hw

/-- Markov's inequality for the complex indicator gives restricted weak type at the same p. -/
lemma main112_strong_restricted {S : Set (Vec D)} {p : ℝ} (hp : 0 < p)
    {t : Kind} (ht : Strong t S p) : Restricted t S p := by
  obtain ⟨C, hC, hs⟩ := ht
  refine ⟨C, hC, ?_⟩
  intro U hU hUf E hE _ hEf α hα
  let f := E.indicator (fun _ => (1 : ℂ))
  let g := maximal t U (E.indicator (fun _ => 1))
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hnorm : eLpNorm f (ENNReal.ofReal p) volume = volume E ^ (1 / p) := by
    dsimp only [f]
    rw [eLpNorm_indicator_const₀ hE hp0 ENNReal.ofReal_ne_top, eNorm_one, one_mul,
      ENNReal.toReal_ofReal hp.le]
  have hf : MemLp f (ENNReal.ofReal p) volume := by
    rw [memLp_iff_eLpNorm_of_ne_zero hp0,hnorm]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hEf.ne
  have he : (fun x => ‖f x‖ₑ) = E.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext x
    simp only [f, eNorm_indicator_eq_indicator_eNorm, eNorm_one]
  have hg : eLpNorm g (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C * volume E ^ (1 / p) := by
    have H := hs U hU hUf f hf
    rw [he, hnorm] at H
    exact H
  have hcheb := meas_ge_le_mul_pow_eLpNorm_eNorm volume hp0 ENNReal.ofReal_ne_top
    (f := g) (ENNReal.ofReal_pos.mpr hα).ne' (fun h => (ENNReal.ofReal_ne_top h).elim)
  rw [ENNReal.toReal_ofReal hp.le] at hcheb
  calc
    _ ≤ volume {x | ENNReal.ofReal α ≤ ‖g x‖ₑ} := measure_mono (fun x hx => show ENNReal.ofReal α ≤ ‖g x‖ₑ from le_of_lt hx)
    _ ≤ _ := hcheb
    _ ≤ (ENNReal.ofReal α)⁻¹ ^ p * (ENNReal.ofReal C * volume E ^ (1 / p)) ^ p :=
      mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hg hp.le) (zero_le)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp.ne', ENNReal.rpow_one, ← mul_assoc,
        ← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.div_eq_inv_mul,
        ← ENNReal.ofReal_div_of_pos hα, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]

/-- The energy theorem supplies both measurability and the norm bound for complex data. -/
lemma main112_energy {S : Set (Vec D)} {t : Kind} {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (h : Directional.StrongEnergy (maximal t S) volume p C) : StrongAt t S p C := by
  intro f hf
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hfin := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 ENNReal.ofReal_ne_top hf.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hp.le] at hfin
  have hm := (h _ hf.aestronglyMeasurable.eNorm hfin.ne).1
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  exact Directional.strongEnergy_norm _ hp hC h _ hf.aestronglyMeasurable.eNorm hfin.ne

/-- Finite-subfamily energy estimates give both strong estimates at every exponent. -/
lemma main112_allStrong {S : Set (Vec D)} (hS : 0 ∉ S) (h : Directional.AllUniformStrong S)
    (p : ℝ) (hp : 1 < p) (t : Kind) : Strong t S p := by
  classical
  obtain ⟨C, hC, hl, ht⟩ := h p hp
  refine ⟨C, hC, ?_⟩
  intro U hU hUf
  apply main112_energy (zero_lt_one.trans hp) hC.le
  have hw : (↑hUf.toFinset : Set (Vec D)) ⊆ S := by simpa using hU
  cases t with
  | line =>
    change Directional.StrongEnergy (lineMax U) volume p C
    rw [main112_lineMax U (fun hz => hS (hU hz))]
    simpa only [Set.Finite.coe_toFinset] using hl hUf.toFinset hw
  | tube =>
    change Directional.StrongEnergy (tubeMax U) volume p C
    rw [main112_tubeMax]
    simpa only [Set.Finite.coe_toFinset] using ht hUf.toFinset hw

/-- Both unit orientations are covered by the normalized image and its negative. -/
lemma main112_countable {S : Set (Vec D)} (hc : (Directional.unitAxes S).Countable) :
    CountableAxes S := by
  apply (hc.union (hc.image (fun u => -u))).mono
  rintro v ⟨⟨_, u, hu, a, rfl⟩, hv⟩
  rw [norm_smul, Real.norm_eq_abs] at hv
  have he : |a| = ‖u‖⁻¹ := eq_inv_of_mul_eq_one_left hv
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha] at he
    exact Or.inl ⟨u, hu, by rw [he]⟩
  · rw [abs_of_nonpos ha] at he
    exact Or.inr ⟨‖u‖⁻¹ • u, ⟨u, hu, rfl⟩, by
      change -(‖u‖⁻¹ • u) = a • u
      rw [← he, neg_smul, neg_neg]⟩

/-- Apply the two energy estimates at the depth-plus-one weight bound.
Both estimates use the same constant before a family is chosen. -/
lemma main112_uniform (D R : ℕ) (hD : 2 ≤ D) (p η : ℝ)
    (hp : 1 < p) (hη : 0 < η) (hη' : η < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Set (Vec D), 0 ∉ S → rankW η S ≤ (R : ℕ∞) + 1 →
      CountableAxes S ∧ StrongAt .line S p C ∧ StrongAt .tube S p C := by
  obtain ⟨C, hC, h⟩ := Directional.actual_theorem_D hD hη hη' hp (R + 1)
  refine ⟨C, hC, ?_⟩
  intro S hS hr
  have hr' : Directional.adaptiveWeight η S ≤ ((R + 1 : ℕ) : ℕ∞) := by
    simpa only [r112RankEq, Nat.cast_add, Nat.cast_one] using hr
  have hnon (u : Vec D) (hu : u ∈ S) : u ≠ 0 := fun he => hS (he ▸ hu)
  obtain ⟨hc, hl, ht, _, _⟩ := h S hnon hr'
  refine ⟨main112_countable hc, ?_, ?_⟩
  · apply main112_energy (zero_lt_one.trans hp) hC.le
    change Directional.StrongEnergy (lineMax S) volume p C
    rw [main112_lineMax S hS]
    exact hl
  · apply main112_energy (zero_lt_one.trans hp) hC.le
    change Directional.StrongEnergy (tubeMax S) volume p C
    rw [main112_tubeMax]
    exact ht

/-- Restriction cannot create a new tree, so a common full-family estimate
bounds the sum of the norms on every subfamily. -/
lemma main112_sum {η p C : ℝ} {R : ℕ} (hC : 0 < C)
    (h : ∀ S : Set (Vec D), 0 ∉ S → rankW η S ≤ (R : ℕ∞) + 1 →
      CountableAxes S ∧ StrongAt .line S p C ∧ StrongAt .tube S p C)
    {S : Set (Vec D)} (hS : 0 ∉ S) (hr : rankW η S ≤ (R : ℕ∞) + 1) :
    SumEstimate S p (C + C) := by
  intro U hU _ f hf
  have hu : rankW η U ≤ (R : ℕ∞) + 1 := by
    refine le_trans ?_ hr
    rw [r112RankEq, r112RankEq]
    unfold Directional.adaptiveWeight
    exact iSup_mono fun _ => Directional.treeWeight_mono hU
  obtain ⟨_, hL, hT⟩ := h U (fun hz => hS (hU hz)) hu
  rw [ENNReal.ofReal_add hC.le hC.le, add_mul]
  exact add_le_add (hL f hf) (hT f hf)


/-- Theorem A. Absolute cover size and gain constant, common to every dimension. -/
theorem counterexample :
    ∃ K : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ D : ℕ, 3 ≤ D → ∃ S : Set (Vec D),
      UnitSet S ∧ S.Countable ∧ (∃! x, AccPt x (Filter.principal S)) ∧ RatioCover S 2 K (1 / 2) ∧
      Kakeya S true ∧ (∀ n : ℕ, 2 ≤ n →
        Realizes S 12 ((2 : ℝ) ^ n)⁻¹ (c * Real.log (n + 1 : ℝ))) ∧
      ∀ p : ℝ, 1 ≤ p → ∀ t, ¬ Restricted t S p := by
  refine ⟨Directional.gapBound 2 (Directional.Example.largeBound + 1),
    1 / 256, by norm_num, ?_⟩
  intro D hD
  let S := Directional.Example.directions hD
  have hunit : UnitSet S := Directional.Example.directions_sphere hD
  have hnz : 0 ∉ S := by
    intro h
    simpa using hunit 0 h
  have hr : Directional.adaptiveWeight (1 / 10) S = ⊤ :=
    Directional.Example.actual_example_infinite hD (by norm_num)
  have hacc := Directional.Example.actual_example_unique_accumulation hD
  refine ⟨S, hunit, Directional.Example.directions_countable hD,
    ⟨Directional.Example.firstAxis hD, (hacc _).mpr rfl, fun x hx => (hacc x).mp hx⟩, ?_,
    main112_kakeya_finite (by omega : 2 ≤ D) (by norm_num : 0 < (1 / 10 : ℝ)) (by norm_num) hr, ?_, ?_⟩
  · intro L H U hU hb
    exact (geoCoverIff (by norm_num : 0 < (1 / 2 : ℝ))).mpr
      (Directional.gapCover_literal ((Directional.actual_theorem_A_explicit hD).1
        L H U hU (geoBoundedIff.mp hb)))
  · intro n hn
    obtain ⟨W, hW, _, hreal⟩ := main112_realizes
      (Directional.Example.actual_example_geometric hD hn
        (by positivity : 0 < ((2 : ℝ) ^ n)⁻¹))
    exact main112_realizes_mono hW hreal
  · intro p hp t ht
    exact ((Directional.actual_theorem_B (by omega : 2 ≤ D) S hunit
      (by norm_num : 0 < (1 / 10 : ℝ)) (by norm_num)).1.mpr
        (main112_restricted hnz hp ht)) hr



/-- Theorem B. The four-way characterization, its uniform bound and tolerance invariance. -/
theorem characterization (D : ℕ) (hD : 2 ≤ D) :
    (∀ S : Set (Vec D), UnitSet S →
      (rankW (1 / 10) S < ⊤ ↔ ∃ p : ℝ, 1 ≤ p ∧ ∃ t, Restricted t S p) ∧
      (rankW (1 / 10) S < ⊤ ↔ ∀ p : ℝ, 1 < p → ∀ t, Strong t S p) ∧
      (rankW (1 / 10) S < ⊤ ↔ ¬ Kakeya S) ∧
      ∀ η : ℝ, 0 < η → η < 1 / 2 → (rankW η S < ⊤ ↔ rankW (1 / 10) S < ⊤)) ∧
    ∀ (R : ℕ) (p : ℝ), 1 < p → ∃ C : ℝ, 0 < C ∧ ∀ S : Set (Vec D),
      UnitSet S → rankW (1 / 10) S ≤ (R : ℕ∞) + 1 → SumEstimate S p C := by
  constructor
  · intro S hS
    have h0 : 0 ∉ S := by
      intro h
      simpa using hS 0 h
    have h10 : 0 < (1 / 10 : ℝ) := by norm_num
    have h10' : (1 / 10 : ℝ) < 1 / 2 := by norm_num
    have hb := Directional.actual_theorem_B hD S hS h10 h10'
    simp only [r112RankEq, lt_top_iff_ne_top]
    have strong (hr : Directional.HasFiniteRank (1 / 10) S) :
        ∀ p : ℝ, 1 < p → ∀ t, Strong t S p :=
      main112_allStrong h0 (hb.2.1.mp hr)
    have weak (hs : ∀ p : ℝ, 1 < p → ∀ t, Strong t S p) :
        ∃ p : ℝ, 1 ≤ p ∧ ∃ t, Restricted t S p :=
      ⟨2, by norm_num, .line, main112_strong_restricted (by norm_num : 0 < (2 : ℝ))
        (hs 2 (by norm_num) .line)⟩
    have finite (hw : ∃ p : ℝ, 1 ≤ p ∧ ∃ t, Restricted t S p) :
        Directional.HasFiniteRank (1 / 10) S := by
      obtain ⟨p, hp, t, ht⟩ := hw
      exact hb.1.mpr (main112_restricted h0 hp ht)
    refine ⟨⟨fun hr => weak (strong hr), finite⟩,
      ⟨strong, fun hs => finite (weak hs)⟩, ⟨?_, ?_⟩, ?_⟩
    · exact fun hr hk => hb.2.2.mp hr (main112_kakeya hk)
    · intro hk hr
      obtain ⟨A, hA, δ, hd, ha, ht, F, hf, hg⟩ :=
        main112_kakeya_finite hD h10 h10' hr
      exact hk ⟨A, hA, δ, hd, ha, ht, F, fun j => ⟨(hf j).1, by simp⟩, hg⟩
    · intro η hη hη'
      exact Directional.actual_finiteRank_tolerance_iff hD S hS hη hη' h10 h10'
  · intro R p hp
    obtain ⟨C, hC, h⟩ := main112_uniform D R hD p (1 / 10) hp (by norm_num) (by norm_num)
    refine ⟨C + C, add_pos hC hC, ?_⟩
    intro S hS hr
    have h0 : 0 ∉ S := by
      intro hz
      simpa using hS 0 hz
    exact main112_sum hC h h0 hr

/-- Theorem C. The recursive depth threshold and the direct accurate-tree alternative
both allow at most two to the power n axes, with one absolute gain constant. -/
theorem geometric_realization :
    ∃ c : ℝ, 0 < c ∧ ∀ D : ℕ, 2 ≤ D → ∀ S : Set (Vec D), 0 ∉ S →
    ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ n : ℕ, 2 ≤ n →
      let B := max 1 ⌈800 * (n : ℝ) * η / (1 - 2 * η)⌉₊
      ((height B n : ℕ∞) + 1 ≤ rankW η S ∨
        ∃ h : Form D, ∃ u : Word n → Vec D, Tree (1 / (400 * n : ℝ)) S h u) →
      ∀ δ : ℝ, 0 < δ → ∃ W : Finset (Vec D), (W : Set (Vec D)) ⊆ S ∧ W.card ≤ 2 ^ n ∧
        Realizes (W : Set (Vec D)) 12 δ (c * Real.log (n + 1 : ℝ)) := by
  refine ⟨1 / 256, by norm_num, ?_⟩
  intro D hD S _ η hη hη' n hn B hr δ hδ
  apply main112_realizes
  rcases hr with hdeep | ⟨h, u, hu⟩
  · apply Directional.actual_geometric_realization hD hn S hη hη' hδ
    simpa only [B, r112HeightEq, r112RankEq, Nat.cast_add, Nat.cast_one] using hdeep
  · exact Directional.actual_geometric_realization_precise hD hn S h hδ
      ((r112TreeIff _ S h n).mp ⟨u, hu⟩)

/-- Theorem D. The constant is fixed before the set and works also on the full family. -/
theorem analytic_estimate (D R : ℕ) (hD : 2 ≤ D) (p η : ℝ)
    (hp : 1 < p) (hη : 0 < η) (hη' : η < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Set (Vec D), 0 ∉ S → rankW η S ≤ (R : ℕ∞) + 1 →
      CountableAxes S ∧ SumEstimate S p C := by
  obtain ⟨C, hC, h⟩ := main112_uniform D R hD p η hp hη hη'
  refine ⟨C + C, add_pos hC hC, ?_⟩
  intro S hS hr
  exact ⟨(h S hS hr).1, main112_sum hC h hS hr⟩

/-- Lemma 2.2. The section formula and the uniform passage from quotients to sections. -/
theorem coordinates_of_shadow (S : Set (Vec D)) (hD : 2 ≤ D) (hS : UnitSet S) :
    (∀ ν e x₀ : Vec D, ‖ν‖ = 1 → ‖e‖ = 1 → ⟪e, ν⟫_ℝ = 0 → ⟪ν, x₀⟫_ℝ = 1 →
      ∀ u ∈ S, ∀ a : ℝ, 0 < a → ⟪ν, a • u⟫_ℝ = 1 →
        0 < ⟪ν, u⟫_ℝ ∧ ⟪e, a • u - x₀⟫_ℝ = ⟪e, u⟫_ℝ / ⟪ν, u⟫_ℝ - ⟪e, x₀⟫_ℝ) ∧
    ∀ q K : ℕ, ∀ lam : ℝ, 0 < lam → lam < 1 → RatioCover S q K lam → SectionAt S q K lam := by
  constructor
  · intro ν e x₀ _ _ _ _ u _ a ha hν
    rw [real_inner_smul_right] at hν
    have hp : 0 < ⟪ν, u⟫_ℝ := by
      exact pos_of_mul_pos_right (show 0 < a * ⟪ν, u⟫_ℝ by rw [hν]; exact zero_lt_one) ha.le
    refine ⟨hp, ?_⟩
    rw [inner_sub_right, real_inner_smul_right]
    congr 1
    exact (eq_div_iff hp.ne').mpr (by
      rw [mul_right_comm, hν, one_mul])
  · intro q K lam _ _ hc ν e x₀ _ _ _ _ U hU hcomp
    have hcone : U ⊆ Directional.positiveCone S ∩ Directional.unitSection ν :=
      fun _ hx => ⟨(hU hx).2, (hU hx).1⟩
    exact hc _ _ _ (Directional.actual_section_coordinate S ν e x₀ U hcone)
      (geoBoundedIff.mpr (Directional.sectionObservation_bounded e x₀ U hcomp))

/-- Real fractional linear image with the pole removed. -/
def mobius (a b c d : ℝ) (U : Set ℝ) : Set ℝ :=
  {y | ∃ x ∈ U, c * x + d ≠ 0 ∧ y = (a * x + b) / (c * x + d)}

/-- Lemma 2.3. Both conversions preserve the order. The choices of the new bounds
are uniform over the sets, and in the last clause over all coordinate changes. -/
theorem annular_and_gaps (q K : ℕ) :
    (∃ B : ℕ, ∀ U : Set ℝ, Ann K q U → ∀ V ⊆ U, Bornology.IsBounded V →
      Pieces B V (Lac (1 / 2) q)) ∧
    (∀ lam : ℝ, 0 < lam → lam < 1 → ∃ B : ℕ, ∀ U : Set ℝ,
      Pieces K U (Lac lam q) → Ann B q U) ∧
    (∀ U : Set ℝ, Ann K q U → ∀ V ⊆ U, Ann K q V) ∧
    (∀ N : ℕ, ∃ B : ℕ, ∀ U : Fin N → Set ℝ, (∀ i, Ann K q (U i)) → Ann B q (⋃ i, U i)) ∧
    ∃ B : ℕ, ∀ U : Set ℝ, Ann K q U → ∀ a b c d : ℝ, Ann B q (mobius a b c d U) := by
  refine ⟨⟨Directional.gapBound q K, ?_⟩, ?_, ?_, ?_,
    ⟨Directional.transportBound q (Directional.transportBound q (K + 1)), ?_⟩⟩
  · intro U hU V hV hb
    exact (geoCoverIff (by norm_num : 0 < (1 / 2 : ℝ))).mpr
      (Directional.gapCover_literal (Directional.annOrder_complete_gap q K
        (Directional.annOrder_monoSet (geoAnnIff.mp hU) hV) (geoBoundedIff.mp hb)))
  · intro lam hl hu
    obtain ⟨B, hB⟩ := Directional.literalGapCover_annOrder hl hu q K
    exact ⟨B, fun U hU => geoAnnIff.mpr (hB U ((geoCoverIff hl).mp hU))⟩
  · intro U hU V hV
    exact geoAnnIff.mpr (Directional.annOrder_monoSet (geoAnnIff.mp hU) hV)
  · intro N
    exact ⟨N * K, fun U hU => geoAnnIff.mpr
      (Directional.annOrder_finiteUnion q K N U (fun i => geoAnnIff.mp (hU i)))⟩
  · intro U hU a b c d
    have hh := Directional.annOrder_monoBound q (Nat.le_succ K) (geoAnnIff.mp hU)
    apply geoAnnIff.mpr
    apply Directional.annOrder_monoSet
      (Directional.annOrder_fractional q (K + 1) hh (by omega) b a d c)
    rintro y ⟨x, hx, hne, rfl⟩
    refine ⟨x, ⟨hx, ?_⟩, ?_⟩
    · change d + c * x ≠ 0
      rwa [add_comm]
    · unfold Directional.fractionalMap
      rw [add_comm b, add_comm d]

/-- Section 3 permits any ordering within each block. -/
abbrev OrderingOfWords := ∀ n : ℕ, Word n ≃ Fin (2 ^ n)

/-- The common scale ratio. -/
def G : ℝ := 1000000

/-- The geometric scale G to the power minus j. -/
def scale (j : ℕ) := (G ^ j)⁻¹

/-- The index starts at one in block two. -/
def coord (o : OrderingOfWords) (s : Word n) := scale (2 ^ n - 4 + (o n s).val + 1)

/-- Smallest second coordinate of the block of length n, for n at least two. -/
def tau (n : ℕ) := scale (2 ^ (n + 1) - 4)

/-- Amplitude of the block, starting at G to the power minus one. -/
def amp (n : ℕ) := G⁻¹ * ∏ j ∈ Finset.Icc 3 n, (tau j / G ^ 2)

/-- Size of the kth digit, with k starting at one. -/
def delta (n k : ℕ) :=
  (amp n * scale n * tau n / G ^ 2) *
    ∏ j ∈ Finset.Ico 1 k, (scale j * tau n / G ^ 2)

/-- Sum of digit contributions strictly after level k in the one-based indexing. -/
def digitTail (o : OrderingOfWords) (s : Word n) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if k ≤ i.val then
    (↑(s i).val : ℝ) * delta n (i.val + 1) * (1 + scale (i.val + 1) * coord o s) else 0

/-- The third coordinate of a coded leaf. -/
def code (o : OrderingOfWords) (s : Word n) :=
  amp n * (1 + scale n * coord o s) + digitTail o s 0

/-- All coded pairs before normalization. -/
def leafPairs (o : OrderingOfWords) : Set (ℝ × ℝ) :=
  {p | ∃ n : ℕ, 2 ≤ n ∧ ∃ s : Word n, p = (coord o s, code o s)}

/-- The raw leaf in the first three coordinates, padded by zeros. -/
def raw (D : ℕ) (t z : ℝ) : Vec D :=
  WithLp.toLp 2 (fun i : Fin D => if i.val = 0 then 1 else if i.val = 1 then t
    else if i.val = 2 then z else 0)

/-- The specific direction family of Section 3. -/
def exampleSet (D : ℕ) (o : OrderingOfWords) : Set (Vec D) :=
  (fun p : ℝ × ℝ => ‖raw D p.1 p.2‖⁻¹ • raw D p.1 p.2) '' leafPairs o

/-- The old scale parameter is the reciprocal of the separation constant. -/
lemma geoScale (k : ℕ) : scale k = Directional.Example.q ^ k := by
  rw [scale, ← inv_pow]
  simp [G, Directional.Example.q, one_div]

/-- The block positions may be indexed by any bijection. Only the scalar time
is reindexed here, leaving the actual digit word unchanged. -/
lemma geoCoord (o : OrderingOfWords) (hn : 2 ≤ n) (s : Word n) :
    coord o s = Directional.Example.t ((Directional.Example.wordCode n).symm (o n s)) := by
  rw [coord, geoScale, Directional.Example.t, Directional.Example.leafNumber,
    Equiv.apply_symm_apply]
  have h := Directional.Example.pow2_ge_add_two n hn
  congr 1
  omega

/-- The finite product starts at block three. -/
lemma geoAmp (hn : 2 ≤ n) : amp n = Directional.Example.amplitude n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Directional.Example.amplitude_two]
    simp [amp, Finset.Icc_eq_empty_of_lt (by decide : 2 < 3), G, Directional.Example.q, one_div]
  | succ n hn ih =>
    rw [Directional.Example.amplitude_step hn, ← ih, amp, amp,
      Finset.prod_Icc_succ_top (by omega : 3 ≤ n + 1)]
    rw [show tau (n + 1) = Directional.Example.tau (n + 1) from geoScale _]
    have hq : Directional.Example.q = G⁻¹ := by simp [Directional.Example.q, G, one_div]
    rw [hq]
    simp only [div_eq_mul_inv, inv_pow]
    ring

/-- Convert a one-based digit weight to its zero-based recursive form. -/
lemma geoDelta (hn : 2 ≤ n) (k : ℕ) :
    delta n (k + 1) = Directional.Example.delta n k := by
  have hq : (G ^ 2)⁻¹ = Directional.Example.q ^ 2 := by
    rw [← inv_pow]
    simp [G, Directional.Example.q, one_div]
  have ht : tau n = Directional.Example.tau n := geoScale _
  induction k with
  | zero =>
    rw [Directional.Example.delta_zero, delta, geoAmp hn, geoScale, ht,
      Directional.Example.sigma]
    simp [div_eq_mul_inv, hq]
  | succ k ih =>
    rw [Directional.Example.delta_succ, ← ih, delta, delta,
      Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 1)]
    rw [geoScale (k + 1), Directional.Example.rho, ht]
    simp only [div_eq_mul_inv, hq]
    ring

/-- The interdigit estimate uses the adjacent nonzero weights only. -/
lemma geoDeltaStep {k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    delta n (k + 1) / tau n ≤ (G ^ 2)⁻¹ * delta n k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hq : (G ^ 2)⁻¹ = Directional.Example.q ^ 2 := by
    rw [← inv_pow]
    simp [G, Directional.Example.q, one_div]
  rw [geoDelta hn, geoDelta hn, hq, show tau n = Directional.Example.tau n from geoScale _]
  exact Directional.Example.delta_sep n i

/-- The next block has the exact claimed ratio to the preceding amplitude. -/
lemma geoAmpStep (hn : 2 ≤ n) :
    amp (n + 1) / tau (n + 1) = (G ^ 2)⁻¹ * amp n := by
  have hq : (G ^ 2)⁻¹ = Directional.Example.q ^ 2 := by
    rw [← inv_pow]
    simp [G, Directional.Example.q, one_div]
  rw [geoAmp (by omega : 2 ≤ n + 1), geoAmp hn, hq,
    show tau (n + 1) = Directional.Example.tau (n + 1) from geoScale _]
  exact Directional.Example.amplitude_sep hn

/-- A telescoping majorant bounds the digit tail independently of the ordering
used to assign times within a block. -/
lemma geoDigitEstimate (o : OrderingOfWords) (hn : 2 ≤ n) (s : Word n) (k : ℕ) :
    0 ≤ digitTail o s k ∧ digitTail o s k ≤ 3 * delta n (k + 1) := by
  have ht : 0 < coord o s := by
    rw [geoCoord o hn s]
    exact Directional.Example.t_pos _
  have ht1 : coord o s ≤ 1 := by
    rw [geoCoord o hn s]
    exact Directional.Example.t_le_one _
  let d := Directional.Example.delta n
  let b : ℕ → ℝ := fun j => 3 * d (max k j)
  have hd (j : ℕ) : 0 < d j := Directional.Example.delta_pos _ _
  have hsc (j : ℕ) : 0 < scale (j + 1) ∧ scale (j + 1) ≤ 1 := by
    rw [geoScale]
    exact ⟨Directional.Example.rho_pos j, Directional.Example.rho_le_one j⟩
  unfold digitTail
  simp_rw [geoDelta hn]
  constructor
  · apply Finset.sum_nonneg
    intro i _
    split_ifs
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hd i.val).le)
        (add_nonneg zero_le_one (mul_nonneg (hsc _).1.le ht.le))
    · exact le_rfl
  · refine le_trans (b := ∑ i : Fin n, (b i.val - b (i.val + 1))) ?_ ?_
    · apply Finset.sum_le_sum
      intro i _
      split_ifs with hi
      · have hbit : ((s i).val : ℝ) ≤ 1 := by
          exact_mod_cast (show (s i).val ≤ 1 from Nat.le_of_lt_succ (s i).isLt)
        have hst : scale (i.val + 1) * coord o s ≤ 1 :=
          mul_le_one₀ (hsc _).2 ht.le ht1
        have hterm : ((s i).val : ℝ) * d i.val * (1 + scale (i.val + 1) * coord o s) ≤
            1 * d i.val * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hbit (hd _).le) (by linarith)
            (add_nonneg zero_le_one (mul_nonneg (hsc _).1.le ht.le))
            (mul_nonneg zero_le_one (hd _).le)
        have hstep : d (i.val + 1) ≤ d i.val * (1 / 3) :=
          (Directional.Example.delta_succ_le n i.val).trans
            (mul_le_mul_of_nonneg_left (by norm_num [Directional.Example.q]) (hd _).le)
        dsimp only [b]
        rw [max_eq_right hi, max_eq_right (Nat.le_succ_of_le hi)]
        exact hterm.trans (by linarith)
      · simp only [b, max_eq_left (show i.val ≤ k by omega),
          max_eq_left (show i.val + 1 ≤ k by omega), sub_self, le_refl]
    · rw [Fin.sum_univ_eq_sum_range (fun j => b j - b (j + 1)), Finset.sum_range_sub']
      apply le_trans (sub_le_self _ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3)
        (hd (max k n)).le))
      simp [b, d]

/-- The initial digit and the full tail yield the two-sided height bounds. -/
lemma geoCodeEstimate (o : OrderingOfWords) (hn : 2 ≤ n) (s : Word n) :
    amp n ≤ code o s ∧ code o s ≤ 2 * amp n := by
  have hA : 0 < amp n := (geoAmp hn).symm ▸ Directional.Example.amplitude_pos n
  have ht : 0 < coord o s ∧ coord o s ≤ 1 := by
    rw [geoCoord o hn s]
    exact ⟨Directional.Example.t_pos _, Directional.Example.t_le_one _⟩
  have hs : 0 < scale n ∧ scale n ≤ (1 : ℝ) / 4 := by
    rw [geoScale]
    exact ⟨Directional.Example.sigma_pos n,
      (pow_le_pow_of_le_one Directional.Example.q_pos.le Directional.Example.q_le_one hn).trans
        (by norm_num [Directional.Example.q])⟩
  have hst : scale n * coord o s ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left ht.2 hs.1.le).trans (by simpa using hs.2)
  have htail := geoDigitEstimate o hn s 0
  have hd : delta n (0 + 1) ≤ amp n * (1 / 4) := by
    rw [geoDelta hn, Directional.Example.delta_zero, geoAmp hn]
    have H := mul_le_mul
      (mul_le_mul_of_nonneg_left (Directional.Example.sigma_le_one n)
        (Directional.Example.amplitude_pos n).le) (Directional.Example.tau_le_one n)
      (Directional.Example.tau_pos n).le (mul_nonneg (Directional.Example.amplitude_pos n).le zero_le_one)
    rw [mul_one, mul_one] at H
    exact (mul_le_mul_of_nonneg_right H (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by norm_num [Directional.Example.q])
        (Directional.Example.amplitude_pos n).le)
  unfold code
  constructor
  · linarith [mul_nonneg hA.le (mul_nonneg hs.1.le ht.1.le), htail.1]
  · linarith [mul_le_mul_of_nonneg_left hst hA.le, htail.2]

/-- Normalization of the raw leaf, as a function of its two scalar parameters. -/
def geoUnit (D : ℕ) (p : ℝ × ℝ) : Vec D := ‖raw D p.1 p.2‖⁻¹ • raw D p.1 p.2

/-- At the origin of the parameter plane the raw vector is the first unit vector. -/
lemma geoOrigin (hD : 3 ≤ D) : ‖raw D 0 0‖ = 1 := by
  have he : raw D 0 0 = Directional.Example.firstAxis hD := by
    ext i
    change (if i.val = 0 then (1 : ℝ) else if i.val = 1 then 0 else if i.val = 2 then 0 else 0) =
      EuclideanSpace.single (Directional.Example.xIndex hD) (1 : ℝ) i
    simp [PiLp.ofLp_single,Pi.single_apply, Fin.ext_iff, Directional.Example.xIndex]
  rw [he]
  exact Directional.Example.firstAxis_norm hD

/-- A neighborhood of the first axis contains every leaf in all sufficiently
late blocks, uniformly over the words in each block. -/
lemma geoBlockClose (hD : 3 ≤ D) (o : OrderingOfWords) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n → ∀ s : Word (n + 2),
      dist (geoUnit D (coord o s, code o s)) (raw D 0 0) < ε := by
  have hc : Continuous (fun p : ℝ × ℝ => raw D p.1 p.2) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin D => ℝ)).comp
      (f := fun p : ℝ × ℝ => fun i : Fin D => if i.val = 0 then (1 : ℝ)
        else if i.val = 1 then p.1 else if i.val = 2 then p.2 else 0) ?_
    apply continuous_pi_iff.mpr
    intro i
    by_cases h0 : i.val = 0
    · simp [h0, continuous_const]
    by_cases h1 : i.val = 1
    · simp [h0, h1, continuous_fst]
    by_cases h2 : i.val = 2
    · simp [h0, h1, h2, continuous_snd]
    · simp [h0, h1, h2, continuous_const]
  have hu : ContinuousAt (geoUnit D) ((0, 0) : ℝ × ℝ) := by
    have hn : ‖raw D 0 0‖ ≠ 0 := by rw [geoOrigin hD]; norm_num
    have h0 := hc.continuousAt (x := ((0, 0) : ℝ × ℝ))
    exact (h0.norm.inv₀ hn).smul h0
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hu ε hε
  have horigin : geoUnit D (0, 0) = raw D 0 0 := by simp [geoUnit, geoOrigin hD]
  rw [horigin] at hnear
  let q := Directional.Example.q
  have ht : Tendsto (fun j : ℕ => q ^ (j + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one Directional.Example.q_pos.le
      Directional.Example.q_lt_one).comp (tendsto_add_atTop_nat 1)
  have hz : Tendsto (fun j : ℕ => 2 * (q * (q ^ 2) ^ j)) atTop (𝓝 0) := by
    have H : Tendsto (fun j : ℕ => 2 * (q * (q ^ 2) ^ j)) atTop (𝓝 (2 * (q * 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q) Directional.Example.q2_lt_one))
    simpa using H
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((ht.eventually (eventually_lt_nhds hδ)).and
    (hz.eventually (eventually_lt_nhds hδ)))
  refine ⟨K, fun j hj s => @hnear (coord o s, code o s) ?_⟩
  have hn : 2 ≤ j + 2 := by omega
  have hA : 0 < amp (j + 2) := by rw [geoAmp hn]; exact Directional.Example.amplitude_pos _
  have he := geoCodeEstimate o hn s
  rw [Prod.dist_eq, max_lt_iff]
  change dist (coord o s) (0 : ℝ) < δ ∧ dist (code o s) (0 : ℝ) < δ
  simp only [Real.dist_eq, sub_zero]
  constructor
  · rw [geoCoord o hn s, abs_of_pos (Directional.Example.t_pos _)]
    exact (Directional.Example.t_bound hn _).trans_lt (by
      rw [show j + 2 - 1 = j + 1 by omega]
      exact (hK j hj).1)
  · rw [abs_of_pos (hA.trans_le he.1)]
    refine he.2.trans_lt ?_
    rw [geoAmp hn]
    exact (mul_le_mul_of_nonneg_left (Directional.Example.amplitude_bound j)
      (by norm_num : (0 : ℝ) ≤ 2)).trans_lt (hK j hj).2

/-- Only finitely many blocks can approach any point away from the first axis. -/
lemma geoAccumulation (hD : 3 ≤ D) (o : OrderingOfWords) (x : Vec D) :
    AccPt x (Filter.principal (exampleSet D o)) ↔ x = raw D 0 0 := by
  classical
  constructor
  · intro ha
    by_contra hx
    let e := raw D 0 0
    let ε := dist x e / 2
    have hε : 0 < ε := div_pos (dist_pos.mpr hx) (by norm_num)
    obtain ⟨K, hK⟩ := geoBlockClose hD o hε
    let F : Set (Vec D) := ⋃ i : Fin (K + 2), Set.range
      (fun s : Word i.val => geoUnit D (coord o s, code o s))
    have hF : F.Finite := finite_iUnion (fun _ => finite_range _)
    have hsub : exampleSet D o ∩ Metric.ball x ε ⊆ F := by
      rintro y ⟨⟨p, ⟨n, hn, s, rfl⟩, rfl⟩, hy⟩
      by_cases hsmall : n < K + 2
      · exact mem_iUnion.mpr ⟨⟨n, hsmall⟩, s, rfl⟩
      have hclose := hK (n - 2) (by omega)
      rw [Nat.sub_add_cancel hn] at hclose
      have h1 : dist (geoUnit D (coord o s, code o s)) x < ε := hy
      have h2 : dist (geoUnit D (coord o s, code o s)) e < ε := hclose s
      have hh := dist_triangle x (geoUnit D (coord o s, code o s)) e
      rw [dist_comm x (geoUnit D (coord o s, code o s))] at hh
      dsimp only [ε] at h1 h2
      linarith
    let V := Metric.ball x ε \ (F \ {x})
    have hV : IsOpen V := Metric.isOpen_ball.sdiff hF.diff.isClosed
    have hxV : x ∈ V := ⟨Metric.mem_ball_self hε, by simp⟩
    obtain ⟨y, hy, hne⟩ := accPt_iff_nhds.mp ha V (hV.mem_nhds hxV)
    exact hy.1.2 ⟨hsub ⟨hy.2, hy.1.1⟩, hne⟩
  · rintro rfl
    apply accPt_iff_nhds.mpr
    intro U hU
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨K, hK⟩ := geoBlockClose hD o hε
    let s : Word (K + 2) := fun _ => 0
    have hn : 2 ≤ K + 2 := by omega
    refine ⟨geoUnit D (coord o s, code o s), ⟨hsub (hK K le_rfl s),
      ⟨_, ⟨K + 2, hn, s, rfl⟩, rfl⟩⟩, ?_⟩
    intro he
    let v := raw D (coord o s) (code o s)
    have hv : v ≠ 0 := by
      intro h
      have h0 := congrArg (fun w : Vec D => w (⟨0, by omega⟩ : Fin D)) h
      change (1 : ℝ) = 0 at h0
      exact one_ne_zero h0
    have h1 := congrArg (fun w : Vec D => w (⟨1, by omega⟩ : Fin D)) he
    change ‖v‖⁻¹ * coord o s = 0 at h1
    have ht : 0 < coord o s := by
      rw [geoCoord o hn s]
      exact Directional.Example.t_pos _
    exact (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hv)) ht).ne' h1

/-- Proposition 3.1. The block estimates and the unique accumulation point. -/
theorem scale_estimates (D : ℕ) (hD : 3 ≤ D) (o : OrderingOfWords) :
    (∀ n : ℕ, 2 ≤ n →
      (∀ s : Word n, (∀ k : ℕ, k < n → |digitTail o s k| ≤ 3 * delta n (k + 1)) ∧
        amp n ≤ code o s ∧ code o s ≤ 2 * amp n) ∧
      (∀ k : ℕ, 1 ≤ k → k < n → delta n (k + 1) / tau n ≤ (G ^ 2)⁻¹ * delta n k) ∧
      amp (n + 1) / tau (n + 1) = (G ^ 2)⁻¹ * amp n) ∧
    ∀ x : Vec D, AccPt x (Filter.principal (exampleSet D o)) ↔ x = raw D 0 0 := by
  exact ⟨fun n hn => ⟨fun s =>
    ⟨fun k _ => (abs_of_nonneg (geoDigitEstimate o hn s k).1).le.trans
      (geoDigitEstimate o hn s k).2, geoCodeEstimate o hn s⟩,
    fun k hk _ => geoDeltaStep hn hk, geoAmpStep hn⟩, geoAccumulation hD o⟩

/-- Normal form of a fixed quotient on any group of leaves, omitting poles. -/
def observed (a b c d : ℝ) (U : Set (ℝ × ℝ)) : Set ℝ :=
  {v | ∃ p ∈ U, c + d * p.1 ≠ 0 ∧ v = (a + b * p.1 + p.2) / (c + d * p.1)}

/-- The time of every coded leaf is strictly positive. -/
lemma geoLeafPos (o : OrderingOfWords) {p : ℝ × ℝ} (hp : p ∈ leafPairs o) : 0 < p.1 := by
  obtain ⟨n, hn, s, rfl⟩ := hp
  change 0 < coord o s
  rw [geoCoord o hn s]
  exact Directional.Example.t_pos _

/-- The time identifies a unique pair because the block intervals of integer
exponents are disjoint and the enumeration within each block is injective. -/
lemma geoSeparated (o : OrderingOfWords) {U : Set (ℝ × ℝ)} (hu : U ⊆ leafPairs o) :
    Directional.separated (fun p : U => p.val.1) := by
  intro i j hne
  obtain ⟨n, hn, s, hs⟩ := hu i.property
  obtain ⟨m, hm, w, hw⟩ := hu j.property
  let u : Directional.Example.GlobalLeaf :=
    ⟨⟨n, hn⟩, (Directional.Example.wordCode n).symm (o n s)⟩
  let v : Directional.Example.GlobalLeaf :=
    ⟨⟨m, hm⟩, (Directional.Example.wordCode m).symm (o m w)⟩
  let recover : Directional.Example.GlobalLeaf → ℝ × ℝ := fun p =>
    let t := (o p.1.val).symm (Directional.Example.wordCode p.1.val p.2)
    (coord o t, code o t)
  have hi : recover u = i.val := by simp [recover, u, hs]
  have hj : recover v = j.val := by simp [recover, v, hw]
  have hne' : u ≠ v := fun h => hne (Subtype.ext (hi.symm.trans ((congrArg recover h).trans hj)))
  have hti : i.val.1 = Directional.Example.timeOf u := by
    rw [hs]
    exact geoCoord o hn s
  have htj : j.val.1 = Directional.Example.timeOf v := by
    rw [hw]
    exact geoCoord o hm w
  change 1000000 * i.val.1 ≤ j.val.1 ∨ 1000000 * j.val.1 ≤ i.val.1
  rw [hti, htj]
  exact Directional.Example.timeOf_separated u v hne'

/-- Lemma 3.A. The same order-one annular constants work in every admissible group. -/
theorem first_order :
    ∃ K : ℕ, ∀ o : OrderingOfWords, ∀ U ⊆ leafPairs o, ∀ a b c d C B : ℝ,
      (c ≠ 0 ∨ d ≠ 0) →
      let W := c * (b + B) - d * (a + C)
      W ≠ 0 → (∀ p ∈ U,
        |p.2 - C - B * p.1| * max |c| (|d| * p.1) ≤ |W| * p.1 / 4) →
      Ann K 1 (observed a b c d U) := by
  refine ⟨3, ?_⟩
  intro o U hu a b c d C B _
  dsimp only
  intro hw herror
  let T : U → ℝ := fun i => i.val.1
  let e : U → ℝ := fun i => i.val.2 - C - B * T i
  have hh := Directional.actual_first_order_cover T e
    (fun i => geoLeafPos o (hu i.property)) (geoSeparated o hu)
    (a + C) (b + B) c d hw (fun i => herror _ i.property)
  apply geoAnnIff.mpr
  apply Directional.simpleCover_annOrder (by decide) (le_refl 3)
  apply Directional.simpleCover_mono hh
  rintro y ⟨p, hp, _, rfl⟩
  refine ⟨⟨p, hp⟩, ?_⟩
  dsimp only [e, T]
  ring

/-- Color each occupied annulus independently, reusing colors across annuli.
A center can be placed in every color because it lies in no annulus. -/
lemma geoSimpleCover {K : ℕ} {U : Set ℝ} (h : Ann K 1 U) :
    Directional.SimpleCover ((K + 1) * (K + 1)) U := by
  classical
  obtain ⟨P, a, hc, hp⟩ := Directional.annOrder_monoBound 1 (Nat.le_succ K) (geoAnnIff.mp h)
  have hz (i : Fin (K + 1)) (j : ℤ) :
      Directional.GapCover 0 (K + 1) (P i ∩ Directional.annulus (a i) j) :=
    Directional.gapCover_zero_of_encard (hp i j)
  choose R hR hcover using hz
  let Q (i k : Fin (K + 1)) : Set ℝ :=
    {x | x = a i ∨ ∃ j, x ∈ Directional.annulus (a i) j ∧ x ∈ R i j k}
  have hQ (i k : Fin (K + 1)) : Directional.SimplePart (Q i k) := by
    refine ⟨a i, fun j => ?_⟩
    have hsub : Q i k ∩ Directional.annulus (a i) j ⊆ R i j k := by
      rintro x ⟨he | ⟨j', hj', hx⟩, hj⟩
      · have hh : (2 : ℝ) ^ j ≤ |x - a i| := hj.1
        rw [he, sub_self, abs_zero] at hh
        exact False.elim ((not_lt_of_ge hh) (by positivity))
      · exact Directional.annulus_unique hj' hj ▸ hx
    have hsingle : (R i j k).Subsingleton := hR i j k
    exact fun _ hx _ hy => hsingle (hsub hx) (hsub hy)
  let E : Fin ((K + 1) * (K + 1)) ≃ Fin (K + 1) × Fin (K + 1) := finProdFinEquiv.symm
  refine ⟨fun l => Q (E l).1 (E l).2, fun l => hQ _ _, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hc hx)
  have hex : ∃ k, x ∈ Q i k := by
    by_cases he : x = a i
    · exact ⟨0, Or.inl he⟩
    obtain ⟨j, hj⟩ := Directional.annulus_exists (a i) x he
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover i j ⟨hi, hj⟩)
    exact ⟨k, Or.inr ⟨j, hj, hk⟩⟩
  obtain ⟨k, hk⟩ := hex
  exact mem_iUnion.mpr ⟨E.symm (i, k), by simpa only [Equiv.apply_symm_apply] using hk⟩

/-- The adjacent scale inequalities imply separation for arbitrary pairs of groups. -/
lemma geoGroupSeparated (Δ θ : ℕ → ℝ)
    (h : ∀ j, 0 < Δ j ∧ 0 < θ j ∧ θ j ≤ 1 ∧ Δ (j + 1) / θ (j + 1) ≤ Δ j / G ^ 2) :
    Directional.groupSeparated Δ θ := by
  have hmono : Antitone Δ := by
    apply antitone_nat_of_succ_le
    intro i
    have hh : Δ (i + 1) ≤ Δ (i + 1) / θ (i + 1) := by
      apply (le_div_iff₀ (h (i + 1)).2.1).mpr
      simpa using mul_le_mul_of_nonneg_left (h (i + 1)).2.2.1 (h (i + 1)).1.le
    exact hh.trans ((h i).2.2.2.trans
      (div_le_self (h i).1.le (by norm_num [G])))
  intro j k hjk
  cases k with
  | zero => omega
  | succ k =>
    exact (h k).2.2.2.trans (div_le_div_of_nonneg_right
      (hmono (show j ≤ k by omega)) (sq_nonneg G))

/-- Lemma 3.B. The groups share the affine reference and a uniform order-one bound.
Finite lists may be continued by empty groups. -/
theorem combine_groups (K : ℕ) :
    ∃ M : ℕ, ∀ o : OrderingOfWords, ∀ U : ℕ → Set (ℝ × ℝ), (∀ j, U j ⊆ leafPairs o) →
      ∀ a b c d C B : ℝ, (c ≠ 0 ∨ d ≠ 0) →
      (∀ j, Ann K 1 (observed a b c d (U j))) → ∀ Δ θ : ℕ → ℝ,
      (∀ j, 0 < Δ j ∧ 0 < θ j ∧ θ j ≤ 1 ∧ Δ (j + 1) / θ (j + 1) ≤ Δ j / G ^ 2) →
      (∀ j, ∀ p ∈ U j, θ j ≤ p.1 ∧ p.1 ≤ 1 ∧
        Δ j / 2 ≤ |p.2 - C - B * p.1| ∧ |p.2 - C - B * p.1| ≤ 2 * Δ j) →
      Ann M 2 (observed a b c d (⋃ j, U j)) := by
  classical
  let L := (K + 1) * (K + 1)
  let M := (1 + 1 + L) + (1 + 1 + L) + 1
  have hl : 1 ≤ L := Nat.succ_le_of_lt (by dsimp [L]; positivity)
  refine ⟨M, ?_⟩
  intro o U hU a b c d C B hcd hgroups Δ θ hscale hp
  let V : Set (ℝ × ℝ) := {p ∈ ⋃ j, U j | c + d * p.1 ≠ 0}
  have hmem : ∀ i : V, ∃ j, i.val ∈ U j := fun i => mem_iUnion.mp i.property.1
  choose g hg using hmem
  have hV : V ⊆ leafPairs o := fun p h => hU (g ⟨p, h⟩) (hg ⟨p, h⟩)
  let T : V → ℝ := fun i => i.val.1
  let e : V → ℝ := fun i => i.val.2 - C - B * T i
  let f : V → ℝ := fun i => (a + C + (b + B) * T i + e i) / (c + d * T i)
  have heq (i : V) : f i = (a + b * i.val.1 + i.val.2) / (c + d * i.val.1) := by
    dsimp only [f, e, T]
    ring
  have hsimple (j : ℕ) : Directional.SimpleCover L (f '' {i | g i = j}) := by
    apply Directional.simpleCover_mono (geoSimpleCover (hgroups j))
    rintro y ⟨i, hi, rfl⟩
    change g i = j at hi
    exact ⟨i.val, hi ▸ hg i, i.property.2, heq i⟩
  have hpoints (i : V) := hp (g i) i.val (hg i)
  have hcomb := Directional.actual_combine_groups T e g Δ θ (a + C) (b + B) c d hcd L hl
    (fun i => geoLeafPos o (hV i.property)) (fun i => (hpoints i).2.1)
    (geoSeparated o hV) (fun j => (hscale j).1)
    (fun j => ⟨(hscale j).2.1, (hscale j).2.2.1⟩) (geoGroupSeparated Δ θ hscale)
    (fun i => (hpoints i).1) (fun i => (hpoints i).2.2) hsimple
  apply geoAnnIff.mpr
  apply Directional.secondCover_annOrder (show 1 ≤ M by dsimp [M]; omega)
    (le_refl M) (show L ≤ M by dsimp [M]; omega)
  apply Directional.secondCover_mono hcomb
  rintro y ⟨p, hp', hne, rfl⟩
  exact ⟨⟨p, hp', hne⟩, heq ⟨p, hp', hne⟩⟩

/-- Corollary 3.2. The same set violates both reverse implications even for complete gaps. -/
theorem failure_of_2014 :
    ∃ K : ℕ, ∀ D : ℕ, 3 ≤ D → ∃ S : Set (Vec D),
      UnitSet S ∧ SectionAt S 2 K (1 / 2) ∧ Kakeya S ∧ BothUnbounded S := by
  obtain ⟨K, _, _, hex⟩ := counterexample
  refine ⟨K, ?_⟩
  intro D hD
  obtain ⟨S, hs, _, _, hcov, hk, _, hw⟩ := hex D hD
  refine ⟨S, hs, (coordinates_of_shadow S (by omega) hs).2 2 K (1 / 2)
    (by norm_num) (by norm_num) hcov, ?_, ?_⟩
  · obtain ⟨A, hA, δ, hδ, hm, ht, F, hF, hg⟩ := hk
    exact ⟨A, hA, δ, hδ, hm, ht, F, fun j => ⟨(hF j).1, by simp⟩, hg⟩
  · intro p hp t hstrong
    exact hw p hp.le t (main112_strong_restricted (by linarith : 0 < p) hstrong)

/-- Lemma 4.1. The scalar rank bound is independent of the set in the family. -/
theorem scalar_depth_bound (q K : ℕ) (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 2) :
    ∃ N : ℕ, ∀ U : Set ℝ, Ann K q U → scalarW η U ≤ (N : ℕ∞) + 1 := by
  obtain ⟨N,hN⟩ := Directional.actual_annOrder_scalar_bound hη hη' q K
  refine ⟨N,?_⟩
  intro U hu
  rw [r112ScalarWeightEq]
  exact (hN U (geoAnnIff.mp hu)).trans (le_add_of_nonneg_right (zero_le))

/-- Lemma 5.1. The coloring inequality includes empty sets and infinite ranks. -/
theorem weight_union (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 2) (h : Form D)
    (S T : Set (Vec D)) :
    weight η (S ∪ T) h ≤ weight η S h + weight η T h := by
  simp only [r112WeightEq]
  exact Directional.actual_weight_union h η S T

/-- Lemma 5.2 with the explicit depth of Remark 5.3, the same denominator and
leaves selected from the original witness. -/
theorem precision (η ε : ℝ) (he : 0 < ε) (heη : ε < η) (hη : η < 1 / 2)
    (n : ℕ) (S : Set (Vec D)) (h : Form D) :
    let B := max 1 ⌈2 * η / (ε * (1 - 2 * η))⌉₊
    ∀ N : ℕ, height B n ≤ N → ∀ u : Word N → Vec D, Tree η S h u →
      ∃ v : Word n → Vec D, Tree ε (Set.range u) h v := by
  intro B N hN u hu
  have ht : Tree η (Set.range u) h u :=
    ⟨fun s => ⟨⟨s,rfl⟩,(hu.1 s).2⟩,hu.2⟩
  have hw := (r112TreeIff η (Set.range u) h N).mp ⟨u,ht⟩
  rw [r112HeightEq] at hN
  exact (r112TreeIff ε (Set.range u) h n).mpr
    (Directional.actual_precision h (he.trans heη) hη he n _ (hw.truncate hN))

/-- A list of forms that are nonzero throughout the given set. -/
def Eligible (S : Set (Vec D)) (h : Fin m → Form D) : Prop :=
  ∀ i, ∀ u ∈ S, h i u ≠ 0

/-- The closed annulus in a quotient chart. -/
def annulus (S : Set (Vec D)) (g h : Form D) (r : ℝ) :=
  {u ∈ S | r ≤ |g u / h u| ∧ |g u / h u| ≤ 2 * r}

/-- Lemma 6.1. One nonzero dual vector avoids all the relative intervals
simultaneously and gives the stated annular covering number. -/
theorem simultaneous_selection (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 2)
    (S : Set (Vec D)) (hS : 0 ∉ S) (hm : 1 ≤ m) (hmD : m < D)
    (h : Fin m → Form D) (hel : Eligible S h) (H : Set (Set (Vec D)))
    (hH : ∀ T ∈ H, T.Finite ∧ T ⊆ S ∧ Submodule.span ℝ T = ⊤)
    (hsep : ∀ i, ¬ ∃ T₀ ∈ H, ∃ T₁ ∈ H, ∃ l : Form D,
      (∀ u ∈ T₀, |l u / h i u| ≤ η) ∧ (∀ u ∈ T₁, |l u / h i u - 1| ≤ η)) :
    ∃ g : Form D, g ≠ 0 ∧
      (∀ i, ∀ a : ℝ, a ≠ 0 → ∀ T ∈ H, ¬ T ⊆ {u | |g u / h i u - a| < η * |a| / 16}) ∧
      ∀ i, ∀ r : ℝ, 0 < r → Pieces (2 * ⌈128 / η⌉₊) (annulus S g (h i) r)
        (fun U => ∀ T ∈ H, ¬ T ⊆ U) := by
  classical
  let F : Set (Finset (Vec D)) := {T | (T : Set (Vec D)) ∈ H}
  have hF : ∀ T ∈ F, T.Nonempty ∧ Submodule.span ℝ (T : Set (Vec D)) = ⊤ := by
    intro T hT
    refine ⟨?_,(hH _ hT).2.2⟩
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    have hsp := (hH _ hT).2.2
    rw [he,Finset.coe_empty,Submodule.span_empty] at hsp
    letI : Nonempty (Fin D) := ⟨⟨0,by omega⟩⟩
    exact bot_ne_top hsp
  have hden : ∀ i T, T ∈ F → ∀ u ∈ T, h i u ≠ 0 :=
    fun i T ht u hu => hel i u ((hH _ ht).2.1 hu)
  have hno : ∀ i T₀ T₁, T₀ ∈ F → T₁ ∈ F → ∀ l : Form D,
      (∀ u ∈ T₀, |l u / h i u - 0| ≤ η) → (∀ u ∈ T₁, |l u / h i u - 1| ≤ η) → False := by
    intro i T₀ T₁ h₀ h₁ l hl₀ hl₁
    exact hsep i ⟨T₀,h₀,T₁,h₁,l,fun u hu => by simpa using hl₀ u hu,hl₁⟩
  obtain ⟨g,hg,hsel⟩ := Directional.actual_simultaneous_selection hmD h F hF hden hη hno
  have avoid : ∀ i, ∀ a : ℝ, a ≠ 0 → ∀ T ∈ H,
      ¬ T ⊆ {u | |g u / h i u - a| < η * |a| / 16} := by
    intro i a ha T hT hsub
    let ht := (hH T hT).1
    have he : (ht.toFinset : Set (Vec D)) = T := ht.coe_toFinset
    have hf : ht.toFinset ∈ F := by change (ht.toFinset : Set (Vec D)) ∈ H; rwa [he]
    obtain ⟨u,hu,hle⟩ := hsel i ht.toFinset hf a ha
    exact (not_lt_of_ge hle) (hsub (ht.mem_toFinset.mp hu))
  refine ⟨g,hg,avoid,?_⟩
  intro i r hr
  let N := ⌈128 / η⌉₊
  have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨c,hc,hcov⟩ := Directional.annulus_windows hη hr N hN (Nat.le_ceil _)
  rw [two_mul]
  refine ⟨fun j => {u ∈ annulus S g (h i) r | |g u / h i u - c j| < η * |c j| / 16},?_,?_⟩
  · intro j
    refine ⟨fun _ hu => hu.1,?_⟩
    intro T ht hsub
    exact avoid i (c j) (hc j) T ht (fun _ hu => (hsub hu).2)
  · intro u hu
    obtain ⟨j,hj⟩ := hcov (g u / h i u) hu.2.1 hu.2.2
    exact ⟨j,hu,hj⟩

/-- Corollary 6.2. The denominator whose rank drops may depend on the piece. -/
theorem rank_reduction (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 2)
    (S : Set (Vec D)) (hS : 0 ∉ S) (hspan : Submodule.span ℝ S = ⊤)
    (hm : 1 ≤ m) (hmD : m < D) (h : Fin m → Form D) (hel : Eligible S h)
    (hr : ∀ i, weight η S (h i) < ⊤) :
    ∃ g : Form D, g ≠ 0 ∧ ∀ i, ∀ r : ℝ, 0 < r →
      Pieces (2 * ⌈128 / η⌉₊) (annulus S g (h i) r)
        (fun U => Submodule.span ℝ U ≠ ⊤ ∨ ∃ j, weight η U (h j) < weight η S (h j)) := by
  classical
  let H : Set (Set (Vec D)) := {T | T.Finite ∧ T ⊆ S ∧ Submodule.span ℝ T = ⊤ ∧
    ∀ i, Directional.treeWeight (h i) η T = Directional.treeWeight (h i) η S}
  have hf (i : Fin m) : Directional.treeWeight (h i) η S ≠ ⊤ := by
    rw [← r112WeightEq]
    exact (hr i).ne
  have hSn : S.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn,Submodule.span_empty] at hspan
    letI : Nonempty (Fin D) := ⟨⟨0,by omega⟩⟩
    exact bot_ne_top hspan
  have hH : ∀ T ∈ H, T.Finite ∧ T ⊆ S ∧ Submodule.span ℝ T = ⊤ :=
    fun _ ht => ⟨ht.1,ht.2.1,ht.2.2.1⟩
  have hsep : ∀ i, ¬ ∃ T₀ ∈ H, ∃ T₁ ∈ H, ∃ l : Form D,
      (∀ u ∈ T₀, |l u / h i u| ≤ η) ∧ (∀ u ∈ T₁, |l u / h i u - 1| ≤ η) := by
    rintro i ⟨T₀,h₀,T₁,h₁,l,hl₀,hl₁⟩
    have he₀ : (h₀.1.toFinset : Set (Vec D)) = T₀ := h₀.1.coe_toFinset
    have he₁ : (h₁.1.toFinset : Set (Vec D)) = T₁ := h₁.1.coe_toFinset
    apply Directional.actual_rank_witness_no_separation h η S hf hel hSn i
      (T0 := h₀.1.toFinset) (T1 := h₁.1.toFinset)
      (by rw [he₀]; exact h₀.2.1) (by rw [he₁]; exact h₁.2.1)
      (by rw [he₀]; exact h₀.2.2.2 i) (by rw [he₁]; exact h₁.2.2.2 i) l
    · intro u hu
      simpa using hl₀ u (h₀.1.mem_toFinset.mp hu)
    · exact fun u hu => hl₁ u (h₁.1.mem_toFinset.mp hu)
  obtain ⟨g,hg,_,hcover⟩ := simultaneous_selection η hη hη' S hS hm hmD h hel H hH hsep
  refine ⟨g,hg,?_⟩
  intro i r hr
  obtain ⟨U,hU,hcov⟩ := hcover i r hr
  refine ⟨U,?_,hcov⟩
  intro j
  refine ⟨(hU j).1,?_⟩
  have hsub : U j ⊆ S := fun _ hu => ((hU j).1 hu).1
  by_cases hsp : Submodule.span ℝ (U j) = ⊤
  · right
    simp only [r112WeightEq]
    by_contra hn
    have he (k : Fin m) : Directional.treeWeight (h k) η (U j) =
        Directional.treeWeight (h k) η S :=
      le_antisymm (Directional.treeWeight_mono hsub) (le_of_not_gt (fun ht => hn ⟨k,ht⟩))
    obtain ⟨T,hT,hTs,hTe⟩ := Directional.actual_simultaneous_finite_witness h η (U j)
      (fun k => by rw [he]; exact hf k)
    exact (hU j).2 (T : Set (Vec D))
      ⟨T.finite_toSet,hT.trans hsub,hTs.trans hsp,fun k => (hTe k).trans (he k)⟩ hT
  · exact Or.inl hsp

/-- A pair slice with exactly the half-open dyadic convention in Definition 6.3. -/
def slice (S : Set (Vec D)) (T : Vec D →ₗ[ℝ] Vec m) (i j : Fin m) (l : ℤ) :=
  {u ∈ S | T u i ≠ 0 ∧ (2 : ℝ) ^ l < |T u j / T u i| ∧ |T u j / T u i| ≤ 2 ^ (l + 1)}

/-- Definition 6.3. A basis on a containing subspace is represented by its linear
coordinate isomorphism, extended to the ambient space. The orthogonal version
requires that the restriction to the chosen subspace preserve Euclidean norms. -/
def Complexity (orthogonal : Bool) : ℕ → Set (Vec D) → Prop
  | 0, S => ∀ u ∈ S, ∀ v ∈ S, ∃ a : ℝ, a ≠ 0 ∧ v = a • u
  | b + 1, S =>
    (∃ U V : Set (Vec D), S = U ∪ V ∧ Complexity orthogonal b U ∧ Complexity orthogonal b V) ∨
    ∃ W : Submodule ℝ (Vec D), S ⊆ (W : Set (Vec D)) ∧ ∃ m : ℕ, 2 ≤ m ∧
      ∃ T : Vec D →ₗ[ℝ] Vec m, Function.Bijective (fun x : W => T x) ∧
        (orthogonal = true → ∀ x : W, ‖T x‖ = ‖x‖) ∧
        (∀ i, Complexity orthogonal b {u ∈ S | T u i = 0}) ∧
        ∀ i j : Fin m, i < j → ∀ l : ℤ, Complexity orthogonal b (slice S T i j l)

/-- Duplicating a set as both terms of a binary union adds one unit of cost. -/
lemma r112Widen {b : ℕ} {S : Set (Vec D)} (h : Complexity false b S) :
    Complexity false (b+1) S := by
  rw [Complexity]
  exact Or.inl ⟨S,S,by simp,h,h⟩

/-- An axis of nonzero vectors has every nonnegative complexity bound. -/
lemma r112AxisCost (b : ℕ) {S : Set (Vec D)} (h : Complexity false 0 S) :
    Complexity false b S := by
  induction b with
  | zero => exact h
  | succ b ih => exact r112Widen ih

/-- Interpret a recursive complexity certificate in a containing subspace of
the fixed ambient space. Linear images compose with the embedding at zero cost.
For a slice, a linear left inverse extends the coordinate map to the ambient space. -/
lemma r112ImageComplexity {d b : ℕ} {S : Set (Vec d)}
    (h : Directional.Complexity d b S) :
    ∀ A : Vec d →ₗ[ℝ] Vec D, Function.Injective A → 0 ∉ S →
      Complexity false b (A '' S) := by
  induction h with
  | @axis d b S w hw =>
    intro A hA hS
    apply r112AxisCost b
    rw [Complexity]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    obtain ⟨a,ha⟩ := hw x hx
    obtain ⟨c,hc⟩ := hw y hy
    have hna : a ≠ 0 := by
      intro hz
      rw [hz,zero_smul] at ha
      exact hS (ha ▸ hx)
    have hnc : c ≠ 0 := by
      intro hz
      rw [hz,zero_smul] at hc
      exact hS (hc ▸ hy)
    exact ⟨c / a,div_ne_zero hnc hna,by
      rw [ha,hc,map_smul,map_smul,smul_smul,div_mul_cancel₀ _ hna]⟩
  | @widen d b S h ih =>
    intro A hA hS
    exact r112Widen (ih A hA hS)
  | @union d b S T hS hT ihS ihT =>
    intro A hA hn
    rw [Complexity]
    exact Or.inl ⟨A '' S,A '' T,Set.image_union _ _ _,
      ihS A hA (fun hx => hn (Or.inl hx)),ihT A hA (fun hx => hn (Or.inr hx))⟩
  | @linearImage d k b B hB S hS ih =>
    intro A hA hn
    rw [Set.image_image]
    exact ih (A.comp B) (hA.comp hB) (fun hx => hn ⟨0,hx,map_zero B⟩)
  | @slice d b hd U S hz hs ihz ihs =>
    intro A hA hn
    obtain ⟨B,hB⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hA)
    let T : Vec D →ₗ[ℝ] Vec d := U.toLinearMap.comp B
    have hT (x : Vec d) : T (A x) = U x := by
      have hh : B (A x) = x := LinearMap.congr_fun hB x
      exact congrArg U hh
    have hbij : Function.Bijective (fun x : LinearMap.range A => T x) := by
      constructor
      · intro x y he
        obtain ⟨u,hu⟩ := LinearMap.mem_range.mp x.property
        obtain ⟨v,hv⟩ := LinearMap.mem_range.mp y.property
        change T x.val = T y.val at he
        rw [← hu,← hv,hT,hT] at he
        exact Subtype.ext (hu.symm.trans ((congrArg A (U.injective he)).trans hv))
      · intro y
        exact ⟨⟨A (U.symm y),LinearMap.mem_range_self A _⟩,
          (hT _).trans (U.apply_symm_apply y)⟩
    have him (P : Vec d → Prop) (Q : Vec D → Prop) (he : ∀ x, Q (A x) ↔ P x) :
        {y ∈ A '' S | Q y} = A '' {x ∈ S | P x} := by
      ext y
      constructor
      · rintro ⟨⟨x,hx,rfl⟩,hq⟩
        exact ⟨x,⟨hx,(he x).mp hq⟩,rfl⟩
      · rintro ⟨x,⟨hx,hp⟩,rfl⟩
        exact ⟨⟨x,hx,rfl⟩,(he x).mpr hp⟩
    rw [Complexity]
    refine Or.inr ⟨LinearMap.range A,?_,d,hd,T,hbij,by simp,?_,?_⟩
    · rintro _ ⟨x,_,rfl⟩
      exact LinearMap.mem_range_self A x
    · intro i
      rw [him (fun x => U x i = 0) (fun y => T y i = 0) (fun x => by rw [hT])]
      exact ihz i A hA (fun hx => hn hx.1)
    · intro i j hij l
      unfold slice
      rw [him (fun x => U x i ≠ 0 ∧ (2 : ℝ) ^ l < |U x j / U x i| ∧
          |U x j / U x i| ≤ 2 ^ (l+1))
        (fun y => T y i ≠ 0 ∧ (2 : ℝ) ^ l < |T y j / T y i| ∧ |T y j / T y i| ≤ 2 ^ (l+1))
        (fun x => by rw [hT])]
      exact ihs i j hij l A hA (fun hx => hn hx.1)

/-- Proposition 6.4. The complexity bound depends only on the dimension, rank and tolerance. -/
theorem bounded_complexity (D R : ℕ) (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 2) :
    ∃ b : ℕ, ∀ S : Set (Vec D), 0 ∉ S → rankW η S ≤ (R : ℕ∞) + 1 → Complexity false b S := by
  obtain ⟨b,hb⟩ := Directional.actual_finite_complexity hη (R+1) D
  refine ⟨b,?_⟩
  intro S hn h
  rw [r112RankEq] at h
  have hR : Directional.adaptiveWeight η S ≤ ((R+1:ℕ) : ℕ∞) := by
    simpa only [Nat.cast_add,Nat.cast_one] using h
  have H := r112ImageComplexity (D := D) (hb S hR) (LinearMap.id : Vec D →ₗ[ℝ] Vec D)
    (fun _ _ he => he) hn
  simpa using H

/-- The unit period used throughout Section 7. -/
abbrev PhaseCircle := AddCircle (1 : ℝ)

/-- Positivity of the chosen period. -/
local instance unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- An internal vertex consists of its depth and the preceding word. -/
abbrev Vertex (n : ℕ) := Σ i : Fin n, Word i.val

/-- Product of unit circles indexed by all internal vertices. -/
abbrev PhaseSpace (n : ℕ) := Vertex n → PhaseCircle

/-- Independent normalized Haar coordinates. -/
def phaseLaw (n : ℕ) : Measure (PhaseSpace n) :=
  Measure.pi (fun _ : Vertex n => AddCircle.haarAddCircle (T := 1))

/-- The vertex visited before a digit is read. -/
def nodeAt (s : Word n) (i : Fin n) : Vertex n :=
  ⟨i, fun j => s ⟨j.val, lt_trans j.isLt i.isLt⟩⟩

/-- The open circle arc for a given edge, shortened at both ends by e. -/
def arc (e : ℝ) (i : Fin 2) : Set PhaseCircle :=
  (fun t : ℝ => (t : PhaseCircle)) ''
    Ioo ((i.val : ℝ) / 2 + e) (((i.val : ℝ) + 1) / 2 - e)

/-- A surviving continuation below prefix v, imposing no tests on its ancestors. -/
def survives (n : ℕ) (v : List (Fin 2)) (e x : ℝ) : Set (PhaseSpace n) :=
  {U | ∃ s : Word n, (List.ofFn s).take v.length = v ∧
    ∀ i : Fin n, v.length ≤ i.val →
      U (nodeAt s i) - ((((s i).val : ℝ) * x : ℝ) : PhaseCircle) ∈ arc e (s i)}

/-- Probability that both outgoing edges at one vertex are open. -/
def overlap (e x : ℝ) : ℝ :=
  (AddCircle.haarAddCircle (T := 1)).real
    (arc e 0 ∩ {u | u - (x : PhaseCircle) ∈ arc e 1})

lemma s7edge (e x : ℝ) (b : Fin 2) (u : PhaseCircle) :
    u - (((b.val : ℝ) * x : ℝ) : PhaseCircle) ∈ arc e b ↔
      u ∈ Directional.edgeArc e x (decide (b = 1)) := by
  fin_cases b <;> norm_num [arc, Directional.edgeArc, Directional.phaseArc]

/-- Both models use the same intersection of two translated arcs. -/
lemma s7overlap (e x : ℝ) : overlap e x = Directional.edgeOverlap e x := by
  unfold overlap Directional.edgeOverlap
  rw [← Directional.haar_circle_volume_eq, measureReal_def]
  norm_num [arc, Directional.edgeArc, Directional.phaseArc]

/-- A coordinate projection has normalized circle measure. -/
lemma s7marginal (j : Vertex n) {E : Set PhaseCircle} (he : MeasurableSet E) :
    phaseLaw n ((fun U : PhaseSpace n => U j) ⁻¹' E) = volume E := by
  rw [Directional.haar_circle_volume_eq]
  exact (measurePreserving_eval
    (fun _ : Vertex n => AddCircle.haarAddCircle (T := 1)) j).measure_preimage
      he.nullMeasurableSet

/-- Survival is open because each witnessing word imposes finitely many open tests. -/
lemma s7open (n : ℕ) (v : List (Fin 2)) (e x : ℝ) : IsOpen (survives n v e x) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro U ⟨s, hs, ht⟩
  have h : ∀ᶠ W in 𝓝 U, ∀ i : Fin n, v.length ≤ i.val →
      W (nodeAt s i) ∈ Directional.edgeArc e x (decide (s i = 1)) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : v.length ≤ i.val
    · have hc : Continuous (fun W : PhaseSpace n => W (nodeAt s i)) := continuous_apply _
      have hp : ∀ᶠ W in 𝓝 U, W (nodeAt s i) ∈ Directional.edgeArc e x (decide (s i = 1)) :=
        ((Directional.edgeArc_open e x (decide (s i = 1))).preimage hc).mem_nhds (x := U)
          ((s7edge e x _ _).mp (ht i hi))
      exact hp.mono fun _ hw _ => hw
    · exact Eventually.of_forall fun _ h' => (hi h').elim
  exact h.mono fun W hw => ⟨s, hs, fun i hi => (s7edge e x _ _).mpr (hw i hi)⟩

/-- Coordinates that can be visited below this prefix, including its root. -/
def s7cut (n : ℕ) (v : List (Fin 2)) : Set (Vertex n) :=
  {j | v.length ≤ j.1.val ∧ (List.ofFn j.2).take v.length = v}

/-- Agreement on the specified coordinates suffices to preserve an event. -/
def s7uses (S : Set (Vertex n)) (A : Set (PhaseSpace n)) : Prop :=
  ∀ U W : PhaseSpace n, (∀ i ∈ S, U i = W i) → U ∈ A → W ∈ A

/-- The list at the visited vertex is the corresponding initial segment. -/
lemma s7node (s : Word n) (i : Fin n) : List.ofFn (nodeAt s i).2 = (List.ofFn s).take i.val := by
  apply List.ext_getElem
  · simp [nodeAt, min_eq_left i.isLt.le]
  · intro j h h'
    simp [nodeAt]

/-- Survival ignores all vertices outside the subtree. -/
lemma s7uses_cut (n : ℕ) (v : List (Fin 2)) (e x : ℝ) :
    s7uses (s7cut n v) (survives n v e x) := by
  rintro U W h ⟨s, hs, ht⟩
  refine ⟨s, hs, fun i hi => ?_⟩
  have hj : nodeAt s i ∈ s7cut n v :=
    ⟨hi, by rw [s7node, List.take_take, min_eq_left hi, hs]⟩
  rw [← h _ hj]
  exact ht i hi

/-- An event depending on a coordinate block is the pullback of a measurable event there. -/
lemma s7block {S : Set (Vertex n)} {A : Set (PhaseSpace n)}
    (ha : MeasurableSet A) (hs : s7uses S A) :
    ∃ B : Set (S → PhaseCircle), MeasurableSet B ∧
      (fun (U : PhaseSpace n) (i : S) => U i.val) ⁻¹' B = A := by
  classical
  let f : (S → PhaseCircle) → PhaseSpace n := fun w i => if hi : i ∈ S then w ⟨i, hi⟩ else 0
  have hf : Measurable f := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i ∈ S
    · simp only [f, dif_pos hi]
      exact measurable_pi_apply _
    · simp only [f, dif_neg hi]
      exact measurable_const
  refine ⟨f ⁻¹' A, ha.preimage hf, ?_⟩
  ext U
  have he (i : Vertex n) (hi : i ∈ S) : f (fun j : S => U j.val) i = U i := by simp [f, hi]
  exact ⟨hs _ _ he, hs _ _ (fun i hi => (he i hi).symm)⟩

/-- Product Haar measure makes disjoint coordinate blocks independent. -/
lemma s7indep {S T : Set (Vertex n)} {A B : Set (PhaseSpace n)} (hd : Disjoint S T)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hs : s7uses S A) (ht : s7uses T B) :
    (phaseLaw n).real (A ∩ B) = (phaseLaw n).real A * (phaseLaw n).real B := by
  classical
  have hf : ProbabilityTheory.iIndepFun (fun (i : Vertex n) (U : PhaseSpace n) => U i)
      (phaseLaw n) := ProbabilityTheory.iIndepFun_pi
        (μ := fun _ : Vertex n => AddCircle.haarAddCircle (T := 1))
        (X := fun _ => id) (fun _ => aemeasurable_id)
  have h := hf.indepFun_set S T hd (fun i => measurable_pi_apply i)
  obtain ⟨A', ha', ea⟩ := s7block ha hs
  obtain ⟨B', hb', eb⟩ := s7block hb ht
  have he := h.measure_inter_preimage_eq_mul A' B' ha' hb'
  rw [ea, eb] at he
  simp only [measureReal_def, he, ENNReal.toReal_mul]

/-- The digit after a prefix specifies exactly one of the two children. -/
lemma s7next (s : Word n) (v : List (Fin 2)) (hv : v.length < n) (b : Fin 2) :
    (List.ofFn s).take (v ++ [b]).length = v ++ [b] ↔
      (List.ofFn s).take v.length = v ∧ s ⟨v.length, hv⟩ = b := by
  rw [List.length_append, List.length_singleton, List.take_add_one,
    List.getElem?_eq_getElem (by simpa using hv), List.getElem_ofFn]
  change (List.ofFn s).take v.length ++ [s ⟨v.length, hv⟩] = v ++ [b] ↔ _
  constructor
  · intro h
    simpa [List.reverse_append, and_comm] using congrArg List.reverse h
  · rintro ⟨h, h'⟩
    rw [h, h']

/-- The root test and the remaining tests split at the first digit after the prefix. -/
lemma s7split (v : List (Fin 2)) (hv : v.length < n) (e x : ℝ) :
    let j : Vertex n := ⟨⟨v.length, hv⟩, v.get⟩
    let E := fun b => (fun U : PhaseSpace n => U j) ⁻¹' Directional.edgeArc e x b
    survives n v e x =
      (E false ∩ survives n (v ++ [0]) e x) ∪ (E true ∩ survives n (v ++ [1]) e x) := by
  let i : Fin n := ⟨v.length, hv⟩
  let j : Vertex n := ⟨i, v.get⟩
  have hnode (s : Word n) (hs : (List.ofFn s).take v.length = v) : nodeAt s i = j := by
    have h : (nodeAt s i).2 = v.get := List.ofFn_injective
      ((s7node s i).trans (hs.trans (List.ofFn_get v).symm))
    exact congrArg (fun w : Word i.val => (⟨i, w⟩ : Vertex n)) h
  ext U
  have child (b : Fin 2) (s : Word n) (hs : (List.ofFn s).take v.length = v)
      (ht : ∀ k : Fin n, v.length ≤ k.val →
        U (nodeAt s k) - ((((s k).val : ℝ) * x : ℝ) : PhaseCircle) ∈ arc e (s k))
      (hb : s i = b) :
      U j ∈ Directional.edgeArc e x (decide (b = 1)) ∧ U ∈ survives n (v ++ [b]) e x := by
    have h := (s7edge e x _ _).mp (ht i le_rfl)
    rw [hnode s hs, hb] at h
    exact ⟨h, s, (s7next s v hv b).mpr ⟨hs, hb⟩,
      fun k hk => ht k (by simp only [List.length_append, List.length_singleton] at hk; omega)⟩
  have parent (b : Fin 2) (hh : U j ∈ Directional.edgeArc e x (decide (b = 1)))
      (hc : U ∈ survives n (v ++ [b]) e x) : U ∈ survives n v e x := by
    obtain ⟨s, hs, ht⟩ := hc
    obtain ⟨hp, hb⟩ := (s7next s v hv b).mp hs
    refine ⟨s, hp, fun k hk => ?_⟩
    rcases eq_or_lt_of_le hk with he | he
    · have heq : k = i := Fin.ext he.symm
      subst k
      apply (s7edge e x _ _).mpr
      rw [hnode s hp, show s i = b from hb]
      exact hh
    · exact ht k (by simp only [List.length_append, List.length_singleton]; omega)
  constructor
  · rintro ⟨s, hs, ht⟩
    have hb : s i = 0 ∨ s i = 1 := by omega
    exact hb.imp (child 0 s hs ht) (child 1 s hs ht)
  · rintro (⟨h, hl⟩ | ⟨h, hr⟩)
    · exact parent 0 h hl
    · exact parent 1 h hr

/-- A root coordinate is independent of any event downstream of it. -/
lemma s7root_mul (j : Vertex n) {T : Set (Vertex n)} (hd : j ∉ T)
    {E : Set PhaseCircle} (he : MeasurableSet E)
    {A : Set (PhaseSpace n)} (ha : MeasurableSet A) (ht : s7uses T A) :
    (phaseLaw n).real (((fun U : PhaseSpace n => U j) ⁻¹' E) ∩ A) =
      volume.real E * (phaseLaw n).real A := by
  have hu : s7uses {j} ((fun U : PhaseSpace n => U j) ⁻¹' E) := by
    intro U W h hw
    change W j ∈ E
    rw [← h j rfl]
    exact hw
  rw [s7indep (Set.disjoint_singleton_left.mpr hd) (he.preimage (measurable_pi_apply j))
    ha hu ht, measureReal_def, s7marginal j he] <;> rfl

/-- Lemma 7.1. The parent probability from the two actual child continuation
probabilities and the exact overlap bounds in the early half-period. -/
theorem parent_survival (n : ℕ) (v : List (Fin 2)) (hv : v.length < n)
    (e x : ℝ) (he : 0 ≤ e) (he' : e < 1 / 4) :
    let A := (phaseLaw n).real (survives n (v ++ [0]) e x)
    let B := (phaseLaw n).real (survives n (v ++ [1]) e x)
    (phaseLaw n).real (survives n v e x) = (1 / 2 - 2 * e) * (A + B) - overlap e x * A * B ∧
    (0 < x → x < 1 / 2 → overlap 0 x = x ∧ 0 ≤ overlap e x ∧ overlap e x ≤ x) := by
  classical
  letI : IsProbabilityMeasure (phaseLaw n) := by unfold phaseLaw; infer_instance
  let j : Vertex n := ⟨⟨v.length, hv⟩, v.get⟩
  let E := fun b => (fun U : PhaseSpace n => U j) ⁻¹' Directional.edgeArc e x b
  let L := survives n (v ++ [0]) e x
  let R := survives n (v ++ [1]) e x
  let S := s7cut n (v ++ [0])
  let T := s7cut n (v ++ [1])
  have hs : j ∉ S := by simp [S, s7cut, j]
  have ht : j ∉ T := by simp [T, s7cut, j]
  have hd : Disjoint S T := by
    apply Set.disjoint_left.mpr
    intro i h i'
    have h0 : (List.ofFn i.2).take (v ++ [0]).length = v ++ [0] := h.2
    have h1 : (List.ofFn i.2).take (v ++ [1]).length = v ++ [1] := i'.2
    simp only [List.length_append, List.length_singleton] at h0 h1
    have heq := h0.symm.trans h1
    simp at heq
  have hl : MeasurableSet L := (s7open _ _ _ _).measurableSet
  have hr : MeasurableSet R := (s7open _ _ _ _).measurableSet
  have ul : s7uses S L := s7uses_cut _ _ _ _
  have ur : s7uses T R := s7uses_cut _ _ _ _
  have uu : s7uses (S ∪ T) (L ∩ R) := by
    intro U W h hu
    exact ⟨ul U W (fun i hi => h i (.inl hi)) hu.1, ur U W (fun i hi => h i (.inr hi)) hu.2⟩
  have hm (b : Bool) := (Directional.edgeArc_open e x b).measurableSet
  have h0 : (phaseLaw n).real (E false ∩ L) = (1/2 - 2*e) * (phaseLaw n).real L := by
    rw [← Directional.edgeArc_mass_real (x := x) he he' false]
    exact s7root_mul j hs (hm false) hl ul
  have h1 : (phaseLaw n).real (E true ∩ R) = (1/2 - 2*e) * (phaseLaw n).real R := by
    rw [← Directional.edgeArc_mass_real (x := x) he he' true]
    exact s7root_mul j ht (hm true) hr ur
  have hi : (phaseLaw n).real ((E false ∩ L) ∩ (E true ∩ R)) =
      overlap e x * ((phaseLaw n).real L * (phaseLaw n).real R) := by
    rw [show (E false ∩ L) ∩ (E true ∩ R) = (E false ∩ E true) ∩ (L ∩ R) by
      ext; simp only [mem_inter_iff]; tauto, ← s7indep hd hl hr ul ur, s7overlap]
    exact s7root_mul j (show j ∉ S ∪ T from fun h => h.elim hs ht)
      ((hm false).inter (hm true)) (hl.inter hr) uu
  constructor
  · have hb : MeasurableSet (E true ∩ R) := ((hm true).preimage (measurable_pi_apply j)).inter hr
    have H := measureReal_union_add_inter (μ := phaseLaw n) (s := E false ∩ L) hb
    rw [hi, h0, h1] at H
    rw [s7split v hv e x]
    change (phaseLaw n).real ((E false ∩ L) ∪ (E true ∩ R)) =
      (1/2 - 2*e) * ((phaseLaw n).real L + (phaseLaw n).real R) -
        overlap e x * (phaseLaw n).real L * (phaseLaw n).real R
    linear_combination H
  · intro hx hx'
    rw [s7overlap, s7overlap]
    exact ⟨Directional.edgeOverlap_zero hx hx', Directional.edgeOverlap_bound he hx hx'⟩

/-- Nonresonance of the transverse frequencies over the integers. -/
def Nonresonant (ξ : Vertex n → Vec m) : Prop :=
  ∀ k : Vertex n → ℤ, k ≠ 0 → (∑ v, (k v : ℝ) • ξ v) ≠ 0

/-- The phase coefficients from (7.2)–(7.4). Retain the numerator at each
internal vertex of the depth-n tree and use the same denominator as time.
The original transverse vectors are perturbed inside the open balls of (7.4). -/
def PhaseFromTree (a : Vertex n → ℝ) (ξ : Vertex n → Vec m) : Prop :=
  ∃ (S : Set (Vec (m + 1))) (u : Word n → Vec (m + 1))
    (h : Form (m + 1)) (l : Vertex n → Form (m + 1))
    (T : Vec (m + 1) ≃ₗ[ℝ] (ℝ × Vec m)) (ξ₀ : Vertex n → Vec m),
    0 ∉ S ∧ (∀ s, u s ∈ S ∧ h (u s) ≠ 0) ∧
    (∀ s : Word n, ∀ i : Fin n,
      |l (nodeAt s i) (u s) / h (u s) - ((s i).val : ℝ)| ≤ 1 / (400 * n : ℝ)) ∧
    (∀ z, (T z).1 = h z) ∧
    (∀ v, ∀ x : ℝ, ∀ y : Vec m, l v (T.symm (x, y)) = a v * x + ⟪ξ₀ v, y⟫_ℝ) ∧
    let w := fun s : Word n => (h (u s))⁻¹ • (T (u s)).2
    let W := ⨆ s : Word n, ‖w s‖
    ∀ v, ξ v ∈ Metric.ball (ξ₀ v) (1 / (400 * (n : ℝ) * (1 + W)))

/-- The joint phase map at fixed time x. -/
def phase (a : Vertex n → ℝ) (ξ : Vertex n → Vec m) (x : ℝ) (y : Vec m) : PhaseSpace n :=
  fun v => ((a v * x + ⟪ξ v, y⟫_ℝ : ℝ) : PhaseCircle)

/-- The open transverse cube of half-side R. -/
def box (m : ℕ) (R : ℝ) : Set (Vec m) := {y | ∀ j, |y j| < R}

lemma s7boundary (n : ℕ) (v : List (Fin 2)) (e x : ℝ) :
    phaseLaw n (frontier (survives n v e x)) = 0 := by
  let B := fun (i : Vertex n) (b : Bool) =>
    (fun U : PhaseSpace n => U i) ⁻¹' frontier (Directional.edgeArc e x b)
  have hnull : phaseLaw n (⋃ i, ⋃ b, B i b) = 0 := by
    refine measure_iUnion_null fun i => measure_iUnion_null fun b => ?_
    unfold B
    rw [s7marginal i isClosed_frontier.measurableSet]
    exact Directional.edgeArc_frontier_null e x b
  apply measure_mono_null _ hnull
  intro U hU
  by_contra hbad
  have h : ∀ᶠ W in 𝓝 U, ∀ i : Vertex n, ∀ b : Bool,
      W i ∈ Directional.edgeArc e x b → U i ∈ Directional.edgeArc e x b := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun b => ?_
    by_cases hm : U i ∈ Directional.edgeArc e x b
    · exact Eventually.of_forall fun _ _ => hm
    have hcl : U i ∉ closure (Directional.edgeArc e x b) := by
      intro hc
      exact hbad (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨b, hc, fun hi => hm (interior_subset hi)⟩⟩)
    have hcont : Continuous (fun W : PhaseSpace n => W i) := continuous_apply _
    have hn : ∀ᶠ W in 𝓝 U, W i ∉ closure (Directional.edgeArc e x b) :=
      (((isClosed_closure (s := Directional.edgeArc e x b)).isOpen_compl).preimage hcont).mem_nhds (x := U) hcl
    exact hn.mono fun _ hw hw' => (hw (subset_closure hw')).elim
  obtain ⟨W, ⟨s, hs, ht⟩, hw⟩ := ((mem_closure_iff_frequently.mp hU.1).and_eventually h).exists
  apply hU.2
  rw [(s7open n v e x).interior_eq]
  exact ⟨s, hs, fun i hi => (s7edge e x _ _).mpr
    (hw _ _ ((s7edge e x _ _).mp (ht i hi)))⟩

/-- The product of normalized volume measures is precisely the stated phase law. -/
lemma s7haar (n : ℕ) :
    (Directional.torusHaar : ProbabilityMeasure (PhaseSpace n)).toMeasure = phaseLaw n := by
  change Measure.pi (fun _ : Vertex n => (volume : Measure PhaseCircle)) = _
  simp only [Directional.haar_circle_volume_eq, phaseLaw]

/-- The Euclidean dot product agrees with the sum of products in transverse coordinates. -/
lemma s7phase (a : Vertex n → ℝ) (ξ : Vertex n → Vec m) (x : ℝ) :
    Directional.phaseLinearMap a (fun v j => ξ v j) x =
      fun y : Fin m → ℝ => phase a ξ x (WithLp.toLp 2 y) := by
  funext y v
  simp [Directional.phaseLinearMap, phase, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- Coordinate identification of the transverse cubes. -/
lemma s7box (m : ℕ) (R : ℝ) :
    (WithLp.toLp 2 : (Fin m → ℝ) → Vec m) ⁻¹' box m R = Directional.actualBox m R := by
  ext y
  simp [box, Directional.actualBox, Directional.cube1D, Set.mem_pi, abs_lt]

/-- Normalized integrals under the phase pushforward in Euclidean coordinates. -/
lemma s7test (a : Vertex n → ℝ) (ξ : Vertex n → Vec m) (x : ℝ) (g : PhaseSpace n → ℝ)
    (hg : Continuous g) {R : ℝ} (hR : 0 < R) :
    (∫ z, g z ∂(Directional.phasePush a (fun v j => ξ v j) x R).toMeasure) =
      (∫ y in box m R, g (phase a ξ x y)) / volume.real (box m R) := by
  have hp := PiLp.volume_preserving_toLp (Fin m)
  have he : MeasurableEmbedding (WithLp.toLp 2 : (Fin m → ℝ) → Vec m) :=
    (MeasurableEquiv.toLp 2 _).measurableEmbedding
  change (∫ z, g z ∂(Directional.boxLaw m R).map
    (Directional.phaseLinearMap a (fun v j => ξ v j) x)) = _
  rw [integral_map (Directional.phaseLinearMap_continuous _ _ _).aemeasurable
      hg.aestronglyMeasurable, Directional.actualBoxLaw_eq hR, integral_smul_measure,
      ENNReal.toReal_inv, smul_eq_mul, div_eq_inv_mul, measureReal_def,
      ← hp.measure_preimage_emb he (box m R),
      ← hp.setIntegral_preimage_emb he (fun y => g (phase a ξ x y)) (box m R),
      s7box, s7phase]

/-- Event probabilities under the phase pushforward in Euclidean coordinates. -/
lemma s7event (a : Vertex n → ℝ) (ξ : Vertex n → Vec m) (x : ℝ)
    {E : Set (PhaseSpace n)} (hE : MeasurableSet E) {R : ℝ} (hR : 0 < R) :
    (Directional.phasePush a (fun v j => ξ v j) x R).toMeasure.real E =
      volume.real (box m R ∩ (phase a ξ x ⁻¹' E)) / volume.real (box m R) := by
  have hp := PiLp.volume_preserving_toLp (Fin m)
  have he : MeasurableEmbedding (WithLp.toLp 2 : (Fin m → ℝ) → Vec m) :=
    (MeasurableEquiv.toLp 2 _).measurableEmbedding
  have hm := (Directional.phaseLinearMap_continuous a (fun v j => ξ v j) x).measurable
  change ((Directional.boxLaw m R).map (Directional.phaseLinearMap a
    (fun v j => ξ v j) x)).real E = _
  simp only [measureReal_def]
  rw [Measure.map_apply hm hE, Directional.actualBoxLaw_eq hR, Measure.smul_apply,
    smul_eq_mul, Measure.restrict_apply (hE.preimage hm), ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_inv_mul, ← hp.measure_preimage_emb he (box m R),
    ← hp.measure_preimage_emb he (box m R ∩ (phase a ξ x ⁻¹' E)), preimage_inter,
    s7box, s7phase, inter_comm] <;> rfl

/-- Lemma 7.3. Weak convergence tested by all continuous functions on the compact
torus, together with convergence on the actual accessibility events. -/
theorem phase_equidistribution (hm : 1 ≤ m) (hn : 2 ≤ n)
    (a : Vertex n → ℝ) (ξ : Vertex n → Vec m) (htree : PhaseFromTree a ξ)
    (hξ : Nonresonant ξ) (x : ℝ) :
    (∀ g : PhaseSpace n → ℝ, Continuous g →
      Tendsto (fun R => (∫ y in box m R, g (phase a ξ x y)) / volume.real (box m R))
        atTop (𝓝 (∫ U, g U ∂phaseLaw n))) ∧
    ∀ e : ℝ, 0 ≤ e → e < 1 / 4 →
      Tendsto (fun R => volume.real (box m R ∩ (phase a ξ x ⁻¹' survives n [] e x)) /
        volume.real (box m R)) atTop (𝓝 ((phaseLaw n).real (survives n [] e x))) := by
  classical
  obtain ⟨S, u, h, l, T, ξ₀, _, hu, hl, hT, hform, hpert⟩ := htree
  let w := fun s : Word n => (h (u s))⁻¹ • (T (u s)).2
  let W := ⨆ s : Word n, ‖w s‖
  -- Recover (7.3) and (7.6) for the same leaves. Only (7.5) enters the Fourier limit.
  have _hspeed : ∀ s : Word n, ∀ i : Fin n,
      |a (nodeAt s i) + ⟪ξ (nodeAt s i), w s⟫_ℝ - ((s i).val : ℝ)| ≤
        1 / (100 * n : ℝ) := by
    intro s i
    have hchart : T ((h (u s))⁻¹ • u s) = (1, w s) := by
      rw [map_smul]
      apply Prod.ext
      · change (h (u s))⁻¹ * (T (u s)).1 = 1
        rw [hT, inv_mul_cancel₀ (hu s).2]
      · rfl
    have hnum := hform (nodeAt s i) 1 (w s)
    rw [← hchart, T.symm_apply_apply, map_smul, smul_eq_mul, mul_one, ← div_eq_inv_mul] at hnum
    have hbase := hl s i
    rw [hnum] at hbase
    have hws : ‖w s‖ ≤ W := le_ciSup (Finite.bddAbove_range (fun t => ‖w t‖)) s
    have hW : 0 < 1 + W := by linarith [norm_nonneg (w s)]
    have hδ : ξ (nodeAt s i) ∈ Metric.ball (ξ₀ (nodeAt s i))
        (1 / (400 * (n : ℝ) * (1 + W))) := hpert (nodeAt s i)
    rw [Metric.mem_ball, dist_eq_norm] at hδ
    have herr : |⟪ξ (nodeAt s i) - ξ₀ (nodeAt s i), w s⟫_ℝ| ≤ 1 / (400 * n : ℝ) := by
      calc
        _ ≤ ‖ξ (nodeAt s i) - ξ₀ (nodeAt s i)‖ * ‖w s‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖ξ (nodeAt s i) - ξ₀ (nodeAt s i)‖ * (1 + W) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ ≤ 1 / (400 * (n : ℝ) * (1 + W)) * (1 + W) :=
          mul_le_mul_of_nonneg_right hδ.le hW.le
        _ = _ := by rw [div_mul_eq_div_div, div_mul_cancel₀ _ hW.ne']
    calc
      _ = |(a (nodeAt s i) + ⟪ξ₀ (nodeAt s i), w s⟫_ℝ - ((s i).val : ℝ)) +
          ⟪ξ (nodeAt s i) - ξ₀ (nodeAt s i), w s⟫_ℝ| := by
            rw [inner_sub_left]
            congr 1
            ring
      _ ≤ 1 / (400 * n : ℝ) + 1 / (400 * n : ℝ) :=
        (abs_add_le _ _).trans (add_le_add hbase herr)
      _ ≤ 1 / (100 * n : ℝ) := by
        have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        field_simp <;> norm_num
  have hfreq : Directional.Nonresonant (fun v j => ξ v j) := by
    intro k hk
    by_contra! h
    apply hξ k hk
    ext j
    let L : Vec m →ₗ[ℝ] ℝ := EuclideanSpace.projₗ j
    change L (∑ v, (k v : ℝ) • ξ v) = L 0
    rw [map_sum, map_zero]
    simp only [map_smul, smul_eq_mul]
    exact h j
  have hconv := Directional.actual_phase_equidistribution a (fun v j => ξ v j) hfreq x
  constructor
  · intro g hg
    have H := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv
      (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩)
    change Tendsto (fun R => ∫ z, g z ∂(Directional.phasePush a (fun v j => ξ v j) x R).toMeasure)
      atTop (𝓝 (∫ z, g z ∂(Directional.torusHaar : ProbabilityMeasure (PhaseSpace n)).toMeasure)) at H
    rw [s7haar] at H
    exact H.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hR => s7test a ξ x g hg hR)
  · intro e _ _
    let E := survives n [] e x
    let μ := (Directional.torusHaar : ProbabilityMeasure (PhaseSpace n)).toMeasure
    have hbd : μ (frontier E) = 0 := by
      unfold μ E
      rw [s7haar]
      exact s7boundary n [] e x
    have H := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hconv hbd
    have hlim : Tendsto
        (fun R => (Directional.phasePush a (fun v j => ξ v j) x R).toMeasure.real E) atTop
        (𝓝 (μ.real E)) :=
      (ENNReal.continuousAt_toReal (measure_ne_top μ E)).tendsto.comp H
    unfold μ at hlim
    rw [s7haar] at hlim
    exact hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hR =>
      s7event a ξ x (s7open n [] e x).measurableSet hR)

lemma s7body (P : Tube D) (A : ℝ) :
    body A P = {x | |⟪P.axis, x - P.center⟫_ℝ| ≤ A * P.length / 2 ∧
      ‖x - P.center - ⟪P.axis, x - P.center⟫_ℝ • P.axis‖ ≤ P.radius} := by
  ext x
  simp only [body, mem_setOf_eq]
  constructor
  · rintro ⟨t, ht, v, hv, hr, rfl⟩
    have hc : P.center + t • P.axis + v - P.center = t • P.axis + v := by abel
    have hi : ⟪P.axis, t • P.axis + v⟫_ℝ = t := by
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, P.unit,
        real_inner_comm v P.axis, hv]
      ring
    rw [hc, hi, add_comm (t • P.axis), add_sub_cancel_right]
    exact ⟨ht, hr⟩
  · rintro ⟨ht, hr⟩
    refine ⟨⟪P.axis, x - P.center⟫_ℝ, ht,
      x - P.center - ⟪P.axis, x - P.center⟫_ℝ • P.axis, ?_, hr, by abel⟩
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, P.unit,
      real_inner_comm P.axis (x - P.center)]
    ring

/-- Normalize a displacement and retain its norm as the length. -/
def s7pack (P : Directional.ActualTube (Vec D)) (hp : Directional.tubeProper P) : Tube D :=
  ⟨P.center, Directional.tubeUnitAxis P.displacement, ‖P.displacement‖, P.radius,
   Directional.tubeUnitAxis_norm (norm_pos_iff.mp hp.1), hp.2.1, hp.2.2⟩

/-- Normalization preserves every axial expansion. -/
lemma s7pack_eq (P : Directional.ActualTube (Vec D)) (hp : Directional.tubeProper P) (A : ℝ) :
    body A (s7pack P hp) = P.set A := by
  rw [s7body, Directional.ActualTube.set,
    Directional.circularTube_unit_equiv (norm_pos_iff.mp hp.1)] <;> rfl

/-- Allowed axes remain parallel under normalization. -/
lemma s7pack_axis {S : Set (Vec D)} (P : Directional.ActualTube (Vec D))
    (hp : Directional.tubeProper P) (ha : Directional.axisAllowed S P.displacement) :
    (s7pack P hp).axis ∈ parallelSet S := by
  obtain ⟨u, hu, b, _, hb⟩ := ha
  refine ⟨norm_ne_zero_iff.mp (by rw [(s7pack P hp).unit]; exact one_ne_zero),
    u, hu, ‖P.displacement‖⁻¹ * b, ?_⟩
  change _ = ‖P.displacement‖⁻¹ • P.displacement
  rw [← smul_smul, ← hb]

/-- Conversion of a finite numerator and a positive denominator. -/
lemma s7ratio {E G : Set (Vec D)} (he : 0 < volume E) (hg : volume G ≠ ⊤) :
    volume G / volume E = ENNReal.ofReal (volume.real G / volume.real E) := by
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_div,
    ENNReal.ofReal_toReal (ENNReal.div_ne_top hg he.ne')]

/-- Finite families give the same unions and gains in both cylinder models. -/
lemma s7family {S : Set (Vec D)} {δ : ℝ} (A : ℝ)
    (T : Finset (Directional.ActualTube (Vec D)))
    (ht : ∀ P ∈ T, P.admissible δ ∧ Directional.axisAllowed S P.displacement)
    (hm : 0 < volume.real (Directional.tubeUnion T 1)) :
    ∃ F : Set (Tube D), F.Finite ∧ Configuration S A δ F ∧
      gain F A = ENNReal.ofReal (volume.real (Directional.tubeUnion T A) /
        volume.real (Directional.tubeUnion T 1)) := by
  classical
  have hp (P : ↥T) : Directional.tubeProper P.val := by
    obtain ⟨h, r, _, w⟩ := (ht P.val P.property).1
    exact ⟨lt_of_lt_of_le zero_lt_one h, r, w⟩
  let f : ↥T → Tube D := fun P => s7pack P.val (hp P)
  have hu (B : ℝ) : tubes (range f) B = Directional.tubeUnion T B := by
    ext x
    simp only [tubes, Directional.tubeUnion, mem_iUnion, mem_range]
    constructor
    · rintro ⟨_, ⟨P, rfl⟩, hx⟩
      exact ⟨P.val, P.property, by simpa only [f, s7pack_eq] using hx⟩
    · rintro ⟨P, hP, hx⟩
      exact ⟨f ⟨P, hP⟩, ⟨⟨P, hP⟩, rfl⟩, by simpa only [f, s7pack_eq] using hx⟩
  have he : 0 < volume (Directional.tubeUnion T 1) := (ENNReal.toReal_pos_iff.mp hm).1
  refine ⟨range f, finite_range f, ?_, ?_⟩
  · unfold Configuration
    rw [hu 1, hu A]
    refine ⟨?_, (Directional.tubeUnion_measurable T 1).nullMeasurableSet,
      (Directional.tubeUnion_measurable T A).nullMeasurableSet, he,
      (Directional.tubeUnion_bounded T 1).measure_lt_top⟩
    rintro _ ⟨P, rfl⟩
    obtain ⟨ha, hb⟩ := ht P.val P.property
    exact ⟨s7pack_axis _ (hp P) hb, ha.1, ha.2.2.1⟩
  · rw [gain, hu A, hu 1]
    exact s7ratio he ((Directional.tubeUnion_bounded T A).measure_lt_top (μ := volume)).ne

/-- Lemma 7.4. Transporting a finite list of segment displacements by an arbitrary
invertible map and thickening them to finite families of circular cylinders. -/
theorem thickening_after_transport (hD : 2 ≤ D) (E F V : Set (Vec D))
    (hE : Bornology.IsBounded E) (he : IsOpen E) (he' : E.Nonempty)
    (hF : Bornology.IsBounded F) (hf : IsOpen F) (hf' : F.Nonempty)
    (hV : V.Finite) (hnz : 0 ∉ V) (A : ℝ) (hA : 1 ≤ A)
    (hseg : ∀ q ∈ F, ∃ v ∈ V, ∃ z : Vec D,
      (∀ t : ℝ, |t| ≤ 1 / 2 → z + t • v ∈ E) ∧
      ∃ t : ℝ, |t| < A / 2 ∧ q = z + t • v)
    (U : Vec D ≃ₗ[ℝ] Vec D) (δ γ : ℝ) (hδ : 0 < δ) (hγ : 0 < γ) (hγ' : γ < 1) :
    Realizes (U '' V) A δ ((1 - γ) * (volume.real F / volume.real E)) := by
  classical
  letI := hV.fintype
  have hEm : 0 < volume.real E :=
    ENNReal.toReal_pos (he.measure_pos volume he').ne' (hE.measure_lt_top (μ := volume)).ne
  have hFm : 0 < volume.real F :=
    ENNReal.toReal_pos (hf.measure_pos volume hf').ne' (hF.measure_lt_top (μ := volume)).ne
  have hs : ∀ q ∈ F, ∃ i : V, ∃ z : Vec D, Directional.centeredSegment z i.val ⊆ E ∧
      ∃ t : ℝ, |t| < A / 2 ∧ q = z + t • i.val := by
    intro q hq
    obtain ⟨v, hv, z, hz, hq'⟩ := hseg q hq
    refine ⟨⟨v, hv⟩, z, ?_, hq'⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hz t (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
  obtain ⟨b, hb, T, _, ht, hm, hg⟩ :=
    Directional.actual_thickening_transport volume volume U (fun i : V => i.val)
      (fun i hi => hnz (hi ▸ i.property)) he hf hE hF hEm hFm hA hδ hγ hγ' hs
  have ha : ∀ P ∈ T, P.admissible δ ∧ Directional.axisAllowed (U '' V) P.displacement := by
    intro P hP
    obtain ⟨had, i, hi⟩ := ht P hP
    exact ⟨had, U i.val, ⟨i.val, i.property, rfl⟩, b, hb.ne', hi⟩
  obtain ⟨G, hG, hc, hr⟩ := s7family A T ha hm
  exact ⟨G, hG, hc, by rw [hr]; exact ENNReal.ofReal_le_ofReal hg⟩

lemma s7tree {η : ℝ} {S : Set (Vec D)} {h : Form D} {u : Word n → Vec D}
    (ht : Tree η S h u) : Directional.HasTree h η n S := by
  induction n generalizing S with
  | zero =>
    exact ⟨u 0, ht.1 0⟩
  | succ n ih =>
    obtain ⟨hu, l, hl⟩ := ht
    have child (b : Fin 2) :
        Directional.HasTree h η n (Directional.band h (l []) η (b.val : ℝ) S) := by
      apply ih (u := fun s => u (Fin.cons b s))
      refine ⟨?_, fun w => l (b :: w), ?_⟩
      · intro s
        have hs := hu (Fin.cons b s)
        exact ⟨⟨hs.1, hs.2, by simpa [wordPrefix] using hl (Fin.cons b s) 0⟩, hs.2⟩
      · intro s i
        simpa [wordPrefix, List.ofFn_cons] using hl (Fin.cons b s) i.succ
    exact ⟨l [], by simpa using child 0, by simpa using child 1⟩

/-- Infinite word-tree rank gives the recursive rank needed by the tube construction. -/
lemma s7infinite {η : ℝ} {S : Set (Vec D)} (hr : rankW η S = ⊤) :
    Directional.adaptiveWeight η S = ⊤ := by
  apply top_unique
  rw [← hr]
  unfold rankW Directional.adaptiveWeight
  apply iSup_mono
  intro h
  exact iSup_le fun j => iSup_le fun u => iSup_le fun ht =>
    Directional.depth_le_weight (s7tree ht)

/-- The physical displacement associated to a unit-axis tube. -/
def s7raw (P : Tube D) : Directional.ActualTube (Vec D) :=
  ⟨P.center, P.length • P.axis, P.radius⟩

/-- The physical tube is proper even before imposing the lower bound on its length. -/
lemma s7proper (P : Tube D) : Directional.tubeProper (s7raw P) := by
  have h := P.pos.trans_le P.thin
  simpa [Directional.tubeProper, s7raw, norm_smul, Real.norm_eq_abs, abs_of_pos h, P.unit]
    using (show 0 < P.length ∧ 0 < P.radius ∧ P.radius ≤ P.length from ⟨h, P.pos, P.thin⟩)

/-- Going back to a displacement preserves the closed cylinder. -/
lemma s7raw_eq (P : Tube D) (A : ℝ) : (s7raw P).set A = body A P := by
  have hp := P.pos.trans_le P.thin
  have hn : ‖(s7raw P).displacement‖ = P.length := by
    simp [s7raw, norm_smul, Real.norm_eq_abs, abs_of_pos hp, P.unit]
  have hu : Directional.tubeUnitAxis (s7raw P).displacement = P.axis := by
    rw [Directional.tubeUnitAxis, hn]
    change P.length⁻¹ • P.length • P.axis = P.axis
    rw [smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
  rw [Directional.ActualTube.set,
    Directional.circularTube_unit_equiv (norm_pos_iff.mp (s7proper P).1), hn, hu, s7body] <;> rfl

/-- Union identity for an arbitrary, possibly uncountable family. -/
lemma s7raw_union (F : Set (Tube D)) (A : ℝ) :
    Directional.allTubeUnion (s7raw '' F) A = tubes F A := by
  simp only [Directional.allTubeUnion, Set.biUnion_image, s7raw_eq, tubes]

/-- Domination of the displacement line averages by the stated supremum. -/
lemma s7line_le {U : Set (Vec D)} (hu : 0 ∉ U) (f : Vec D → ℝ≥0∞) (x : Vec D) :
    Directional.lineMax U f x ≤ lineMax U f x := by
  unfold Directional.lineMax lineMax
  refine iSup_le fun u => iSup_le fun t => le_iSup_of_le u.val <|
    le_iSup_of_le u.property <| le_iSup_of_le (show u.val ≠ 0 from
      fun h => hu (h ▸ u.property)) <| le_iSup_of_le t.val <| le_iSup_of_le t.property ?_
  rw [Directional.lineAverage, div_eq_mul_inv, mul_comm]

/-- Every proper displacement tube is included in the unit-axis supremum. -/
lemma s7tube_le (U : Set (Vec D)) (f : Vec D → ℝ≥0∞) (x : Vec D) :
    Directional.tubeMax volume U f x ≤ tubeMax U f x := by
  unfold Directional.tubeMax tubeMax
  refine iSup_le fun P => le_iSup_of_le (s7pack P.val P.property.1) <|
    le_iSup_of_le (s7pack_axis _ P.property.1 P.property.2.1) <|
    le_iSup_of_le (show x ∈ body 1 (s7pack P.val P.property.1) by
      rw [s7pack_eq]; exact P.property.2.2) ?_
  rw [Directional.tubeAverage, s7pack_eq, div_eq_mul_inv, mul_comm]

/-- Transfer a restricted weak estimate to the indicator tests on a subset. -/
lemma s7weak {S W : Set (Vec D)} (hS : 0 ∉ S) (hw : W ⊆ S)
    {p : ℝ} {t : Kind} (ht : Restricted t S p) :
    ∃ C : ℝ, 0 < C ∧ (Directional.UniformWeakLine volume W p C ∨
      Directional.UniformWeakTube volume W p C) := by
  obtain ⟨C, hc, ht⟩ := ht
  refine ⟨C, hc, ?_⟩
  cases t with
  | line =>
    left
    intro U hU E he ep ef a ha
    refine le_trans (measure_mono ?_) (ht U (hU.trans hw) U.finite_toSet E he ep
      (lt_top_iff_ne_top.mpr ef) a ha)
    intro x hx
    exact lt_of_lt_of_le hx (s7line_le (U := ↑U) (fun h => hS (hw (hU h))) (Directional.ind E) x)
  | tube =>
    right
    intro U hU E he ep ef a ha
    refine le_trans (measure_mono ?_) (ht U (hU.trans hw) U.finite_toSet E he ep
      (lt_top_iff_ne_top.mpr ef) a ha)
    intro x hx
    exact lt_of_lt_of_le hx (s7tube_le (↑U) (Directional.ind E) x)

/-- A countable set of axes suffices even if each family contains uncountably many tubes. -/
lemma s7obstruct {S : Set (Vec D)} (hS : 0 ∉ S) {finiteOnly : Bool}
    (hk : Kakeya S finiteOnly) (hcase : finiteOnly = true ∨ CountableAxes S)
    (p : ℝ) (hp : 1 ≤ p) (t : Kind) : ¬ Restricted t S p := by
  classical
  rintro ht
  obtain ⟨A, hA, δ, _, _, _, F, hc, hlim⟩ := hk
  let B := ⋃ j, Tube.axis '' F j
  have hb : B ⊆ {v ∈ parallelSet S | ‖v‖ = 1} := by
    intro v hv
    obtain ⟨j, hj⟩ := mem_iUnion.mp hv
    obtain ⟨P, hP, rfl⟩ := hj
    exact ⟨((hc j).1.1 P hP).1, P.unit⟩
  have hcount : B.Countable := by
    rcases hcase with hf | ha
    · exact countable_iUnion fun j => (((hc j).2 hf).image Tube.axis).countable
    · exact (show {v ∈ parallelSet S | ‖v‖ = 1}.Countable from ha).mono hb
  letI : Countable B := hcount.to_subtype
  have chooseAxis (v : B) : ∃ u ∈ S, ∃ b : ℝ, b ≠ 0 ∧ v.val = b • u := by
    obtain ⟨hv, u, hu, b, he⟩ := (hb v.property).1
    refine ⟨u, hu, b, ?_, he.symm⟩
    rintro rfl
    exact hv (by simpa using he.symm)
  choose u hu b hn he using chooseAxis
  obtain ⟨C, hC, hw⟩ := s7weak hS (show range u ⊆ S by rintro _ ⟨v, rfl⟩; exact hu v) ht
  obtain ⟨j, hj⟩ := (hlim.eventually (lt_mem_nhds
    (show ENNReal.ofReal (((A + 2) * C) ^ p) < ⊤ from ENNReal.ofReal_lt_top))).exists
  have hT : ∀ Q ∈ s7raw '' F j, Directional.tubeProper Q ∧
      Directional.axisAllowed (range u) Q.displacement := by
    rintro _ ⟨P, hP, rfl⟩
    let v : B := ⟨P.axis, mem_iUnion.mpr ⟨j, ⟨P, hP, rfl⟩⟩⟩
    refine ⟨s7proper P, u v, mem_range_self v, P.length * b v,
      mul_ne_zero (P.pos.trans_le P.thin).ne' (hn v), ?_⟩
    change P.length • v.val = _
    rw [he v, smul_smul]
  obtain ⟨_, hE, _, hep, hef⟩ := (hc j).1
  have hbnd := Directional.actual_countable_union_weak_gain volume (countable_range u)
    (s7raw '' F j) hA hp hC.le hT (by rw [s7raw_union]; exact hE)
    (by rw [s7raw_union]; exact hep) (by rw [s7raw_union]; exact hef.ne) hw
  simp only [s7raw_union] at hbnd
  apply (not_le.mpr hj)
  rw [gain, s7ratio hep hbnd.1]
  exact ENNReal.ofReal_le_ofReal hbnd.2

/-- Corollary 7.5. Finite configurations suffice for infinite rank. Arbitrary
measurable unions also obstruct both restricted weak bounds for countably many axes. -/
theorem kakeya_obstruction (hD : 2 ≤ D) (S : Set (Vec D)) (hS : 0 ∉ S)
    (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 2) :
    (rankW η S = ⊤ → Kakeya S true) ∧
    (Kakeya S true → ∀ p : ℝ, 1 ≤ p → ∀ t, ¬ Restricted t S p) ∧
    (CountableAxes S → Kakeya S → ∀ p : ℝ, 1 ≤ p → ∀ t, ¬ Restricted t S p) := by
  refine ⟨?_, fun hk => s7obstruct hS hk (.inl rfl), fun ha hk => s7obstruct hS hk (.inr ha)⟩
  intro hr
  obtain ⟨T, ht, hm, hg⟩ :=
    Directional.actual_infinite_rank_Kakeya hD S hη hη' (s7infinite hr)
  choose F hf hc he using fun j => s7family 12 (T j) (ht j).2 (hm j)
  refine ⟨12, by norm_num, fun j => (1/2 : ℝ) ^ (j+2), fun j => by positivity,
    fun i j hij => pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hij 2),
    ?_, F, fun j => ⟨hc j, fun _ => hf j⟩, ?_⟩
  · exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (1/2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 2)
  · exact (ENNReal.tendsto_ofReal_atTop.comp hg).congr' (Eventually.of_forall fun j => (he j).symm)

/-- Coordinate pairs in increasing order. -/
abbrev PairIndex (m : ℕ) := {ij : Fin m × Fin m // ij.1 < ij.2}

/-- A fixed smooth cutoff with the support and plateau specified in Section 8. -/
def Cutoff (m : ℕ) (θ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ θ ∧ (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧ HasCompactSupport θ ∧
    tsupport θ ⊆ Ioo (1 / (4 * m : ℝ)) (8 * m : ℝ) ∧
    ∀ x ∈ Icc (1 / (2 * m : ℝ)) (4 * m : ℝ), θ x = 1

/-- The dyadic multiplier for a single pair, set to zero at a zero denominator. -/
def kappa (θ : ℝ → ℝ) (σ : PairIndex m) (l : ℤ) (ξ : Vec m) : ℝ :=
  if ξ σ.val.2 = 0 then 0 else θ ((2 : ℝ) ^ (-l) * (-ξ σ.val.1 / ξ σ.val.2))

/-- Product of the selected symbols with independent dyadic indices for the pairs. -/
def symbol (θ : ℝ → ℝ) (Γ : Finset (PairIndex m)) (μ : ↥Γ → ℤ) (ξ : Vec m) : ℂ :=
  ∏ σ : ↥Γ, (kappa θ σ.val (μ σ) ξ : ℂ)

/-- Inverse Fourier integral of the product symbol times the Fourier transform
of a Schwartz input, in the two-pi convention. -/
def multiplierTest (θ : ℝ → ℝ) (Γ : Finset (PairIndex m)) (μ : ↥Γ → ℤ)
    (f : SchwartzMap (Vec m) ℂ) (x : Vec m) : ℂ :=
  ∫ ξ : Vec m, Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * symbol θ Γ μ ξ *
    (∫ y : Vec m, Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) * f y)

/-- Complex Lebesgue space used for the multiplier extensions. -/
abbrev LpC (m : ℕ) (p : ℝ) := Lp ℂ (ENNReal.ofReal p) (volume : Measure (Vec m))

namespace PairPort
open Directional R324
open scoped Classical NNReal FourierTransform SchwartzMap
set_option maxHeartbeats 6500000

/-- The instance is local to a single, arbitrary admissible cutoff. -/
class Window (d : ℕ) where
  θ : ℝ → ℝ
  ok : Cutoff d θ

lemma cutoff_exists {d : ℕ} (hd : 0 < d) : ∃ θ : ℝ → ℝ, Cutoff d θ := by
  have hio := ratioIn_lt_out hd
  let b : ContDiffBump (ratioCenter d) :=
    ⟨ratioInRadius d, (ratioInRadius d + ratioOutRadius d) / 2,
     ratioInRadius_pos hd, by linarith⟩
  refine ⟨b,b.contDiff,fun x => ⟨b.nonneg,b.le_one⟩,b.hasCompactSupport,?_,?_⟩
  · rw [b.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall,Real.dist_eq] at hx
    have hq : |x-ratioCenter d| < ratioOutRadius d :=
      hx.trans_lt (by change (ratioInRadius d + ratioOutRadius d) / 2 < _; linarith)
    have h := abs_lt.mp hq
    unfold ratioOutRadius at h
    have hU:2*ratioCenter d-ratioLower d ≤ ratioUpper d:=by
      unfold ratioCenter ratioInnerLower ratioInnerUpper ratioLower ratioUpper
      have hdR:1 ≤ (d:ℝ):=by exact_mod_cast hd
      have hd0:0<(d:ℝ):=by exact_mod_cast hd
      have H:1/(2*(d:ℝ)) ≤ 1/2:=by
        rw [div_le_iff₀ (by positivity:0 < 2*(d:ℝ))]
        linarith
      have H':0 ≤ 1/(4*(d:ℝ)):=by positivity
      linarith
    change ratioLower d < x ∧ x < ratioUpper d
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  · intro x hx
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq]
    change |x-ratioCenter d| ≤ ratioInRadius d
    change ratioInnerLower d ≤ x ∧ x ≤ ratioInnerUpper d at hx
    unfold ratioCenter ratioInRadius
    exact abs_le.mpr (by constructor <;> linarith [hx.1,hx.2])

section
open Real Finset Complex
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ} [win : Window d]

lemma nonzero_window (hd : 0 < d) {x : ℝ} (hx : (@Window.θ _ win) x ≠ 0) :
    ratioLower d < x ∧ x < ratioUpper d :=
  (@Window.ok _ win).2.2.2.1 (subset_tsupport _ hx)

def win_ratioFactor (hd:0 < d)(s:CoordinatePair d)(l:ℤ)(ξ:EVec d):ℂ:=
  (@Window.θ _ win) ((2:ℝ)^(-l)*(-ξ s.val.1/ξ s.val.2))
lemma win_ratioFactor_bound (hd:0 < d)(s:CoordinatePair d)(l:ℤ)(ξ:EVec d):
    ‖win_ratioFactor hd s l ξ‖ ≤ 1:=by
  unfold win_ratioFactor
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ((@Window.ok _ win).2.1 _).1]
  exact ((@Window.ok _ win).2.1 _).2
lemma win_ratioFactor_measurable (hd:0 < d)(s:CoordinatePair d)(l:ℤ):Measurable (win_ratioFactor hd s l):=by
  unfold win_ratioFactor
  apply Complex.continuous_ofReal.measurable.comp
  apply (@Window.ok _ win).1.continuous.measurable.comp
  have hm (i:Fin d):Measurable (fun ξ:EVec d=> ξ i):=
    (EuclideanSpace.proj (𝕜:=ℝ) i).continuous.measurable
  exact (((hm s.val.1).neg.div (hm s.val.2)).const_mul _)

def win_ratioProduct (hd:0 < d)(Γ:Finset (CoordinatePair d))(l:Γ → ℤ)(ξ:EVec d):ℂ:=
  ∏s:Γ,win_ratioFactor hd s.val (l s) ξ
lemma win_ratioProduct_measurable (hd:0 < d)(Γ:Finset (CoordinatePair d))(l:Γ → ℤ):Measurable (win_ratioProduct hd Γ l):=
  Finset.univ.measurable_prod (fun s _=> win_ratioFactor_measurable hd s.val (l s))
lemma win_ratioProduct_bound (hd:0 < d)(Γ:Finset (CoordinatePair d))(l:Γ → ℤ)(ξ:EVec d):
    ‖win_ratioProduct hd Γ l ξ‖ ≤ 1:=by
  unfold win_ratioProduct
  rw [norm_prod]
  exact (Finset.prod_le_prod₀ (fun _ _=> norm_nonneg _) (fun s _=> win_ratioFactor_bound hd s.val (l s) ξ)).trans_eq (by simp)

def win_rectRatioSymbol (hd:0 < d)(Γ:Finset (CoordinatePair d))(offset:Γ → ℤ)(ξ:EVec d):ℂ:=
  rectCutoff ξ*win_ratioProduct hd Γ (fun s=>  -offset s) ξ

lemma win_rectRatioSymbol_smooth (hd:0 < d)(Γ:Finset (CoordinatePair d))(offset:Γ → ℤ):
    ContDiff ℝ ∞ (win_rectRatioSymbol hd Γ offset):=by
  let V:=EVec d
  have hcoord (i:Fin d):ContDiff ℝ ∞ (fun x:V=> x i):=(PiLp.proj (𝕜:=ℝ) 2 (fun _:Fin d=> ℝ) i).contDiff
  have hRect:ContDiff ℝ ∞ (@rectCutoff d):=contDiff_prod (fun i _=> dyadicCutoff_smooth.comp (hcoord i))
  apply contDiff_iff_contDiffAt.mpr
  intro ξ
  by_cases h:∀i:Fin d,ξ i≠0
  · have hPair:∀s:Γ,ContDiffAt ℝ ∞ (win_ratioFactor hd s.val (-(offset s))) ξ:=by
      intro s
      unfold win_ratioFactor
      apply Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
      apply (@Window.ok _ win).1.contDiffAt.comp ξ
      exact contDiffAt_const.mul ((hcoord s.val.val.1).contDiffAt.neg.div (hcoord s.val.val.2).contDiffAt (h s.val.val.2))
    unfold win_rectRatioSymbol win_ratioProduct
    exact hRect.contDiffAt.mul (contDiffAt_prod (fun s _=> hPair s))
  push Not at h
  obtain ⟨i,hi⟩:=h
  have hEq:win_rectRatioSymbol hd Γ offset=ᶠ[𝓝 ξ] (fun _=> (0:ℂ)):=by
    have hc:Continuous (fun x:V=> x i):=(hcoord i).continuous
    have hCA:ContinuousAt (fun x:V=> |x i|) ξ:=hc.abs.continuousAt
    have H0:Iio (1/2:ℝ)∈𝓝 (|ξ i|):=Iio_mem_nhds (by rw [hi,abs_zero];norm_num)
    have H:∀ᶠ x in 𝓝 ξ,|x i|<1/2:=hCA.tendsto H0
    filter_upwards [H] with x hx
    unfold win_rectRatioSymbol rectCutoff
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (dyadicCutoff_zero_small hx.le),zero_mul]
  exact contDiffAt_const.congr_of_eventuallyEq hEq

lemma win_rectRatioSymbol_compact (hd:0 < d)(Γ:Finset (CoordinatePair d))(offset:Γ → ℤ):
    HasCompactSupport (win_rectRatioSymbol hd Γ offset):=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:EVec d) (2*Real.sqrt d))
  intro ξ hξ
  have hRect:rectCutoff ξ≠0:=by intro h;exact hξ (by simp [win_rectRatioSymbol,h])
  have hP:∀i:Fin d,|ξ i| ≤ 2:=fun i=> (rectCutoff_support hRect i).2.le
  rw [Metric.mem_closedBall,dist_zero_right,EuclideanSpace.norm_eq]
  have hsum:∑i:Fin d,‖ξ i‖^2 ≤ 4*(d:ℝ):=by
    calc
      _ ≤ ∑i:Fin d,(4:ℝ):=Finset.sum_le_sum fun i _=> by
        rw [Real.norm_eq_abs]
        nlinarith [hP i,abs_nonneg (ξ i)]
      _=_:=by simp [mul_comm]
  calc
    _ ≤ √(4*(d:ℝ)):=Real.sqrt_le_sqrt hsum
    _=2*√(d:ℝ):=by rw [Real.sqrt_mul (by norm_num:0 ≤ (4:ℝ))];norm_num

def win_rectRatioSchwartz (hd:0 < d)(Γ:Finset (CoordinatePair d))(offset:Γ → ℤ):SchwartzMap (EVec d) ℂ:=
  smoothCompactSchwartz (win_rectRatioSymbol hd Γ offset) (win_rectRatioSymbol_smooth hd Γ offset) (win_rectRatioSymbol_compact hd Γ offset)

lemma win_rectRatio_scaled (hd:0<d)(Γ:Finset (CoordinatePair d))(j:Fin d→ℤ)(l:Γ→ℤ)(ξ:EVec d):
    win_rectRatioSymbol hd Γ (ratioOffset Γ j l) (diagonalShift (fun i=>dyadicRadius (j i)) ξ)=
      (∏i,dyadicCutoff ((2:ℝ)^(j i)*ξ i))*win_ratioProduct hd Γ l ξ:=by
  unfold win_rectRatioSymbol rectCutoff
  simp_rw [diagonalShift_coord]
  change (∏i,dyadicCutoff ((2:ℝ)^(j i)*ξ i))*_ = _
  congr 1
  unfold win_ratioProduct
  apply Finset.prod_congr rfl
  intro s hs
  unfold win_ratioFactor ratioOffset
  simp only [neg_neg,diagonalShift_coord,dyadicRadius]
  congr 2
  rw [←mul_neg, mul_div_mul_comm, ←mul_assoc]
  congr 1
  rw [←zpow_sub₀ (by norm_num: (2:ℝ)≠0), ←zpow_add₀ (by norm_num: (2:ℝ)≠0)]
  congr 1
  ring

lemma win_rectRatio_offset_window (hd:0<d)(Γ:Finset (CoordinatePair d))(o:Γ→ℤ)(x:EVec d)
    (h:win_rectRatioSymbol hd Γ o x≠0)(s:Γ):
    1/(16*(d:ℝ)) < (2:ℝ)^(o s) ∧ (2:ℝ)^(o s)<32*(d:ℝ):=by
  have hR:rectCutoff x≠0:=fun hR=>h (by simp [win_rectRatioSymbol,hR])
  have hP:win_ratioProduct hd Γ (fun s=> -o s) x≠0:=fun hP=>h (by simp [win_rectRatioSymbol,hP])
  have hF:win_ratioFactor hd s.val (-(o s)) x≠0:=by
    intro hF
    exact hP (Finset.prod_eq_zero (Finset.mem_univ s) hF)
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  have hx:=rectCutoff_support hR
  have hB:(@Window.θ _ win) ((2:ℝ)^(o s)*(-x s.val.val.1/x s.val.val.2))≠0:=by
    intro hZ
    exact hF (by simpa [win_ratioFactor] using congrArg Complex.ofReal hZ)
  have hW:=nonzero_window hd hB
  rw [ratioLower,ratioUpper] at hW
  have hz:0<(2:ℝ)^(o s):=by positivity
  have hp:0< -x s.val.val.1/x s.val.val.2:=by
    have H:0<(2:ℝ)^(o s)*(-x s.val.val.1/x s.val.val.2):=(by positivity:0<1/(4*(d:ℝ))).trans hW.1
    exact pos_of_mul_pos_right H hz.le
  have hr: -x s.val.val.1/x s.val.val.2=|x s.val.val.1|/|x s.val.val.2|:=by
    rw [←abs_of_pos hp,abs_div,abs_neg]
  rw [hr] at hW
  have h1:1/4 ≤ |x s.val.val.1|/|x s.val.val.2|:=by
    apply (le_div_iff₀ (by linarith [(hx s.val.val.2).1])).2
    linarith [(hx s.val.val.1).1,(hx s.val.val.2).2]
  have h2:|x s.val.val.1|/|x s.val.val.2| ≤ 4:=by
    apply (div_le_iff₀ (by linarith [(hx s.val.val.2).1])).2
    linarith [(hx s.val.val.1).2,(hx s.val.val.2).1]
  constructor
  · apply (div_lt_iff₀ (by positivity:0<16*(d:ℝ))).2
    have H:1/(4*(d:ℝ)) < (2:ℝ)^(o s)*4:=hW.1.trans_le (mul_le_mul_of_nonneg_left h2 hz.le)
    have hh:1 < ((2:ℝ)^(o s)*4)*(4*(d:ℝ)):=(div_lt_iff₀ (by positivity)).1 H
    convert hh using 1 <;> ring
  · have H: (2:ℝ)^(o s)*(1/4) < 8*(d:ℝ):=(mul_le_mul_of_nonneg_left h1 hz.le).trans_lt hW.2
    linarith

lemma win_rectRatio_permitted (hd:0<d)(Γ:Finset (CoordinatePair d))(o:Γ→ℤ)(x:EVec d)
    (hx:win_rectRatioSymbol hd Γ o x≠0):permittedOffsets Γ o:=by
  intro s
  have h:=win_rectRatio_offset_window hd Γ o x hx s
  have hU: (2:ℝ)^(o s) < (2:ℝ)^(shapeRadius d:ℤ):=h.2.trans (by simpa only [zpow_natCast] using shapeRadius_spec d)
  have hL: (2:ℝ)^(-(shapeRadius d:ℤ)) < (2:ℝ)^(o s):=by
    rw [zpow_neg,zpow_natCast]
    have hdR:0<(d:ℝ):=by exact_mod_cast hd
    have hh:0<16*(d:ℝ):=by positivity
    have H:16*(d:ℝ)<(2:ℝ)^shapeRadius d:=by
      have hdR:0<(d:ℝ):=by exact_mod_cast hd
      linarith [shapeRadius_spec d]
    exact ((inv_lt_inv₀ (by positivity) hh).2 H).trans_le (by simpa [one_div] using h.1.le)
  exact Finset.mem_Icc.mpr ⟨(zpow_lt_zpow_iff_right₀ (by norm_num:1<(2:ℝ))).1 hL |>.le,
    (zpow_lt_zpow_iff_right₀ (by norm_num:1<(2:ℝ))).1 hU |>.le⟩
def win_ratioShapeKernel (hd:0<d)(Γ:Finset (CoordinatePair d))(o:Γ→ℤ):SchwartzMap (EVec d) ℂ:=
  schwartzInv (win_rectRatioSchwartz hd Γ o)
lemma win_ratioShapeKernel_zero (hd:0<d)(Γ:Finset (CoordinatePair d))(o:Γ→ℤ)(ho:¬permittedOffsets Γ o):
    win_ratioShapeKernel hd Γ o=0:=by
  have hz:win_rectRatioSchwartz hd Γ o=0:=by
    ext x
    exact not_not.mp (fun h=>ho (win_rectRatio_permitted hd Γ o x h))
  ext x
  simp [win_ratioShapeKernel,hz,schwartzInv_apply,Real.fourierInv_eq']
def win_shapeEnvelope (hd:0<d)(Γ:Finset (CoordinatePair d)):ℝ:=
  1+∑v:ShapeIndex Γ,Classical.choose (schwartz_one_add_decay
    (win_ratioShapeKernel hd Γ (fun s=>(v s).val)) (2*d))
lemma win_shapeEnvelope_pos (hd:0<d)(Γ:Finset (CoordinatePair d)):0<win_shapeEnvelope hd Γ:=by
  unfold win_shapeEnvelope
  have h:0≤∑v:ShapeIndex Γ,Classical.choose (schwartz_one_add_decay
    (win_ratioShapeKernel hd Γ (fun s=>(v s).val)) (2*d)):=
    Finset.sum_nonneg (fun v _=>(Classical.choose_spec (schwartz_one_add_decay
      (win_ratioShapeKernel hd Γ (fun s=>(v s).val)) (2*d))).1.le)
  linarith
lemma win_shapeKernel_envelope (hd:0<d)(Γ:Finset (CoordinatePair d))(o:Γ→ℤ)(x:EVec d):
    ‖win_ratioShapeKernel hd Γ o x‖*(1+‖x‖)^(2*d)≤ win_shapeEnvelope hd Γ:=by
  by_cases h:permittedOffsets Γ o
  · let v:ShapeIndex Γ:=fun s=>⟨o s,h s⟩
    let c:=fun v:ShapeIndex Γ=>Classical.choose (schwartz_one_add_decay (win_ratioShapeKernel hd Γ (fun s=>(v s).val)) (2*d))
    have H:‖win_ratioShapeKernel hd Γ o x‖*(1+‖x‖)^(2*d)≤ c v:=
      (Classical.choose_spec (schwartz_one_add_decay (win_ratioShapeKernel hd Γ (fun s=>(v s).val)) (2*d))).2 x
    refine H.trans ((Finset.single_le_sum (f:=c) (fun v _=>(Classical.choose_spec
      (schwartz_one_add_decay (win_ratioShapeKernel hd Γ (fun s=>(v s).val)) (2*d))).1.le)
      (Finset.mem_univ v)).trans ?_)
    unfold win_shapeEnvelope
    dsimp [c]
    linarith
  · rw [win_ratioShapeKernel_zero hd Γ o h]
    simp only [SchwartzMap.zero_apply,norm_zero,zero_mul]
    exact (win_shapeEnvelope_pos hd Γ).le


end

section
open Real Finset Complex
open scoped RealInnerProductSpace ComplexConjugate
variable [win : Window (n+1)]

def win_ratioRect (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)(f:DSpace n→ℂ):DSpace n→ℂ:=
  rectSchwartzConv (fun i=>dyadicRadius (j i)) (win_ratioShapeKernel (Nat.succ_pos n) Γ (ratioOffset Γ j l)) f

lemma win_ratioRect_fourier (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)
    {f:DSpace n→ℂ}(hf:Measurable f)(hfi:Integrable f)(ξ:DSpace n):
    𝓕 (win_ratioRect Γ j l f) ξ=
      ((∏i,dyadicCutoff ((2:ℝ)^(j i)*ξ i))*win_ratioProduct (Nat.succ_pos n) Γ l ξ)*𝓕 f ξ:=by
  unfold win_ratioRect
  rw [rectSchwartzConv_fourier _ _ hf hfi,win_ratioShapeKernel,schwartzInv_fourier]
  exact congrArg (·*𝓕 f ξ) (win_rectRatio_scaled (Nat.succ_pos n) Γ j l ξ)

lemma win_ratioRect_buffer_symbol (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)(ξ:DSpace n):
    ((∏i,dyadicCutoff ((2:ℝ)^(j i)*ξ i))*win_ratioProduct (Nat.succ_pos n) Γ l ξ)*
      (∏i,bufferCutoff ((2:ℝ)^(j i)*ξ i))=
      (∏i,dyadicCutoff ((2:ℝ)^(j i)*ξ i))*win_ratioProduct (Nat.succ_pos n) Γ l ξ:=by
  rw [mul_right_comm,←Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl (fun i _=>basic_buffer_product _)

lemma win_ratioRect_integrable (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)
    {f:DSpace n→ℂ}(hf:Measurable f)(hfi:Integrable f):Integrable (win_ratioRect Γ j l f):=
  rectSchwartzConv_integrable _ _ hf hfi
lemma win_ratioRect_measurable (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)
    {f:DSpace n→ℂ}(hf:Measurable f):Measurable (win_ratioRect Γ j l f):=
  rectSchwartzConv_measurable _ _ hf
lemma win_ratioRect_continuous (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)
    {f:DSpace n→ℂ}(hf:Continuous f){M:ℝ}(hM:∀x,‖f x‖≤ M):Continuous (win_ratioRect Γ j l f):=
  rectSchwartzConv_continuous _ _ hf hM

lemma win_ratioRect_fourier_integrable (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)
    {f:DSpace n→ℂ}(hf:Measurable f)(hfi:Integrable f)(hF:Integrable (𝓕 f)):
    Integrable (𝓕 (win_ratioRect Γ j l f)):=by
  have hM:∀ξ:DSpace n,‖(∏i,dyadicCutoff ((2:ℝ)^(j i)*ξ i))*win_ratioProduct (Nat.succ_pos n) Γ l ξ‖≤1:=by
    intro ξ
    rw [norm_mul,norm_prod]
    apply (mul_le_mul (Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun i _=>dyadicCutoff_bound _))
      (win_ratioProduct_bound (Nat.succ_pos n) Γ l ξ) (norm_nonneg _) (Finset.prod_nonneg fun _ _=>zero_le_one)).trans
    simp
  apply hF.norm.mono' (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner (win_ratioRect_integrable Γ j l hf hfi)).aestronglyMeasurable
  filter_upwards with ξ
  change ‖𝓕 (win_ratioRect Γ j l f) ξ‖≤‖𝓕 f ξ‖
  rw [win_ratioRect_fourier Γ j l hf hfi ξ,norm_mul]
  exact (mul_le_mul_of_nonneg_right (hM ξ) (norm_nonneg _)).trans_eq (one_mul _)

lemma win_ratioRect_buffer (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f)){M:ℝ}(hM:∀x,‖f x‖≤ M):
    win_ratioRect Γ j l (rectBuffer j f)=win_ratioRect Γ j l f:=by
  have hB:Continuous (rectBuffer j f):=tensorLP_continuous bufferAnnularSymbol id j hf hM
  have hBi:Integrable (rectBuffer j f):=tensorLP_integrable bufferAnnularSymbol id j hf.measurable hfi
  have hBM:∀x,‖rectBuffer j f x‖≤ M*(∫s:ℝ,‖schwartzInv bufferAnnularSymbol.φ s‖)^(n+1):=tensorLP_bound bufferAnnularSymbol id j hf.measurable hM
  have hEq:𝓕 (win_ratioRect Γ j l (rectBuffer j f))=𝓕 (win_ratioRect Γ j l f):=by
    funext ξ
    rw [win_ratioRect_fourier Γ j l hB.measurable hBi,rectBuffer_fourier j hf.measurable hfi,
      ←mul_assoc,win_ratioRect_buffer_symbol,win_ratioRect_fourier Γ j l hf.measurable hfi]
  have hF' := win_ratioRect_fourier_integrable Γ j l hf.measurable hfi hF
  have hF'' :Integrable (𝓕 (win_ratioRect Γ j l (rectBuffer j f))) :=hEq.symm ▸ hF'
  rw [←(win_ratioRect_continuous Γ j l hB hBM).fourierInv_fourier_eq (win_ratioRect_integrable Γ j l hB.measurable hBi) hF'',
    ←(win_ratioRect_continuous Γ j l hf hM).fourierInv_fourier_eq (win_ratioRect_integrable Γ j l hf.measurable hfi) hF',hEq]

lemma win_ratioRect_pair_buffer (Γ:Finset (CoordinatePair (n+1)))(j:Fin (n+1)→ℤ)(l:Γ→ℤ)
    {f g:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f)){M:ℝ}(hM:∀x,‖f x‖≤ M)
    (hg:Measurable g)(hgi:Integrable g):
    (∫x,g x*conj (win_ratioRect Γ j l f x))=∫x,rectBuffer j g x*conj (win_ratioRect Γ j l f x):=by
  have hR:=win_ratioRect_integrable Γ j l hf.measurable hfi
  have hRF:=win_ratioRect_fourier_integrable Γ j l hf.measurable hfi hF
  have hRc:=win_ratioRect_continuous Γ j l hf hM
  have hgiB:Integrable (rectBuffer j g):=tensorLP_integrable bufferAnnularSymbol id j hg hgi
  rw [←actual_fourier_parseval_pair hgi hR hRF hRc,←actual_fourier_parseval_pair hgiB hR hRF hRc]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [rectBuffer_fourier j hg hgi,win_ratioRect_fourier Γ j l hf.measurable hfi,map_mul,map_mul]
  have he:=congrArg conj (win_ratioRect_buffer_symbol Γ j l ξ)
  simp only [map_mul,rectBuffer_symbol_real] at he
  let A:=conj (∏i,dyadicCutoff ((2:ℝ)^(j i)*ξ i))*conj (win_ratioProduct (Nat.succ_pos n) Γ l ξ)
  let B:=∏i,bufferCutoff ((2:ℝ)^(j i)*ξ i)
  change A*B=A at he
  change 𝓕 g ξ*(A*conj (𝓕 f ξ))=B*𝓕 g ξ*(A*conj (𝓕 f ξ))
  calc
    _=𝓕 g ξ*(A*B)*conj (𝓕 f ξ):=by rw [he];ring
    _=_:=by ring

def win_rectFamilyC (Γ:Finset (CoordinatePair (n+1)))(p:ℝ):ℝ≥0∞:=
  (ENNReal.ofReal (win_shapeEnvelope (Nat.succ_pos n) Γ)*(16:ℝ≥0∞)^(n+1))^p*
  (axisVectorC p)^(n+1)*(Fintype.card (ShapeIndex Γ):ℝ≥0∞)^(p/2)*
  (smoothLPC bufferAnnularSymbol p)^(n+1)

theorem win_ratioRect_joint_energy (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))(S:Finset ℤ)
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f)){M:ℝ}(hM:∀x,‖f x‖≤ M)
    {p:ℝ}(hp:1<p):
    (∫⁻x,(∑b:J×(Fin (n+1)→S),ENNReal.ofReal (‖win_ratioRect Γ (fun i=>(b.2 i).val) b.1 f x‖^2))^(p/2)) ≤
     win_rectFamilyC Γ p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let I:=J×(Fin (n+1)→S)
  let j:=fun b:I=>fun i=>(b.2 i).val
  let k:=fun b:I=>win_ratioShapeKernel (Nat.succ_pos n) Γ (ratioOffset Γ (j b) b.1)
  let g:I→DSpace n→ℂ:=fun b x=>if permittedOffsets Γ (ratioOffset Γ (j b) b.1) then rectBuffer (j b) f x else 0
  have hg:∀b,Measurable (g b):=by
    intro b
    by_cases h:permittedOffsets Γ (ratioOffset Γ (j b) b.1)
    · simpa [g,h,rectBuffer] using tensorLP_measurable bufferAnnularSymbol id (j b) hf.measurable
    · simp [g,h]
  have hM0:0≤ M:=(norm_nonneg (f 0)).trans (hM 0)
  have hG:∀b x,‖g b x‖≤ M*(∫s:ℝ,‖schwartzInv bufferAnnularSymbol.φ s‖)^(n+1):=by
    intro b x
    unfold g
    split_ifs with h
    · exact tensorLP_bound bufferAnnularSymbol id (j b) hf.measurable hM x
    · simp only [norm_zero]
      positivity
  have he:∀b:I,rectSchwartzConv (fun i=>dyadicRadius (j b i)) (k b) (g b)=win_ratioRect Γ (j b) b.1 f:=by
    intro b
    by_cases h:permittedOffsets Γ (ratioOffset Γ (j b) b.1)
    · have he:g b=rectBuffer (j b) f:=by funext x;simp [g,h]
      rw [he]
      exact win_ratioRect_buffer Γ (j b) b.1 hf hfi hF hM
    · have hz:k b=0:=win_ratioShapeKernel_zero (Nat.succ_pos n) Γ (ratioOffset Γ (j b) b.1) h
      funext x
      unfold win_ratioRect
      change rectSchwartzConv _ (k b) (g b) x=rectSchwartzConv _ (k b) f x
      simp [hz,rectSchwartzConv,shiftConvolution]
  have H:=rectSchwartzConv_vector (fun (b:I) i=>dyadicRadius (j b i)) k (win_shapeEnvelope_pos (Nat.succ_pos n) Γ).le
    (fun b x=>win_shapeKernel_envelope (Nat.succ_pos n) Γ (ratioOffset Γ (j b) b.1) x) g hg hG hp
  simp_rw [he] at H
  refine H.trans ?_
  have hDup:∀x:DSpace n,(∑b:I,ENNReal.ofReal (‖g b x‖^2))^(p/2)≤
      (Fintype.card (ShapeIndex Γ):ℝ≥0∞)^(p/2)*(∑j:Fin (n+1)→S,
        ENNReal.ofReal (‖rectBuffer (fun i=>(j i).val) f x‖^2))^(p/2):=by
    intro x
    exact (ENNReal.rpow_le_rpow (rectBuffer_duplicate_energy Γ J S f x) (by linarith)).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ (by linarith))
  have hMeas:Measurable (fun x:DSpace n=>(∑j:Fin (n+1)→S,
        ENNReal.ofReal (‖rectBuffer (fun i=>(j i).val) f x‖^2))^(p/2)):=
    (Finset.univ.measurable_sum (fun j _=> ((tensorLP_measurable bufferAnnularSymbol id (fun i=>(j i).val) hf.measurable).norm.pow_const 2).ennreal_ofReal)).pow_const _
  refine (mul_le_mul_right (lintegral_mono hDup) _).trans ?_
  rw [lintegral_const_mul _ hMeas]
  have hLP:=tensorLP_vector (I:=Unit) bufferAnnularSymbol (n+1) id S (fun _=>f)
    (fun _=>hf.measurable) (fun _=>hfi) (fun _=>hM) hp
  simp only [Fintype.sum_unique] at hLP
  have hpow:∀x:DSpace n,(ENNReal.ofReal (‖f x‖^2))^(p/2)=ENNReal.ofReal (‖f x‖^p):=by
    intro x
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by linarith:0≤ p/2),←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]
    congr 2
    push_cast
    ring
  simp_rw [hpow] at hLP
  have hL: (∫⁻x:DSpace n,(∑j:Fin (n+1)→S,ENNReal.ofReal (‖rectBuffer (fun i=>(j i).val) f x‖^2))^(p/2)) ≤
      (smoothLPC bufferAnnularSymbol p)^(n+1)*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=hLP
  refine (mul_le_mul_right (mul_le_mul_right hL _) _).trans_eq ?_
  unfold win_rectFamilyC
  ring

def win_ratioRectSum (Γ:Finset (CoordinatePair (n+1)))(S:Finset ℤ)(l:Γ→ℤ)(f:DSpace n→ℂ)(x:DSpace n):ℂ:=
  ∑j:Fin (n+1)→S,win_ratioRect Γ (fun i=>(j i).val) l f x

lemma win_ratioRectSum_pair (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))(S:Finset ℤ)
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f)){M:ℝ}(hM:∀x,‖f x‖≤ M)
    (g:J→DSpace n→ℂ)(hg:∀l,BoundedData volume (g l)):
    (∫x,∑l:J,g l x*conj (win_ratioRectSum Γ S l f x))=
      ∫x,∑b:J×(Fin (n+1)→S),rectBuffer (fun i=>(b.2 i).val) (g b.1) x*
        conj (win_ratioRect Γ (fun i=>(b.2 i).val) b.1 f x):=by
  let I:=J×(Fin (n+1)→S)
  let j:=fun (b:I) i=>(b.2 i).val
  let H:=fun b:I=>win_ratioRect Γ (j b) b.1 f
  let G:=fun b:I=>rectBuffer (j b) (g b.1)
  have hi:∀b:I,Integrable (fun x=>g b.1 x*conj (H b x)):=by
    intro b
    have hI:=win_ratioRect_integrable Γ (j b) b.1 hf.measurable hfi
    have hIc : Integrable (fun x : DSpace n=>conj (H b x)) := by
      exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hI
    obtain ⟨hm,hi,N,hN,hBd⟩:=hg b.1
    simpa only [mul_comm] using hIc.bdd_mul (c:=N) hm.aestronglyMeasurable (Eventually.of_forall hBd)
  have hi':∀b:I,Integrable (fun x=>G b x*conj (H b x)):=by
    intro b
    have hI:=win_ratioRect_integrable Γ (j b) b.1 hf.measurable hfi
    have hIc : Integrable (fun x : DSpace n=>conj (H b x)) := by
      exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hI
    obtain ⟨hm,hi,N,hN,hBd⟩:=hg b.1
    have hmG:=tensorLP_measurable bufferAnnularSymbol id (j b) hm
    have hBG:=tensorLP_bound bufferAnnularSymbol id (j b) hm hBd
    simpa only [G,rectBuffer,mul_comm] using hIc.bdd_mul hmG.aestronglyMeasurable (Eventually.of_forall hBG)
  have hEq:∀x:DSpace n,(∑l:J,g l x*conj (win_ratioRectSum Γ S l f x))=
      ∑b:I,g b.1 x*conj (H b x):=by
    intro x
    simp only [win_ratioRectSum,map_sum,Finset.mul_sum,H,j]
    exact (Fintype.sum_prod_type (fun b:I=>g b.1 x*conj (win_ratioRect Γ (j b) b.1 f x))).symm
  simp_rw [hEq]
  rw [integral_finsetSum _ (fun b _=>hi b),integral_finsetSum _ (fun b _=>hi' b)]
  exact Finset.sum_congr rfl (fun b _=>win_ratioRect_pair_buffer Γ (j b) b.1 hf hfi hF hM (hg b.1).1 (hg b.1).2.1)

theorem win_ratioRectSum_square (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))(S:Finset ℤ)
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f)){M:ℝ}(hM:∀x,‖f x‖≤ M)
    {p:ℝ}(hp:1<p):
    (∫⁻x,(∑l:J,ENNReal.ofReal (‖win_ratioRectSum Γ S l f x‖^2))^(p/2)) ≤
      ((win_rectFamilyC Γ p)^(1/p)*((smoothLPC bufferAnnularSymbol (p/(p-1)))^(n+1))^(1/(p/(p-1)))*
        (∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p))^p:=by
  let F:=fun l:J=>win_ratioRectSum Γ S l f
  let I:=J×(Fin (n+1)→S)
  let j:=fun (b:I) i=>(b.2 i).val
  let H:=fun b:I=>win_ratioRect Γ (j b) b.1 f
  have hmH:∀b,Measurable (H b):=fun b=>win_ratioRect_measurable Γ (j b) b.1 hf.measurable
  have hMH:∀b:I,∃N:ℝ,0≤ N∧∀x,‖H b x‖≤ N:=by
    intro b
    refine ⟨M*(∫z:DSpace n,‖win_ratioShapeKernel (Nat.succ_pos n) Γ (ratioOffset Γ (j b) b.1) z‖),?_,?_⟩
    · have hM0:0≤ M:=(norm_nonneg (f 0)).trans (hM 0)
      positivity
    · exact fun x=>rectSchwartzConv_bound _ _ hf.measurable hM x
  let W:=fun b:I=>Classical.choose (hMH b)
  have hW:∀b,0≤ W b∧∀x,‖H b x‖≤ W b:=fun b=>Classical.choose_spec (hMH b)
  have hBF:∀l:J,∀x,‖F l x‖≤∑b:I,W b:=by
    intro l x
    unfold F win_ratioRectSum
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun j _=> (hW (l,j)).2 x)).trans ?_
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f:=fun l:J=>∑j:Fin (n+1)→S,W (l,j))
      (fun l _=>Finset.sum_nonneg fun j _=>(hW (l,j)).1) (Finset.mem_univ l)
  have hmF:∀l,Measurable (F l):=fun l=>Finset.univ.measurable_sum (fun j _=>win_ratioRect_measurable Γ _ l hf.measurable)
  apply generic_complex_vector_dual hmF (Finset.sum_nonneg (fun b _=>(hW b).1)) hBF hp
  intro g hg
  let q:=p/(p-1)
  have hq:1<q:=(lt_div_iff₀ (by linarith:0<p-1)).2 (by linarith)
  have hp0:0<p:=by linarith
  have hq0:0<q:=by linarith
  let G:=fun b:I=>rectBuffer (j b) (g b.1)
  have hmG:∀b,Measurable (G b):=fun b=>tensorLP_measurable bufferAnnularSymbol id (j b) (hg b.1).1
  have hEq:‖∫x,∑l:J,F l x*conj (g l x)‖=‖∫x,∑l:J,g l x*conj (F l x)‖:=by
    have hEq':(fun x=>∑l:J,F l x*conj (g l x))=(fun x=>conj (∑l:J,g l x*conj (F l x))):=by
      funext x
      simp only [map_sum,map_mul,Complex.conj_conj]
      apply Finset.sum_congr rfl
      intro l hl
      ring
    rw [hEq',integral_conj,norm_conj]
  rw [hEq,win_ratioRectSum_pair Γ J S hf hfi hF hM g hg]
  refine (complex_vector_pair_holder H G hmH hmG hp).trans ?_
  have hH:=win_ratioRect_joint_energy Γ J S hf hfi hF hM hp
  have hMG:∀l:J,∃N:ℝ,0≤ N∧∀x,‖g l x‖≤ N:=fun l=>(hg l).2.2
  let N:=fun l:J=>Classical.choose (hMG l)
  have hN:∀l,0≤ N l∧∀x,‖g l x‖≤ N l:=fun l=>Classical.choose_spec (hMG l)
  have hB:∀l:J,∀x,‖g l x‖≤∑l:J,N l:=fun l x=>(hN l).2 x |>.trans
    (Finset.single_le_sum (fun l _=>(hN l).1) (Finset.mem_univ l))
  have hG:=tensorLP_vector bufferAnnularSymbol (n+1) id S g (fun l=>(hg l).1) (fun l=>(hg l).2.1) hB hq
  have hGe:∀x,complexVecSq G x=∑j:Fin (n+1)→S,∑l:J,ENNReal.ofReal (‖tensorLP bufferAnnularSymbol id (fun i=>(j i).val) (g l) x‖^2):=by
    intro x
    rw [complexVecSq,Fintype.sum_prod_type,Finset.sum_comm]
    rfl
  let A:=∫⁻x,ENNReal.ofReal (‖f x‖^p)
  let B:=∫⁻x,(∑l:J,ENNReal.ofReal (‖g l x‖^2))^(q/2)
  have hH':(∫⁻x,complexVecSq H x^(p/2))≤ win_rectFamilyC Γ p*A:=hH
  have hG':(∫⁻x,complexVecSq G x^(q/2))≤(smoothLPC bufferAnnularSymbol q)^(n+1)*B:=by
    simp_rw [hGe]
    exact hG
  refine (mul_le_mul' (ENNReal.rpow_le_rpow hH' (by positivity)) (ENNReal.rpow_le_rpow hG' (by positivity))).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  change _= _ * B^(1/q)
  ring

def win_ratioAct (Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ)(f:DSpace n→ℂ):DSpace n→ℂ:=
  𝓕⁻ (fun ξ=>win_ratioProduct (Nat.succ_pos n) Γ l ξ*𝓕 f ξ)
lemma win_ratioAct_freq_integrable (Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ){f:DSpace n→ℂ}
    (hfi:Integrable f)(hF:Integrable (𝓕 f)):
    Integrable (fun ξ=>win_ratioProduct (Nat.succ_pos n) Γ l ξ*𝓕 f ξ):=by
  exact hF.bdd_mul (c:=1) (win_ratioProduct_measurable (Nat.succ_pos n) Γ l).aestronglyMeasurable
    (Eventually.of_forall fun ξ => win_ratioProduct_bound (Nat.succ_pos n) Γ l ξ)
lemma win_ratioAct_continuous (Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ){f:DSpace n→ℂ}
    (hfi:Integrable f)(hF:Integrable (𝓕 f)):Continuous (win_ratioAct Γ l f):=by
  unfold win_ratioAct
  have hC:Continuous (𝓕 (fun ξ:DSpace n=>win_ratioProduct (Nat.succ_pos n) Γ l ξ*𝓕 f ξ)):=VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
    (win_ratioAct_freq_integrable Γ l hfi hF)
  rw [show (𝓕⁻ (fun ξ:DSpace n=>win_ratioProduct (Nat.succ_pos n) Γ l ξ*𝓕 f ξ))=(fun x=>𝓕 (fun ξ:DSpace n=>win_ratioProduct (Nat.succ_pos n) Γ l ξ*𝓕 f ξ) (-x)) from funext (Real.fourierInv_eq_fourier_neg _)]
  exact hC.comp continuous_neg
lemma win_ratioRectSum_freq (Γ:Finset (CoordinatePair (n+1)))(N:ℕ)(l:Γ→ℤ)
    {f:DSpace n→ℂ}(hf:Measurable f)(hfi:Integrable f)(ξ:DSpace n):
    𝓕 (win_ratioRectSum Γ (dyadicBox N) l f) ξ=
      rectBoxMultiplier N ξ*(win_ratioProduct (Nat.succ_pos n) Γ l ξ*𝓕 f ξ):=by
  rw [Real.fourier_eq']
  unfold win_ratioRectSum
  simp_rw [smul_eq_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _=>?_)]
  swap
  · have hi:=win_ratioRect_integrable Γ (fun i=>(j i).val) l hf hfi
    apply hi.bdd_mul (c:=1)
    · exact (by fun_prop:Continuous (fun x:DSpace n=>cexp (↑(-2*π*⟪x,ξ⟫)*I))).aestronglyMeasurable
    · exact Eventually.of_forall fun x=>by rw [Complex.norm_exp];simp
  have he:∀j:Fin (n+1)→dyadicBox N,(∫x:DSpace n,cexp (↑(-2*π*⟪x,ξ⟫)*I)*win_ratioRect Γ (fun i=>(j i).val) l f x)=𝓕 (win_ratioRect Γ (fun i=>(j i).val) l f) ξ:=by
    intro j
    rw [Real.fourier_eq'] <;> rfl
  simp_rw [he,win_ratioRect_fourier Γ _ l hf hfi,mul_assoc,←Finset.sum_mul]
  rw [rectBoxMultiplier,Fintype.prod_sum]
lemma win_ratioRectSum_limit (Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ)
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f)){M:ℝ}(hM:∀x,‖f x‖≤ M)(x:DSpace n):
    Tendsto (fun N:ℕ=>win_ratioRectSum Γ (dyadicBox N) l f x) atTop (𝓝 (win_ratioAct Γ l f x)):=by
  have he:∀N,win_ratioRectSum Γ (dyadicBox N) l f=
      𝓕⁻ (fun ξ=>rectBoxMultiplier N ξ*(win_ratioProduct (Nat.succ_pos n) Γ l ξ*𝓕 f ξ)):=by
    intro N
    have hi:Integrable (win_ratioRectSum Γ (dyadicBox N) l f):=integrable_finsetSum _ (fun j _=>win_ratioRect_integrable Γ _ l hf.measurable hfi)
    have hc:Continuous (win_ratioRectSum Γ (dyadicBox N) l f):=continuous_finsetSum _ (fun j _=>win_ratioRect_continuous Γ _ l hf hM)
    have hiF:Integrable (𝓕 (win_ratioRectSum Γ (dyadicBox N) l f)):=by
      rw [funext (win_ratioRectSum_freq Γ N l hf.measurable hfi)]
      exact (win_ratioAct_freq_integrable Γ l hfi hF).bdd_mul (c:=1) (rectBoxMultiplier_measurable N).aestronglyMeasurable
        (Eventually.of_forall fun ξ=>rectBoxMultiplier_bound N ξ)
    rw [←hc.fourierInv_fourier_eq hi hiF,funext (win_ratioRectSum_freq Γ N l hf.measurable hfi)]
  simp_rw [he,win_ratioAct,Real.fourierInv_eq',smul_eq_mul]
  apply tendsto_integral_of_dominated_convergence (bound:=fun ξ=>‖𝓕 f ξ‖)
  · intro N
    exact ((by fun_prop:Continuous (fun ξ:DSpace n=>cexp (↑(2*π*⟪ξ,x⟫)*I))).measurable.mul
      ((rectBoxMultiplier_measurable N).mul (win_ratioProduct_measurable (Nat.succ_pos n) Γ l |>.mul (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hfi).measurable))).aestronglyMeasurable
  · exact hF.norm
  · intro N
    filter_upwards with ξ
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_exp]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,Real.exp_zero,one_mul]
    exact (mul_le_mul (rectBoxMultiplier_bound N ξ)
      (mul_le_mul_of_nonneg_right (win_ratioProduct_bound (Nat.succ_pos n) Γ l ξ) (norm_nonneg _))
      (by positivity) zero_le_one).trans_eq (by simp)
  · filter_upwards [ae_coordinate_nonzero (n:=n)] with ξ hξ
    exact tendsto_const_nhds.congr' (by filter_upwards [rectBoxMultiplier_eventually_one hξ] with N hN; simp [hN])

def win_actualRatioC (Γ:Finset (CoordinatePair (n+1)))(p:ℝ):ℝ≥0∞:=
  ((win_rectFamilyC Γ p)^(1/p)*((smoothLPC bufferAnnularSymbol (p/(p-1)))^(n+1))^(1/(p/(p-1))))^p
lemma win_actualRatioC_finite (Γ:Finset (CoordinatePair (n+1))){p:ℝ}(hp:1<p):
    win_actualRatioC Γ p≠⊤:=by
  have hq:1<p/(p-1):=(lt_div_iff₀ (by linarith:0<p-1)).2 (by linarith)
  have hp0:0<p:=by linarith
  have hq0:0<p/(p-1):=by linarith
  have hR:win_rectFamilyC Γ p≠⊤:=by
    unfold win_rectFamilyC
    apply ENNReal.mul_ne_top
    · apply ENNReal.mul_ne_top
      · apply ENNReal.mul_ne_top
        · exact ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))
        · exact ENNReal.pow_ne_top (axisVectorC_finite hp)
      · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp)
    · exact ENNReal.pow_ne_top (smoothLPC_finite _ hp)
  unfold win_actualRatioC
  exact ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hR)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.pow_ne_top (smoothLPC_finite _ hq))))

theorem win_actual_ratio_square (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f)){M:ℝ}(hM:∀x,‖f x‖≤ M)
    {p:ℝ}(hp:1<p):
    (∫⁻x,(∑l:J,ENNReal.ofReal (‖win_ratioAct Γ l f x‖^2))^(p/2))≤
      win_actualRatioC Γ p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  have hp0:0<p:=by linarith
  let F:ℕ→DSpace n→ℝ≥0∞:=fun N x=>(∑l:J,ENNReal.ofReal (‖win_ratioRectSum Γ (dyadicBox N) l f x‖^2))^(p/2)
  have hm:∀N,Measurable (F N):=fun N=>(Finset.univ.measurable_sum (fun (l:J) _=>
    ((Finset.univ.measurable_sum (fun (j:Fin (n+1)→dyadicBox N) _=>win_ratioRect_measurable Γ (fun i=>(j i).val) l hf.measurable)).norm.pow_const 2).ennreal_ofReal)).pow_const _
  have hP:∀x:DSpace n,(∑l:J,ENNReal.ofReal (‖win_ratioAct Γ l f x‖^2))^(p/2)≤ liminf (fun N=>F N x) atTop:=by
    intro x
    have hT:Tendsto (fun N=>∑l:J,ENNReal.ofReal (‖win_ratioRectSum Γ (dyadicBox N) l f x‖^2)) atTop
      (𝓝 (∑l:J,ENNReal.ofReal (‖win_ratioAct Γ l f x‖^2))):=by
      apply tendsto_finsetSum
      intro l hl
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((win_ratioRectSum_limit Γ l hf hfi hF hM x).norm.pow 2)
    exact ((ENNReal.continuous_rpow_const (y:=p/2)).continuousAt.tendsto.comp hT).liminf_eq.ge
  refine (lintegral_mono hP).trans ((lintegral_liminf_le hm).trans ?_)
  have hBd:∀N,(∫⁻x,F N x)≤ win_actualRatioC Γ p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
    intro N
    refine (win_ratioRectSum_square Γ J (dyadicBox N) hf hfi hF hM hp).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,←ENNReal.rpow_mul,show (1/p)*p=1 by field_simp [hp0.ne'],ENNReal.rpow_one]
    rfl
  exact (liminf_le_liminf (Eventually.of_forall hBd)).trans_eq (liminf_const _)

lemma win_ratioAct_add_schwartz (Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ)
    (f g:SchwartzMap (DSpace n) ℂ):
    win_ratioAct Γ l (f+g)=win_ratioAct Γ l f+win_ratioAct Γ l g:=by
  unfold win_ratioAct
  change 𝓕⁻ (fun ξ=>win_ratioProduct (Nat.succ_pos n) Γ l ξ * 𝓕 ((f:DSpace n→ℂ)+(g:DSpace n→ℂ)) ξ)=_
  rw [fourier_add_actual f.integrable g.integrable]
  have he:(fun ξ=>win_ratioProduct (Nat.succ_pos n) Γ l ξ * (𝓕 (f:DSpace n→ℂ)+𝓕 (g:DSpace n→ℂ)) ξ)=
      (fun ξ=>win_ratioProduct (Nat.succ_pos n) Γ l ξ * 𝓕 (f:DSpace n→ℂ) ξ)+
      (fun ξ=>win_ratioProduct (Nat.succ_pos n) Γ l ξ * 𝓕 (g:DSpace n→ℂ) ξ):=by
    funext ξ; simp only [Pi.add_apply,mul_add]
  rw [he,ifourier_add_actual (win_ratioAct_freq_integrable Γ l f.integrable (schwartz_fourier_integrable f))
    (win_ratioAct_freq_integrable Γ l g.integrable (schwartz_fourier_integrable g))]
lemma win_ratioAct_smul_schwartz (Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ)
    (f:SchwartzMap (DSpace n) ℂ)(c:ℂ):
    win_ratioAct Γ l (c•f)=c•win_ratioAct Γ l f:=by
  unfold win_ratioAct
  change 𝓕⁻ (fun ξ=>win_ratioProduct (Nat.succ_pos n) Γ l ξ * 𝓕 (c•(f:DSpace n→ℂ)) ξ)=_
  rw [fourier_smul_actual]
  have he:(fun ξ=>win_ratioProduct (Nat.succ_pos n) Γ l ξ*(c•𝓕 (f:DSpace n→ℂ)) ξ)=
      c•(fun ξ=>win_ratioProduct (Nat.succ_pos n) Γ l ξ*𝓕 (f:DSpace n→ℂ) ξ):=by
    funext ξ; simp only [Pi.smul_apply,smul_eq_mul];ring
  rw [he,ifourier_smul_actual]

def win_ratioVector (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (f:SchwartzMap (DSpace n) ℂ)(x:DSpace n):EuclideanSpace ℂ J:=
  WithLp.toLp 2 fun l : J => win_ratioAct Γ l.val f x
lemma win_ratioVector_continuous (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (f:SchwartzMap (DSpace n) ℂ):Continuous (win_ratioVector Γ J f):=by
  exact (PiLp.continuous_toLp 2 (fun _:J=>ℂ)).comp
    (continuous_pi fun l : J =>win_ratioAct_continuous Γ l.val f.integrable (schwartz_fourier_integrable f))
lemma win_ratioVector_add (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (f g:SchwartzMap (DSpace n) ℂ):
    win_ratioVector Γ J (f+g)=win_ratioVector Γ J f+win_ratioVector Γ J g:=by
  funext x
  apply PiLp.ext
  intro l
  exact congrFun (win_ratioAct_add_schwartz Γ l.val f g) x
lemma win_ratioVector_smul (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (f:SchwartzMap (DSpace n) ℂ)(c:ℂ):
    win_ratioVector Γ J (c•f)=c•win_ratioVector Γ J f:=by
  funext x
  apply PiLp.ext
  intro l
  exact congrFun (win_ratioAct_smul_schwartz Γ l.val f c) x
lemma win_ratioVector_power (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (f:SchwartzMap (DSpace n) ℂ)(x:DSpace n)(p:ℝ):
    ‖win_ratioVector Γ J f x‖ₑ^p=(∑l:J,ENNReal.ofReal (‖win_ratioAct Γ l f x‖^2))^(p/2):=by
  have he:‖win_ratioVector Γ J f x‖ₑ^2=∑l:J,ENNReal.ofReal (‖win_ratioAct Γ l f x‖^2):=by
    rw [←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _) 2,PiLp.norm_sq_eq_of_L2]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)] <;> rfl
  rw [←he,←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
  congr 1
  push_cast
  ring

lemma win_ratioVector_energy (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (f:SchwartzMap (DSpace n) ℂ){p:ℝ}(hp:1<p):
    (∫⁻x,‖win_ratioVector Γ J f x‖ₑ^p)≤ win_actualRatioC Γ p*(∫⁻x,‖f x‖ₑ^p):=by
  obtain ⟨M,_,hBound⟩:=f.decay 0 0
  have hB:∀x,‖f x‖≤ M:=by intro x;simpa using hBound x
  simp_rw [win_ratioVector_power]
  have H:=win_actual_ratio_square Γ J f.continuous f.integrable (schwartz_fourier_integrable f) hB hp
  have hE:(fun x:DSpace n=>ENNReal.ofReal (‖f x‖^p))=(fun x=>‖f x‖ₑ^p):=by
    funext x
    rw [←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith:0≤ p),ofReal_norm]
  rwa [hE] at H

lemma win_ratioVector_memLp (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (f:SchwartzMap (DSpace n) ℂ){p:ℝ}(hp:1<p):
    MemLp (win_ratioVector Γ J f) (ENNReal.ofReal p) volume:=by
  have hp0:0<p:=by linarith
  have hn := ENNReal.ofReal_ne_zero_iff.mpr hp0
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top hn ENNReal.ofReal_ne_top
    (win_ratioVector_continuous Γ J f).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  have hf : (∫⁻ x, ‖f x‖ₑ ^ p) < ⊤ := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      (memLp_iff_lintegral_rpow_eNorm_lt_top hn ENNReal.ofReal_ne_top
        f.continuous.aestronglyMeasurable).mp (f.memLp _ hn volume)
  exact lt_of_le_of_lt (win_ratioVector_energy Γ J f hp)
    (ENNReal.mul_ne_top (win_actualRatioC_finite Γ hp) hf.ne).lt_top

def win_ratioVectorC (Γ:Finset (CoordinatePair (n+1)))(p:ℝ):ℝ:=((win_actualRatioC Γ p)^(1/p)).toReal
lemma win_ratioVectorC_nonneg (Γ:Finset (CoordinatePair (n+1)))(p:ℝ):0≤ win_ratioVectorC Γ p:=ENNReal.toReal_nonneg
lemma win_ratioVector_norm_bound (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (f:SchwartzMap (DSpace n) ℂ){p:ℝ}(hp:1<p):
    ‖(win_ratioVector_memLp Γ J f hp).toLp (win_ratioVector Γ J f)‖≤ win_ratioVectorC Γ p*‖f.toLp (ENNReal.ofReal p) volume‖:=by
  have hp0:0<p:=by linarith
  rw [Lp.norm_toLp,SchwartzMap.norm_toLp]
  have h:(eLpNorm (win_ratioVector Γ J f) (ENNReal.ofReal p) volume)≤
    (win_actualRatioC Γ p)^(1/p)*eLpNorm (f:DSpace n→ℂ) (ENNReal.ofReal p) volume:=by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top (win_ratioVector_continuous Γ J f).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top f.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le,←ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    exact ENNReal.rpow_le_rpow (win_ratioVector_energy Γ J f hp) (by positivity)
  have hFin:((win_actualRatioC Γ p)^(1/p)*eLpNorm (f:DSpace n→ℂ) (ENNReal.ofReal p) volume)≠⊤:=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (win_actualRatioC_finite Γ hp)) (f.eLpNorm_lt_top _ volume).ne
  simpa only [ENNReal.toReal_mul,win_ratioVectorC] using ENNReal.toReal_mono hFin h

def win_ratioVectorSchwartzLinear (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ)) {p:ℝ}(hp:1<p)
    [Fact (1≤ ENNReal.ofReal p)]:
    SchwartzMap (DSpace n) ℂ →ₗ[ℂ] Lp (EuclideanSpace ℂ J) (ENNReal.ofReal p) (volume:Measure (DSpace n)) where
  toFun f:=(win_ratioVector_memLp Γ J f hp).toLp (win_ratioVector Γ J f)
  map_add' f g:=by
    rw [←MemLp.toLp_add]
    exact (MemLp.toLp_eq_toLp_iff _ _).mpr (Filter.Eventually.of_forall (congrFun (win_ratioVector_add Γ J f g)))
  map_smul' c f:=by
    rw [←MemLp.toLp_const_smul]
    exact (MemLp.toLp_eq_toLp_iff _ _).mpr (Filter.Eventually.of_forall (congrFun (win_ratioVector_smul Γ J f c)))


end

section
variable [win : Window (n+1)]

theorem win_actual_ratio_square_Lp (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    {p:ℝ}(hp:1<p) [Fact (1≤ ENNReal.ofReal p)]:
    ∃ T:Lp ℂ (ENNReal.ofReal p) (volume:Measure (DSpace n)) →L[ℂ]
          Lp (EuclideanSpace ℂ J) (ENNReal.ofReal p) (volume:Measure (DSpace n)),
      (∀ f:SchwartzMap (DSpace n) ℂ,T (f.toLp (ENNReal.ofReal p) volume)=
        (win_ratioVector_memLp Γ J f hp).toLp (win_ratioVector Γ J f)) ∧
      (∀ f,‖T f‖≤ win_ratioVectorC Γ p*‖f‖) :=by
  let A := (SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) (volume : Measure (DSpace n))).toLinearMap
  let L := win_ratioVectorSchwartzLinear Γ J hp
  have hA : DenseRange A := actual_schwartz_dense_Lp (n+1) (ENNReal.ofReal p) ENNReal.ofReal_ne_top
  have hL : ∀ f, ‖L f‖ ≤ win_ratioVectorC Γ p * ‖A f‖ := fun f => win_ratioVector_norm_bound Γ J f hp
  exact ⟨L.extendOfNorm A,fun f => LinearMap.extendOfNorm_eq hA ⟨_,hL⟩ f,
    fun f => LinearMap.norm_extendOfNorm_apply_le hA _ hL f⟩

variable {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

def win_actualRatioVectorOp (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))(hp:1<p):
    RatioLpInput n p →L[ℂ] Lp (EuclideanSpace ℂ J) (ENNReal.ofReal p) (volume:Measure (DSpace n)):=
  Classical.choose (win_actual_ratio_square_Lp Γ J hp)
lemma win_actualRatioVectorOp_schwartz (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))(hp:1<p)
    (f:SchwartzMap (DSpace n) ℂ):
    win_actualRatioVectorOp Γ J hp (f.toLp (ENNReal.ofReal p) volume)=
      (win_ratioVector_memLp Γ J f hp).toLp (win_ratioVector Γ J f):=
  (Classical.choose_spec (win_actual_ratio_square_Lp Γ J hp)).1 f
lemma win_actualRatioVectorOp_norm (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))(hp:1<p)
    (f:RatioLpInput n p):‖win_actualRatioVectorOp Γ J hp f‖≤ win_ratioVectorC Γ p*‖f‖:=
  (Classical.choose_spec (win_actual_ratio_square_Lp Γ J hp)).2 f

def win_actualRatioCoordinateOp (Γ:Finset (CoordinatePair (n+1)))(j:Γ→ℤ)(hp:1<p):
    RatioLpInput n p →L[ℂ] RatioLpInput n p :=
  (ContinuousLinearMap.compLpL (ENNReal.ofReal p) (volume:Measure (DSpace n))
    (EuclideanSpace.proj (𝕜:=ℂ) (⟨j,Finset.mem_singleton_self j⟩:({j}:Finset (Γ→ℤ))))).comp
      (win_actualRatioVectorOp Γ {j} hp)

lemma win_ratioVector_coordinate_on_schwartz (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (hp:1<p)(j:J)(f:SchwartzMap (DSpace n) ℂ):
    (EuclideanSpace.proj (𝕜:=ℂ) j).compLpL (ENNReal.ofReal p) volume
      (win_actualRatioVectorOp Γ J hp (f.toLp (ENNReal.ofReal p) volume))
      =ᵐ[(volume:Measure (DSpace n))] win_ratioAct Γ j.val f:=by
  rw [win_actualRatioVectorOp_schwartz]
  filter_upwards [(EuclideanSpace.proj (𝕜:=ℂ) j).coeFn_compLpL
      ((win_ratioVector_memLp Γ J f hp).toLp (win_ratioVector Γ J f)),
    (win_ratioVector_memLp Γ J f hp).coeFn_toLp] with x h1 h2
  rw [h1,h2] <;> rfl

theorem win_actual_ratio_coordinate_compat (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    (hp:1<p)(j:J)(f:RatioLpInput n p):
    (EuclideanSpace.proj (𝕜:=ℂ) j).compLpL (ENNReal.ofReal p) volume
      (win_actualRatioVectorOp Γ J hp f)=win_actualRatioCoordinateOp Γ j.val hp f:=by
  let A:RatioLpInput n p→L[ℂ]RatioLpInput n p:=
    ((EuclideanSpace.proj (𝕜:=ℂ) j).compLpL (ENNReal.ofReal p) volume).comp (win_actualRatioVectorOp Γ J hp)
  let B:=win_actualRatioCoordinateOp Γ j.val hp
  have hDense: DenseRange (fun g:SchwartzMap (DSpace n) ℂ=>g.toLp (ENNReal.ofReal p) volume):=
    actual_schwartz_dense_Lp (n+1) (ENNReal.ofReal p) ENNReal.ofReal_ne_top
  change A f=B f
  refine hDense.induction_on (p:=fun u:RatioLpInput n p=>A u=B u) f
    (isClosed_eq A.continuous B.continuous) ?_
  intro g
  apply Lp.ext
  exact (win_ratioVector_coordinate_on_schwartz Γ J hp j g).trans
    (win_ratioVector_coordinate_on_schwartz Γ {j.val} hp ⟨j.val,Finset.mem_singleton_self _⟩ g).symm

lemma action_test (Γ : Finset (PairIndex (n+1))) (μ : Γ → ℤ)
    (f : SchwartzMap (Vec (n+1)) ℂ) :
    win_ratioAct Γ μ f = multiplierTest (@Window.θ _ win) Γ μ f := by
  have hz : (@Window.θ _ win) 0 = 0 := by
    by_contra h
    exact (not_lt_of_ge (by unfold ratioLower; positivity))
      (nonzero_window (Nat.succ_pos n) h).1
  have hs (ξ : Vec (n+1)) :
      win_ratioProduct (Nat.succ_pos n) Γ μ ξ = symbol (@Window.θ _ win) Γ μ ξ := by
    unfold win_ratioProduct symbol
    apply Finset.prod_congr rfl
    intro σ _
    unfold win_ratioFactor kappa
    split_ifs with he
    · simp [he,hz]
    · rfl
  have hF (ξ : Vec (n+1)) : 𝓕 (f : Vec (n+1) → ℂ) ξ =
      ∫ y : Vec (n+1), Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) * f y := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with y
    rw [smul_eq_mul]
    congr 2
    push_cast
    ring
  funext x
  unfold win_ratioAct multiplierTest
  rw [Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with ξ
  rw [smul_eq_mul,hs,hF,← mul_assoc,real_inner_comm x ξ]
  congr 3
  push_cast
  ring

lemma square (Γ : Finset (PairIndex (n+1))) (J : Finset (Γ → ℤ))
    (hp : 1 < p) (f : LpC (n+1) p) :
    eLpNorm (fun x => Real.sqrt (∑ μ ∈ J, ‖win_actualRatioCoordinateOp Γ μ hp f x‖ ^ 2))
      (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (win_ratioVectorC Γ p) *
        eLpNorm (f : Vec (n+1) → ℂ) (ENNReal.ofReal p) volume := by
  let v := win_actualRatioVectorOp Γ J hp f
  have hAE : ∀ᵐ x ∂(volume : Measure (DSpace n)),
      ∀ j : J, (v x) j = win_actualRatioCoordinateOp Γ j.val hp f x := by
    rw [ae_all_iff]
    intro j
    have H := (EuclideanSpace.proj (𝕜:=ℂ) j).coeFn_compLpL v
    rw [show v = win_actualRatioVectorOp Γ J hp f from rfl,
      win_actual_ratio_coordinate_compat Γ J hp j f] at H
    exact H.symm
  have he : (fun x => Real.sqrt (∑ μ ∈ J, ‖win_actualRatioCoordinateOp Γ μ hp f x‖ ^ 2))
      =ᵐ[volume] (fun x => ‖v x‖) := by
    filter_upwards [hAE] with x hx
    have hsq : ‖v x‖ ^ 2 = ∑ μ ∈ J, ‖win_actualRatioCoordinateOp Γ μ hp f x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp_rw [hx]
      rw [Finset.univ_eq_attach J,
        Finset.sum_attach J (fun μ => ‖win_actualRatioCoordinateOp Γ μ hp f x‖ ^ 2)]
    rw [← hsq,Real.sqrt_sq (norm_nonneg _)]
  rw [eLpNorm_congr_ae he,eLpNorm_norm _ (Lp.aestronglyMeasurable v),
    ← Lp.eNorm_def v,← Lp.eNorm_def f,← ofReal_norm v,← ofReal_norm f,
    ← ENNReal.ofReal_mul (win_ratioVectorC_nonneg Γ p)]
  exact ENNReal.ofReal_le_ofReal (win_actualRatioVectorOp_norm Γ J hp f)

end
end PairPort

set_option maxHeartbeats 1500000 in
/-- Lemma 8.1. The extensions are constructed in the conclusion, with their
Schwartz actions prescribed by Fourier integrals. The bound is uniform in Γ and J. -/
theorem pair_square_function (m : ℕ) (hm : 2 ≤ m) :
    (∃ θ : ℝ → ℝ, Cutoff m θ) ∧
    ∀ θ : ℝ → ℝ, Cutoff m θ → ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧
    ∀ Γ : Finset (PairIndex m), Γ.Nonempty →
      ∃ K : (↥Γ → ℤ) → (LpC m p →ₗ[ℂ] LpC m p),
        (∀ μ, ∀ f : SchwartzMap (Vec m) ℂ,
          (K μ (f.toLp (ENNReal.ofReal p) volume) : Vec m → ℂ) =ᵐ[volume]
            multiplierTest θ Γ μ f) ∧
        ∀ J : Finset (↥Γ → ℤ), ∀ f : LpC m p,
          eLpNorm (fun x => Real.sqrt (∑ μ ∈ J, ‖K μ f x‖ ^ 2)) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal C * eLpNorm (f : Vec m → ℂ) (ENNReal.ofReal p) volume := by
  classical
  refine ⟨PairPort.cutoff_exists (by omega),?_⟩
  intro θ hθ p hp
  cases m with
  | zero => omega
  | succ n =>
    letI : PairPort.Window (n+1) := ⟨θ,hθ⟩
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
    let C := ∑ Γ : Finset (PairIndex (n+1)), PairPort.win_ratioVectorC Γ p
    have hC : 0 ≤ C := Finset.sum_nonneg fun Γ' _ => PairPort.win_ratioVectorC_nonneg Γ' p
    refine ⟨1+C,by linarith,?_⟩
    intro Γ _
    refine ⟨fun μ => (PairPort.win_actualRatioCoordinateOp Γ μ hp).toLinearMap,?_,?_⟩
    · intro μ f
      have ha := PairPort.win_ratioVector_coordinate_on_schwartz Γ {μ} hp
        ⟨μ,Finset.mem_singleton_self μ⟩ f
      exact ha.trans (Eventually.of_forall (congrFun (PairPort.action_test Γ μ f)))
    · intro J f
      apply (PairPort.square Γ J hp f).trans
      have hle : PairPort.win_ratioVectorC Γ p ≤ C := Finset.single_le_sum
        (f := fun Γ' : Finset (PairIndex (n+1)) => PairPort.win_ratioVectorC Γ' p)
        (fun Γ' _ => PairPort.win_ratioVectorC_nonneg Γ' p) (Finset.mem_univ Γ)
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

namespace AnalyticPort
open scoped Classical
set_option maxHeartbeats 3000000

/-- Restrict a separating coordinate list and retain a basis in the original
order. The order matters because the dyadic slices are half open. -/
lemma ordered_coordinates {r m : ℕ} (g : Fin m → Form r)
    (h : ∀ x, (∀ i, g i x = 0) → x = 0) :
    ∃ a : Fin r → Fin m, StrictMono a ∧ LinearIndependent ℝ (g ∘ a) := by
  obtain ⟨κ,j,hj,hspan,hli⟩ := exists_linearIndependent' ℝ g
  letI : Fintype κ := Fintype.ofInjective j hj
  letI : LinearOrder κ := LinearOrder.lift' j hj
  let L : Vec r →ₗ[ℝ] (κ → ℝ) := LinearMap.pi (g ∘ j)
  have hL : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' (i : κ) : g (j i) x = 0 := congrFun (LinearMap.mem_ker.mp hx) i
    apply h x
    intro i
    have hg : g i ∈ Submodule.span ℝ (range (g ∘ j)) := by
      rw [hspan]
      exact Submodule.subset_span (mem_range_self i)
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hg
    have he := LinearMap.congr_fun hc x
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,Function.comp_apply,hx',
      smul_zero,Finset.sum_const_zero] at he
    exact he.symm
  have hr : r ≤ Fintype.card κ := by
    have H := LinearMap.finrank_le_finrank_of_injective (f := L) hL
    rw [finrank_euclideanSpace_fin,Module.finrank_pi] at H
    exact H
  have hk : Fintype.card κ ≤ r := by
    have H := hli.fintype_card_le_finrank
    change Fintype.card κ ≤ Module.finrank ℝ (Module.Dual ℝ (Vec r)) at H
    rw [Subspace.dual_finrank_eq,finrank_euclideanSpace_fin] at H
    exact H
  let e := Fintype.orderIsoFinOfCardEq κ (le_antisymm hk hr)
  exact ⟨j ∘ e,fun _ _ hlt => e.strictMono hlt,hli.comp e e.injective⟩

/-- Recursing on the inverse image permits each child to use a different
containing subspace. No injectivity of a chart off its own subspace is needed. -/
lemma pull_complexity {b : ℕ} {S : Set (Vec D)} (h : Complexity false b S)
    {n : ℕ} (A : Vec n →ₗ[ℝ] Vec D) (hA : Function.Injective A) :
    Directional.Complexity n b (A ⁻¹' S) := by
  induction b generalizing S n with
  | zero =>
    rw [Complexity] at h
    rcases (A ⁻¹' S).eq_empty_or_nonempty with he | ⟨v,hv⟩
    · rw [he]
      exact Directional.complexity_empty _ _
    · refine Directional.Complexity.axis _ v ?_
      intro x hx
      obtain ⟨c,_,hc⟩ := h (A v) hv (A x) hx
      exact ⟨c,hA (by rw [map_smul]; exact hc)⟩
  | succ b ih =>
    rw [Complexity] at h
    rcases h with ⟨U,V,rfl,hU,hV⟩ | ⟨W,hSW,m,_,T,hT,_,hz,hs⟩
    · rw [preimage_union]
      exact Directional.Complexity.union (ih hU A hA) (ih hV A hA)
    let P := W.comap A
    let r := Module.finrank ℝ P
    let E : Vec r ≃ₗ[ℝ] P := LinearEquiv.ofFinrankEq _ _
      (by rw [finrank_euclideanSpace_fin])
    let B := P.subtype.comp E.toLinearMap
    have hB : Function.Injective B := Subtype.val_injective.comp E.injective
    let L := A.comp B
    have hL : Function.Injective L := hA.comp hB
    let R := L ⁻¹' S
    have he : B '' R = A ⁻¹' S := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact hy
      · intro hx
        let w : P := ⟨x,hSW hx⟩
        have hw : B (E.symm w) = x := by
          change (E (E.symm w)).val = x
          rw [E.apply_symm_apply]
        refine ⟨E.symm w,?_,hw⟩
        change A (B (E.symm w)) ∈ S
        rwa [hw]
    rw [← he]
    apply Directional.Complexity.linearImage B hB R
    by_cases hr : 2 ≤ r
    · let g : Fin m → Form r := fun i => (Directional.coordForm i).comp (T.comp L)
      have hsep (x : Vec r) (hx : ∀ i, g i x = 0) : x = 0 := by
        have hx' : T (L x) = 0 := PiLp.ext fun i => hx i
        have hW : L x ∈ W := (E x).property
        have hw : (⟨L x,hW⟩ : W) = 0 := hT.1 (by change T (L x) = T 0; rw [hx',map_zero])
        apply hL
        rw [map_zero]
        exact congrArg Subtype.val hw
      obtain ⟨a,ha,hli⟩ := ordered_coordinates g hsep
      let U := Directional.formCoordinateEquiv (g ∘ a) hli
      have hU (i : Fin r) : (Directional.coordForm i).comp U.toLinearMap = g (a i) :=
        Directional.formCoordinateEquiv_form _ _ _
      refine Directional.Complexity.slice hr U R ?_ ?_
      · intro i
        simp only [Directional.coordinateZero,hU]
        exact ih (hz (a i)) L hL
      · intro i j hij l
        rw [hU,hU]
        exact ih (hs (a i) (a j) (ha hij) l) L hL
    · exact Directional.complexity_ambient_small r _ (by omega) R

lemma to_old {b : ℕ} {S : Set (Vec D)} (h : Complexity false b S) :
    Directional.Complexity D b S := pull_complexity h LinearMap.id Function.injective_id

def Representatives (S : Set (Vec D)) : Prop :=
  ∃ R : Set (Vec D), R.Countable ∧ R ⊆ S ∧ Directional.AxisCover S R

lemma reps_union {S T : Set (Vec D)} (h : Representatives S) (k : Representatives T) :
    Representatives (S ∪ T) := by
  obtain ⟨U,hu,hU,hc⟩ := h
  obtain ⟨V,hv,hV,hd⟩ := k
  refine ⟨U ∪ V, hu.union hv, union_subset_union hU hV, ?_⟩
  rintro u (hu | hu)
  · obtain ⟨v,hv,he⟩ := hc u hu
    exact ⟨v,Or.inl hv,he⟩
  · obtain ⟨v,hv,he⟩ := hd u hu
    exact ⟨v,Or.inr hv,he⟩

lemma reps_iUnion (F : ℤ → Set (Vec D)) (h : ∀ i, Representatives (F i)) :
    Representatives (⋃ i, F i) := by
  unfold Representatives at h
  choose R hc hR ha using h
  refine ⟨⋃ i, R i,countable_iUnion hc,iUnion_mono hR,?_⟩
  intro u hu
  obtain ⟨i,hi⟩ := mem_iUnion.mp hu
  obtain ⟨v,hv,he⟩ := ha i u hi
  exact ⟨v,mem_iUnion.mpr ⟨i,hv⟩,he⟩

lemma representatives {b : ℕ} {S : Set (Vec D)} (h : Complexity false b S) :
    Representatives S := by
  induction b generalizing S with
  | zero =>
    rw [Complexity] at h
    rcases S.eq_empty_or_nonempty with he | ⟨u,hu⟩
    · exact ⟨S,by simp [he],Subset.rfl,fun x hx => ⟨x,hx,1,one_ne_zero,(one_smul ℝ x).symm⟩⟩
    · exact ⟨{u},countable_singleton _,singleton_subset_iff.mpr hu,
        fun v hv => ⟨u,rfl,h u hu v hv⟩⟩
  | succ b ih =>
    rw [Complexity] at h
    rcases h with ⟨U,V,rfl,hU,hV⟩ | ⟨W,hSW,m,hm,T,_,_,hz,hs⟩
    · exact reps_union (ih hU) (ih hV)
    let i : Fin m := ⟨0,by omega⟩
    let j : Fin m := ⟨1,by omega⟩
    have hij : i < j := by change (0:ℕ) < 1; decide
    have he : S = {x ∈ S | T x i = 0} ∪ {x ∈ S | T x j = 0} ∪
        ⋃ l : ℤ, slice S T i j l := by
      ext x
      constructor
      · intro hx
        by_cases hi : T x i = 0
        · exact Or.inl (Or.inl ⟨hx,hi⟩)
        by_cases hj : T x j = 0
        · exact Or.inl (Or.inr ⟨hx,hj⟩)
        obtain ⟨l,hl⟩ := exists_mem_Ioc_zpow (abs_pos.mpr (div_ne_zero hj hi))
          (by norm_num : (1:ℝ) < 2)
        exact Or.inr (mem_iUnion.mpr ⟨l,hx,hi,hl.1,hl.2⟩)
      · rintro ((hx|hx)|hx)
        · exact hx.1
        · exact hx.1
        · obtain ⟨l,hl⟩ := mem_iUnion.mp hx
          exact hl.1
    rw [he]
    exact reps_union (reps_union (ih (hz i)) (ih (hz j)))
      (reps_iUnion _ (fun l => ih (hs i j hij l)))

lemma axes_of_reps {S R : Set (Vec D)} (hc : R.Countable) (ha : Directional.AxisCover S R) :
    CountableAxes S := by
  let U := Directional.unitAxes R
  have hU : U.Countable := hc.image _
  unfold CountableAxes
  apply (hU.union (hU.image Neg.neg)).mono
  rintro x ⟨⟨_,u,hu,c,rfl⟩,hx⟩
  obtain ⟨v,hv,a,_,rfl⟩ := ha u hu
  rw [smul_smul] at hx ⊢
  have hn : |c*a| * ‖v‖ = 1 := by simpa only [norm_smul,Real.norm_eq_abs] using hx
  have he : |c*a| = ‖v‖⁻¹ := (eq_inv_of_mul_eq_one_left hn)
  have hmem : ‖v‖⁻¹ • v ∈ U := ⟨v,hv,rfl⟩
  rcases le_total 0 (c*a) with h | h
  · rw [abs_of_nonneg h] at he
    exact Or.inl (he.symm ▸ hmem)
  · rw [abs_of_nonpos h] at he
    exact Or.inr ⟨_,hmem,by rw [← he,neg_smul,neg_neg]⟩

lemma line_eq {S : Set (Vec D)} (hS : 0 ∉ S) :
    lineMax S = Directional.lineMax S := by
  funext g x
  unfold lineMax Directional.lineMax
  apply le_antisymm
  · refine iSup_le fun u => iSup_le fun hu => iSup_le fun _ =>
      iSup_le fun t => iSup_le fun ht => ?_
    rw [ENNReal.div_eq_inv_mul]
    exact Directional.lineAverage_le S g x hu ht
  · refine iSup_le fun u => iSup_le fun t => ?_
    have hn : u.val ≠ 0 := fun he => hS (he ▸ u.property)
    unfold Directional.lineAverage
    rw [← ENNReal.div_eq_inv_mul]
    exact le_iSup_of_le u.val (le_iSup_of_le u.property (le_iSup_of_le hn
      (le_iSup_of_le t.val (le_iSup_of_le t.property le_rfl))))

lemma strong_of_energy {S : Set (Vec D)} {p C : ℝ} (hp : 1 < p) (hC : 0 < C)
    (hS : 0 ∉ S) (h : Directional.StrongEnergy (Directional.lineMax S) volume p C) :
    StrongAt .line S p C := by
  intro f hf
  have hp0 := zero_lt_one.trans hp
  have hp' := ENNReal.ofReal_ne_zero_iff.mpr hp0
  let g := fun x => ‖f x‖ₑ
  have hm : AEMeasurable g volume := hf.aestronglyMeasurable.aemeasurable.eNorm
  have hfin : (∫⁻ x, g x ^ p) ≠ ⊤ := by
    have h' := (memLp_iff_lintegral_rpow_eNorm_lt_top hp' ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable).mp hf
    rw [ENNReal.toReal_ofReal hp0.le] at h'
    exact h'.ne
  change eLpNorm (lineMax S g) _ volume ≤ _
  rw [line_eq hS,eLpNorm_eq_lintegral_rpow_eNorm_toReal hp' ENNReal.ofReal_ne_top
    (h g hm hfin).1.aestronglyMeasurable,eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable,ENNReal.toReal_ofReal hp0.le]
  simpa only [Directional.actualLpNorm,g,eNorm_eq_self] using
    Directional.strongEnergy_norm _ hp0 hC.le h g hm hfin

end AnalyticPort
/-- Lemma 8.2. Finite complexity gives a common line bound for the full operator
and its finite restrictions. -/
theorem line_of_complexity (D b : ℕ) (hD : 1 ≤ D) (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Set (Vec D), 0 ∉ S → Complexity false b S →
      CountableAxes S ∧ ∀ U ⊆ S, (U = S ∨ U.Finite) → StrongAt .line U p C := by
  obtain ⟨C,hC,h⟩ := Directional.actual_complexity_upper D b hp
  refine ⟨C,hC,?_⟩
  intro S hS hComp
  obtain ⟨R,hc,hR,ha⟩ := AnalyticPort.representatives hComp
  have hOld := AnalyticPort.to_old hComp
  refine ⟨AnalyticPort.axes_of_reps hc ha,?_⟩
  intro U hU hUf
  apply AnalyticPort.strong_of_energy hp hC (fun hx => hS (hU hx))
  rcases hUf with hEq | hfin
  · subst U
    have hr : Directional.AxisCover R S :=
      fun x hx => ⟨x,hR hx,1,one_ne_zero,(one_smul ℝ x).symm⟩
    rw [Directional.axisCover_line_eq ha hr]
    exact (h R (Directional.complexity_hereditary hOld hR)).2 hc
  · exact (h U (Directional.complexity_hereditary hOld hU)).2 hfin.countable

namespace AnalyticPort
open scoped Classical
set_option maxHeartbeats 2200000

lemma widen {S : Set (Vec D)} {b : ℕ} (h : Complexity true b S) :
    Complexity true (b+1) S := by
  rw [Complexity]
  exact Or.inl ⟨S,S,(union_self S).symm,h,h⟩

lemma axis_orth {S : Set (Vec D)} (hS : 0 ∉ S) (v : Vec D)
    (h : ∀ u ∈ S, ∃ a : ℝ, u = a • v) (b : ℕ) : Complexity true b S := by
  induction b with
  | succ b ih => exact widen ih
  | zero =>
    rw [Complexity]
    intro u hu w hw
    obtain ⟨a,rfl⟩ := h u hu
    obtain ⟨c,rfl⟩ := h w hw
    have ha : a ≠ 0 := by rintro rfl; exact hS (by simpa using hu)
    have hc : c ≠ 0 := by rintro rfl; exact hS (by simpa using hw)
    exact ⟨c/a,div_ne_zero hc ha,by rw [smul_smul,div_mul_cancel₀ _ ha]⟩

/-- The ambient observation map is defined on the entire space. Its restriction
to the containing span is the orthonormal basis representation. -/
lemma orth_chart (f : Fin m → Vec D) (hf : Orthonormal ℝ f) :
    ∃ T : Vec D →ₗ[ℝ] Vec m,
      Function.Bijective (fun x : Submodule.span ℝ (range f) => T x) ∧
      (∀ x : Submodule.span ℝ (range f), ‖T x‖ = ‖x‖) ∧
      ∀ x i, T x i = Directional.vectorForm (f i) x := by
  let W := Submodule.span ℝ (range f)
  let b : Module.Basis (Fin m) ℝ W := Module.Basis.span hf.linearIndependent
  have hbo : Orthonormal ℝ b := by
    have hb : (b : Fin m → W) = fun i =>
        (⟨f i,Submodule.subset_span (mem_range_self i)⟩ : W) :=
      funext fun i => Module.Basis.span_apply hf.linearIndependent i
    rw [hb]
    exact orthonormal_span hf
  let e := b.toOrthonormalBasis hbo
  let T : Vec D →ₗ[ℝ] Vec m :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap.comp
      (LinearMap.pi (fun i => Directional.vectorForm (f i)))
  have he (x : W) : T x = e.repr x := by
    ext i
    rw [OrthonormalBasis.repr_apply_apply]
    have hi : (e i : Vec D) = f i := by
      have heq : e i = b i := by exact congrFun (Module.Basis.coe_toOrthonormalBasis b hbo) i
      rw [heq]
      exact Module.Basis.coe_span_apply hf.linearIndependent i
    rw [Submodule.coe_inner,hi] <;> rfl
  refine ⟨T,?_,fun x => by rw [he,e.repr.norm_map],fun _ _ => rfl⟩
  rw [show (fun x : W => T x) = e.repr from funext he]
  exact e.repr.bijective

lemma of_orth {b : ℕ} {S : Set (Vec D)} (h : Directional.OrthComplexity D b S)
    (hS : 0 ∉ S) : Complexity true b S := by
  induction h with
  | axis S v h => exact axis_orth hS v h _
  | widen h ih => exact widen (ih hS)
  | @union b U V hU hV ihU ihV =>
    rw [Complexity]
    exact Or.inl ⟨U,V,rfl,ihU (fun hx => hS (Or.inl hx)),ihV (fun hx => hS (Or.inr hx))⟩
  | @slice m b hm f hf S hspan hz hs ihz ihs =>
    obtain ⟨T,hT,hiso,he⟩ := orth_chart f hf
    rw [Complexity]
    refine Or.inr ⟨_,hspan,m,hm,T,hT,fun _ => hiso,?_,?_⟩
    · intro i
      simp only [he]
      exact ihz i (fun hx => hS hx.1)
    · intro i j hij l
      simp only [slice,he]
      exact ihs i j hij l (fun hx => hS hx.1)

end AnalyticPort
/-- Proposition 8.3. Requiring orthonormal coordinates costs only a function of D and b. -/
theorem orthogonal_complexity (D b : ℕ) :
    ∃ B : ℕ, ∀ S : Set (Vec D), 0 ∉ S → Complexity false b S → Complexity true B S := by
  refine ⟨b * Directional.orthStepCost D,?_⟩
  intro S hS h
  exact AnalyticPort.of_orth
    (Directional.actual_complexity_orthogonal (AnalyticPort.to_old h)) hS

namespace AnalyticPort
set_option maxHeartbeats 1500000

def asTube (P : Tube D) : Directional.ActualTube (Vec D) :=
  ⟨P.center,P.length • P.axis,P.radius⟩

lemma displacement_norm (P : Tube D) : ‖(asTube P).displacement‖ = P.length := by
  change ‖P.length • P.axis‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (P.pos.trans_le P.thin),P.unit,mul_one]

lemma proper (P : Tube D) : Directional.tubeProper (asTube P) := by
  unfold Directional.tubeProper
  rw [displacement_norm]
  exact ⟨P.pos.trans_le P.thin,P.pos,P.thin⟩

lemma body_eq (P : Tube D) (A : ℝ) : body A P = (asTube P).set A := by
  have hp := P.pos.trans_le P.thin
  have hv := norm_ne_zero_iff.mp (proper P).1.ne'
  have he : Directional.tubeUnitAxis (asTube P).displacement = P.axis := by
    rw [Directional.tubeUnitAxis,displacement_norm]
    change P.length⁻¹ • (P.length • P.axis) = P.axis
    rw [smul_smul,inv_mul_cancel₀ hp.ne',one_smul]
  rw [Directional.ActualTube.set,Directional.circularTube_unit_equiv hv,he,displacement_norm]
  ext x
  change x ∈ body A P ↔
    |⟪P.axis,x-P.center⟫_ℝ| ≤ A*P.length/2 ∧
    ‖x-P.center-⟪P.axis,x-P.center⟫_ℝ • P.axis‖ ≤ P.radius
  constructor
  · rintro ⟨t,ht,v,hv',hn,rfl⟩
    have hz : ⟪P.axis,v⟫_ℝ = 0 := (real_inner_comm _ _).trans hv'
    rw [show P.center + t • P.axis + v - P.center = t • P.axis + v by abel,
      inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,P.unit,one_pow,mul_one,
      hz,add_zero,add_sub_cancel_left]
    exact ⟨ht,hn⟩
  · rintro ⟨ht,hn⟩
    let t := ⟪P.axis,x-P.center⟫_ℝ
    refine ⟨t,ht,x-P.center-t • P.axis,?_,hn,by abel⟩
    rw [real_inner_comm,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      P.unit,one_pow,mul_one,show t = ⟪P.axis,x-P.center⟫_ℝ from rfl,sub_self]

lemma tube_le (S : Set (Vec D)) (g : Vec D → ℝ≥0∞) (x : Vec D) :
    tubeMax S g x ≤ Directional.tubeMax volume S g x := by
  unfold tubeMax
  refine iSup_le fun P => iSup_le fun ha => iSup_le fun hx => ?_
  obtain ⟨hn,u,hu,a,he⟩ := ha
  have ha0 : a ≠ 0 := fun h => hn (by rw [← he,h,zero_smul])
  have hax : Directional.axisAllowed S (asTube P).displacement := by
    refine ⟨u,hu,P.length*a,mul_ne_zero (P.pos.trans_le P.thin).ne' ha0,?_⟩
    change P.length • P.axis = _
    rw [← he,mul_smul]
  rw [body_eq] at hx ⊢
  rw [ENNReal.div_eq_inv_mul]
  unfold Directional.tubeMax
  exact le_iSup_of_le ⟨asTube P,proper P,hax,hx⟩ le_rfl

lemma ball_eq (g : Vec D → ℝ≥0∞) : R136.posMax 0 g = ballMax g := by
  funext x
  unfold R136.posMax R136.posApertureAvg ballMax
  apply le_antisymm
  · refine iSup_le fun r => iSup_le fun y => ?_
    split_ifs with h
    · have hy : y = x := dist_eq_zero.mp (le_antisymm (by simpa using h.2) dist_nonneg)
      subst y
      exact le_iSup_of_le r (le_iSup_of_le h.1 le_rfl)
    · exact zero_le
  · exact iSup_le fun r => iSup_le fun hr =>
      R136.posAvg_le_max (α:=0) (x:=x) (y:=x) (g:=g) hr (by simp)

end AnalyticPort
/-- Lemma 8.4. Pointwise control for countably many axes with a dimensional constant. -/
theorem line_to_cylinder (D : ℕ) (hD : 2 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Set (Vec D), 0 ∉ S → CountableAxes S →
      ∀ p : ℝ, 1 < p → ∀ f : Vec D → ℂ, MemLp f (ENNReal.ofReal p) volume →
        ∀ᵐ x ∂volume, tubeMax S (fun y => ‖f y‖ₑ) x ≤
          ENNReal.ofReal C * lineMax S (ballMax (fun y => ‖f y‖ₑ)) x := by
  refine ⟨2 * (8:ℝ)^D,by positivity,?_⟩
  intro S hS _ p hp f hf
  let g := fun x => ‖f x‖ₑ
  have hg : AEMeasurable g volume := hf.aestronglyMeasurable.aemeasurable.eNorm
  rw [AnalyticPort.line_eq hS,← AnalyticPort.ball_eq]
  exact Filter.Eventually.of_forall fun x =>
    (AnalyticPort.tube_le S g x).trans (Directional.actual_line_to_tube S g hg x)

/-- Proposition 9.1. Uniform scalar depth on a family of bounded sets and finite
complete-gap covers. The quantitative annular bound uses precisely the input order. -/
theorem scalar_characterization (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 2) :
    (∀ F : Set (Set ℝ), (∀ U ∈ F, Bornology.IsBounded U) →
      ((∃ N : ℕ, ∀ U ∈ F, scalarW η U ≤ (N : ℕ∞) + 1) ↔
        ∃ q K : ℕ, ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∀ U ∈ F, Pieces K U (Lac lam q))) ∧
    ∀ q : ℕ, ∃ K : ℕ, ∀ U : Set ℝ, scalarW η U ≤ (q : ℕ∞) + 1 → Ann K q U := by
  constructor
  · intro F hF
    have hb (i : ↥F) : Directional.BoundedReal i.val := geoBoundedIff.mp (hF _ i.property)
    have h := Directional.scalarWeight_literalCover_equiv hη hη' (↥F) (fun i => i.val) hb
    constructor
    · rintro ⟨N,hN⟩
      have hn (i : ↥F) : Directional.scalarWeight η i.val ≤ ((N+1 : ℕ) : ℕ∞) := by
        rw [← r112ScalarWeightEq,Nat.cast_add,Nat.cast_one]
        exact hN _ i.property
      obtain ⟨lam,q,K,h0,h1,ht⟩ := h.mp ⟨N+1,hn⟩
      exact ⟨q,K,lam,h0,h1,fun U hU => (geoCoverIff h0).mpr (ht ⟨U,hU⟩)⟩
    · rintro ⟨q,K,lam,h0,h1,ht⟩
      obtain ⟨m,hm⟩ := h.mpr ⟨lam,q,K,h0,h1,fun i => (geoCoverIff h0).mp (ht i.val i.property)⟩
      refine ⟨m,fun U hU => ?_⟩
      rw [r112ScalarWeightEq]
      exact (hm ⟨U,hU⟩).trans (le_add_of_nonneg_right (zero_le))
  · intro q
    obtain ⟨K,_,hK⟩ := Directional.scalar_annOrder_of_weight hη hη' q
    refine ⟨K,fun U hU => geoAnnIff.mpr (hK U ?_)⟩
    rw [← r112ScalarWeightEq,Nat.cast_add,Nat.cast_one]
    exact hU

/-- Fixed observations use the same two linear forms and the same deletion of poles. -/
lemma end112_fixed_eq (η : ℝ) (S : Set (Vec D)) :
    fixedW η S = Directional.fixedWeight η S := by
  unfold fixedW Directional.fixedWeight
  apply iSup_congr
  intro L
  apply iSup_congr
  intro H
  exact r112ScalarWeightEq η (ratios S L H)

/-- A section is the intersection of the positive cone and the unit affine hyperplane. -/
lemma end112_section_eq (S : Set (Vec D)) (ν : Vec D) :
    sectionSet S ν = Directional.positiveCone S ∩ Directional.unitSection ν := by
  ext x
  exact and_comm

/-- Permuting the outer parameters and reversing the orthogonality pairing
does not change the test on relatively compact sections. -/
lemma end112_section_iff (S : Set (Vec D)) :
    SectionCover S ↔ ∃ lam q K, 0 < lam ∧ lam < 1 ∧ Directional.UniformSectionCover S lam q K := by
  constructor
  · rintro ⟨q,K,lam,hl,hl',h⟩
    refine ⟨lam,q,K,hl,hl',?_⟩
    intro ν e x₀ hν he ho hx U hu hc
    apply (geoCoverIff hl).mp
    exact h ν e x₀ hν he (by rw [real_inner_comm]; exact ho) hx U
      (by rwa [end112_section_eq]) hc
  · rintro ⟨lam,q,K,hl,hl',h⟩
    refine ⟨q,K,lam,hl,hl',?_⟩
    intro ν e x₀ hν he ho hx U hu hc
    apply (geoCoverIff hl).mpr
    exact h ν e x₀ hν he (by rw [real_inner_comm]; exact ho) hx U
      (by rwa [← end112_section_eq]) hc

/-- Theorem 9.2. Fixed observations characterize the section tests and recover
the entire adaptive rank in dimension two. -/
theorem fixed_observations (hD : 2 ≤ D) (S : Set (Vec D)) (hS : UnitSet S)
    (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 2) :
    (SectionCover S ↔ fixedW η S < ⊤) ∧ (D = 2 → fixedW η S = rankW η S) := by
  constructor
  · rw [end112_section_iff,end112_fixed_eq,lt_top_iff_ne_top]
    exact Directional.actual_section_cover_iff_fixed hη hη' S
  · intro h
    subst D
    rw [end112_fixed_eq,r112RankEq]
    exact Directional.actual_fixedWeight_eq_adaptive_two η S

namespace End112Ordered

open Directional
open scoped BigOperators
set_option maxHeartbeats 2800000

/-- A choice of arbitrary within-block bijections, shared by the entire construction. -/
class Indexing where
  /-- The horizontal ordering, independent of the prefix order on words. -/
  order : OrderingOfWords

/-- Encode Boolean digits by the corresponding elements of Fin 2. -/
def encode (n : ℕ) : Directional.Example.word n ≃ Word n :=
  (Equiv.refl (Fin n)).arrowCongr finTwoEquiv.symm

variable [labels : Indexing]

/-- Only the horizontal coordinates depend on this choice of ordering. -/
def wordCode (n : ℕ) : Directional.Example.word n ≃ Fin (2 ^ n) :=
  (encode n).trans (labels.order n)

open Directional.Example (GlobalLeaf J J_pos PrefixEq X Y
  Z actual_amplitude_sep actual_delta_sep amplitude amplitude_pos delta_iter_bound
  delta_pos delta_succ delta_succ_le delta_zero detW digit
  digit_abs_difference_le digit_eq_of_prefix digit_le_one digit_ne_abs_difference digit_nonneg every_word_matches
  exception exceptional_unique finalPath firstAxis firstDiff firstDiff_group_prefix
  firstDiff_lt firstDiff_ne firstDiff_nonexception firstDiff_prefix largeBound matchesException
  nearBlock near_unique ordinary_block_det path_sibling_good pow2_ge_add_two precise_error
  prefixC prefixD q q2_lt_one q_le_one q_pos
  readingForm rho rho_le_one rho_le_q rho_pos separated_of_number
  sigma sigma_le_one sigma_pos sigma_scales_sep tau_bound tau_le_one
  tau_pos word xIndex yIndex zIndex)
/-- Unique horizontal exponent of a word in its assigned block. -/
def leafNumber {n:ℕ} (s:word n):ℕ := 2^n-3+(wordCode n s).val
/-- Horizontal coordinate at the prescribed geometric scale. -/
def t {n:ℕ} (s:word n):ℝ:=q^(leafNumber s)
/-- The exponents stay within the designated block. -/
lemma leafNumber_bounds {n:ℕ} (hn:2 ≤ n) (s:word n):
    n-1 ≤ leafNumber s ∧ leafNumber s ≤ 2^(n+1)-4:=by
  have hp:=pow2_ge_add_two n hn
  have hs: (wordCode n s).val<2^n:=(wordCode n s).isLt
  unfold leafNumber
  rw [pow_succ]
  omega
/-- Equal exponents in admissible blocks force equal word length. -/
lemma leafNumber_same_block {n m:ℕ} (hn:2 ≤ n) (hm:2 ≤ m)
    (s:word n) (w:word m) (he : leafNumber s = leafNumber w) : n=m := by
  by_contra! h
  rcases lt_or_gt_of_ne h with hlt|hgt
  · have hp:2^(n+1) ≤ 2^m:=Nat.pow_le_pow_right (by omega) (by omega)
    have hs:leafNumber s ≤ 2^(n+1)-4:=(leafNumber_bounds hn s).2
    have hw:2^m-3 ≤ leafNumber w:=by unfold leafNumber;omega
    have hbase:4 ≤ 2^(n+1):=Nat.pow_le_pow_right (n:=2) (i:=2) (j:=n+1) (by omega) (by omega)
    omega
  · have hp:2^(m+1) ≤ 2^n:=Nat.pow_le_pow_right (by omega) (by omega)
    have hw:leafNumber w ≤ 2^(m+1)-4:=(leafNumber_bounds hm w).2
    have hs:2^n-3 ≤ leafNumber s:=by unfold leafNumber;omega
    have hbase:4 ≤ 2^(m+1):=Nat.pow_le_pow_right (n:=2) (i:=2) (j:=m+1) (by omega) (by omega)
    omega
/-- Each horizontal coordinate is positive. -/
lemma t_pos {n:ℕ} (s:word n):0<t s:=pow_pos q_pos _
/-- All horizontal coordinates are at most one. -/
lemma t_le_one {n:ℕ} (s:word n):t s ≤ 1:=pow_le_one₀ q_pos.le q_le_one
/-- The minimum block scale is a lower bound for every coordinate. -/
lemma tau_le_t {n:ℕ} (hn:2 ≤ n) (s:word n):Directional.Example.tau n ≤ t s:=
  pow_le_pow_of_le_one q_pos.le q_le_one (leafNumber_bounds hn s).2
/-- Later blocks are uniformly close to zero. -/
lemma t_bound {n:ℕ} (hn:2 ≤ n) (s:word n):t s ≤ q^(n-1):=
  pow_le_pow_of_le_one q_pos.le q_le_one (leafNumber_bounds hn s).1
/-- The digit contribution at a single position of a leaf. -/
def term {n:ℕ} (s:word n) (k:ℕ):ℝ:=digit s k*Directional.Example.delta n k*(1+rho k*t s)
/-- Each digit contributes a nonnegative amount. -/
lemma term_nonneg {n:ℕ} (s:word n) (k:ℕ):0 ≤ term s k:=by
  unfold term; exact mul_nonneg (mul_nonneg (digit_nonneg _ _) (delta_pos _ _).le) (add_nonneg zero_le_one (mul_nonneg (rho_pos _).le (t_pos _).le))
/-- Twice the nominal digit scale bounds a single contribution. -/
lemma term_le {n:ℕ} (s:word n) (k:ℕ):term s k ≤ 2*Directional.Example.delta n k:=by
  unfold term
  have ht:rho k*t s ≤ 1:=mul_le_one₀ (rho_le_one _) (t_pos s).le (t_le_one s)
  calc
    _ ≤ 1*Directional.Example.delta n k*2:=mul_le_mul (mul_le_mul_of_nonneg_right (digit_le_one s k) (delta_pos n k).le) (by linarith) (add_nonneg zero_le_one (mul_nonneg (rho_pos k).le (t_pos s).le)) (mul_nonneg zero_le_one (delta_pos n k).le)
    _=_:=by ring
/-- A finite run of digit contributions starting at the given index. -/
def tail {n:ℕ} (s:word n) (k m:ℕ):ℝ:=∑ j∈Finset.range m,term s (k+j)
/-- Every partial tail is nonnegative. -/
lemma tail_nonneg {n:ℕ} (s:word n) (k m:ℕ):0 ≤ tail s k m:=
  Finset.sum_nonneg (fun _ _=>term_nonneg _ _)
/-- The entire tail costs at most three times its leading scale. -/
lemma tail_bound {n:ℕ} (s:word n) (k m:ℕ):tail s k m ≤ 3*Directional.Example.delta n k:=by
  have hsum:(∑ j∈Finset.range m,(q^2)^j) ≤ 3/2:=by
    have hG:(∑ j∈Finset.range m,(q^2)^j)*(1-q^2)=1-(q^2)^m:=geom_sum_mul_neg (q^2) m
    have hp:0 ≤ (q^2)^m:=by positivity
    have H:(∑ j∈Finset.range m,(q^2)^j)*(1-q^2) ≤ 1:=by rw [hG];linarith
    have hq:(1:ℝ)/(1-q^2) ≤ 3/2:=by norm_num [q]
    exact ((le_div_iff₀ (sub_pos.mpr q2_lt_one)).mpr H).trans hq
  unfold tail
  calc
    _ ≤ ∑ j∈Finset.range m, 2*Directional.Example.delta n k*(q^2)^j:=
      Finset.sum_le_sum (fun j _=>(term_le s (k+j)).trans (by
        rw [mul_assoc];exact mul_le_mul_of_nonneg_left (delta_iter_bound n k j) (by norm_num)))
    _=2*Directional.Example.delta n k*(∑ j∈Finset.range m,(q^2)^j):=by rw [Finset.mul_sum]
    _ ≤ 2*Directional.Example.delta n k*(3/2):=mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) (delta_pos _ _).le)
    _=_:=by ring
/-- The complete vertical coordinate, including the sloping offset. -/
def z {n:ℕ} (s:word n):ℝ:=amplitude n*(1+sigma n*t s)+tail s 0 n
/-- The block amplitude bounds every vertical coordinate from below. -/
lemma z_lower {n:ℕ} (s:word n):amplitude n ≤ z s:=by
  unfold z
  have ht:0 ≤ sigma n*t s:=mul_nonneg (sigma_pos _).le (t_pos _).le
  have hx:=mul_le_mul_of_nonneg_left (show 1 ≤ 1+sigma n*t s by linarith) (amplitude_pos n).le
  linarith [tail_nonneg s 0 n]
/-- The vertical coordinate is at most twice the block amplitude. -/
lemma z_upper {n:ℕ} (hn:2 ≤ n) (s:word n):z s ≤ 2*amplitude n:=by
  unfold z
  have hs: sigma n ≤ q^2:=pow_le_pow_of_le_one q_pos.le q_le_one hn
  have hst:sigma n*t s ≤ q^2:=(mul_le_mul_of_nonneg_left (t_le_one s) (sigma_pos n).le).trans_eq (mul_one _) |>.trans hs
  have hd:Directional.Example.delta n 0 ≤ amplitude n*q^2:=by
    rw [delta_zero]
    have H:amplitude n*sigma n*Directional.Example.tau n ≤ amplitude n*1*1:=by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (sigma_le_one n) (amplitude_pos n).le) (tau_le_one n) (tau_pos n).le (mul_nonneg (amplitude_pos n).le zero_le_one)
    simp only [mul_one] at H
    exact mul_le_mul_of_nonneg_right H (sq_nonneg _)
  have hh:=mul_le_mul_of_nonneg_left (add_le_add_right hst 1) (amplitude_pos n).le
  have ht:tail s 0 n ≤ 3*(amplitude n*q^2):=(tail_bound s 0 n).trans (mul_le_mul_of_nonneg_left hd (by norm_num))
  have ha:amplitude n*(1+q^2)+3*(amplitude n*q^2) ≤ 2*amplitude n:=by
    calc
      _=amplitude n*(1+4*q^2):=by ring
      _ ≤ amplitude n*2:=mul_le_mul_of_nonneg_left (by norm_num [q]) (amplitude_pos n).le
      _=_:=by ring
  exact (add_le_add hh ht).trans ha
/-- Split the digit sum at the prefix boundary. -/
lemma tail_split {n:ℕ} (s:word n) (k m:ℕ):
    tail s 0 (k+m)=tail s 0 k+tail s k m:=by
  unfold tail
  rw [Finset.sum_range_add]
  simp [Nat.zero_add]
/-- Separate the first digit from the remaining tail. -/
lemma tail_head {n:ℕ} (s:word n) (k m:ℕ):
    tail s k (m+1)=term s k+tail s (k+1) m:=by
  unfold tail
  rw [show m+1=1+m by omega,Finset.sum_range_add]
  simp [Nat.add_assoc]
/-- The prefix contribution is affine in the horizontal coordinate. -/
lemma prefix_decompose {n:ℕ} {a s:word n} {k:ℕ} (hp:PrefixEq a s k):
    prefixC a k+prefixD a k*t s=
      amplitude n*(1+sigma n*t s)+tail s 0 k:=by
  unfold prefixC prefixD tail
  rw [add_mul,Finset.sum_mul]
  simp only [Nat.zero_add]
  have H: (∑ j∈Finset.range k,digit a j*Directional.Example.delta n j) +
        ∑ j∈Finset.range k,digit a j*Directional.Example.delta n j*rho j*t s=
      ∑ j∈Finset.range k,term s j:=by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [digit_eq_of_prefix hp (Finset.mem_range.mp hj)]
    unfold term
    ring
  linarith [H]
/-- Subtracting this affine part isolates the next digit and its tail. -/
lemma z_digit_identity {n:ℕ} {a s:word n} {k:ℕ} (hk:k<n) (h:PrefixEq a s k):
    (z s-prefixC a k-prefixD a k*t s)/Directional.Example.delta n k=
      digit s k*(1+rho k*t s)+tail s (k+1) (n-k-1)/Directional.Example.delta n k:=by
  have H:=prefix_decompose h
  have ht:tail s 0 n=tail s 0 k+term s k+tail s (k+1) (n-k-1):=by
    calc
      _=tail s 0 (k+((n-k-1)+1)):=by congr 1;omega
      _=tail s 0 k+tail s k ((n-k-1)+1):=tail_split s _ _
      _=_:=by rw [tail_head];ring
  unfold z
  rw [ht]
  have hz:amplitude n*(1+sigma n*t s)+(tail s 0 k+term s k+tail s (k+1) (n-k-1))-
      prefixC a k-prefixD a k*t s=term s k+tail s (k+1) (n-k-1):=by linarith
  rw [hz,add_div,term]
  field_simp [(delta_pos n k).ne'] <;> ring
/-- The rescaled residual reads a bit to the precision required at this depth. -/
lemma actual_digit_error {n:ℕ} (hn:2≤ n) {a s:word n} {k:ℕ} (hk:k<n)
    (h:PrefixEq a s k):
    |(z s-prefixC a k-prefixD a k*t s)/Directional.Example.delta n k-digit s k|≤1/(400*(n:ℝ)):=by
  rw [z_digit_identity hk h]
  have hrw:digit s k*(1+rho k*t s)+tail s (k+1) (n-k-1)/Directional.Example.delta n k-digit s k=
    digit s k*rho k*t s+tail s (k+1) (n-k-1)/Directional.Example.delta n k:=by ring
  rw [hrw,abs_of_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg (digit_nonneg _ _) (rho_pos _).le) (t_pos _).le)
    (div_nonneg (tail_nonneg _ _ _) (delta_pos _ _).le))]
  have hfirst:digit s k*rho k*t s≤ q^n:=by
    calc
      _≤1*q*(q^(n-1)):=mul_le_mul (mul_le_mul (digit_le_one _ _) (rho_le_q _) (rho_pos _).le zero_le_one)
        (t_bound hn s) (t_pos s).le (mul_nonneg zero_le_one q_pos.le)
      _=q^n:=by rw [one_mul,mul_comm,←pow_succ];congr 1;omega
  have hsecond:tail s (k+1) (n-k-1)/Directional.Example.delta n k≤3*q^2*q^n:=by
    have hratio:Directional.Example.delta n (k+1)/Directional.Example.delta n k≤ rho k*Directional.Example.tau n*q^2:=by
      rw [delta_succ];apply (div_le_iff₀ (delta_pos n k)).mpr;ring_nf;exact le_rfl
    calc
      _≤(3*Directional.Example.delta n (k+1))/Directional.Example.delta n k:=div_le_div_of_nonneg_right (tail_bound _ _ _) (delta_pos _ _).le
      _=3*(Directional.Example.delta n (k+1)/Directional.Example.delta n k):=by ring
      _≤3*(rho k*Directional.Example.tau n*q^2):=mul_le_mul_of_nonneg_left hratio (by norm_num)
      _≤3*(q*q^(n-1)*q^2):=by
        gcongr <;> first | exact rho_le_q _ | exact tau_bound hn | exact (rho_pos _).le | exact (tau_pos _).le | exact q_pos.le
      _=3*q^2*q^n:=by rw [show q*q^(n-1)=q^n by rw [mul_comm,←pow_succ];congr 1;omega];ring
  exact (add_le_add hfirst hsecond).trans (by rw [show q^n+3*q^2*q^n=(1+3*q^2)*q^n by ring];exact precise_error hn)
/-- Unnormalized three-coordinate leaf in the ambient Euclidean space. -/
def rawVec {D n:ℕ} (s:word n):EVec D:=
  (EuclideanSpace.equiv (Fin D) ℝ).symm (fun i=>if i.val=0 then 1 else if i.val=1 then t s else if i.val=2 then z s else 0)
/-- The first homogeneous coordinate is one. -/
lemma raw_X {D n:ℕ} (hD:3≤ D) (s:word n):X hD (rawVec s)=1:=by
  change (if (0:ℕ)=0 then 1 else if (0:ℕ)=1 then t s else if (0:ℕ)=2 then z s else 0)=1
  simp
/-- The second homogeneous coordinate is the horizontal scale. -/
lemma raw_Y {D n:ℕ} (hD:3≤ D) (s:word n):Y hD (rawVec s)=t s:=by
  change (if (1:ℕ)=0 then 1 else if (1:ℕ)=1 then t s else if (1:ℕ)=2 then z s else 0)=t s
  simp
/-- The third homogeneous coordinate contains the full code. -/
lemma raw_Z {D n:ℕ} (hD:3≤ D) (s:word n):Z hD (rawVec s)=z s:=by
  change (if (2:ℕ)=0 then 1 else if (2:ℕ)=1 then t s else if (2:ℕ)=2 then z s else 0)=z s
  simp
/-- The raw vector is nonzero since its first coordinate is one. -/
lemma rawVec_ne {D n:ℕ} (hD:3≤ D) (s:word n):(rawVec s:EVec D)≠0:=by
  intro h
  have H:=raw_X hD s
  rw [h,map_zero] at H
  norm_num at H
/-- The unit direction associated with the assigned leaf. -/
def direction {D n:ℕ} (s:word n):EVec D:=tubeUnitAxis (rawVec s)
/-- Each normalized direction has norm one. -/
lemma direction_norm {D n:ℕ} (hD:3≤ D) (s:word n):‖(direction s:EVec D)‖=1:=
  tubeUnitAxis_norm (rawVec_ne hD s)
/-- The first coordinate never vanishes on the normalized family. -/
lemma direction_X_ne {D n:ℕ} (hD:3≤ D) (s:word n):X hD (direction s)≠0:=by
  unfold direction tubeUnitAxis
  rw [map_smul,raw_X hD,smul_eq_mul,mul_one]
  exact inv_ne_zero (norm_ne_zero_iff.mpr (rawVec_ne hD s))
/-- Dividing by the first coordinate recovers a raw linear evaluation. -/
lemma direction_ratio {D n:ℕ} (hD:3≤ D) (s:word n) (l:Directional.Form (EVec D)):
    l (direction s)/X hD (direction s)=l (rawVec s):=by
  unfold direction tubeUnitAxis
  rw [map_smul,map_smul,raw_X hD,smul_eq_mul,smul_eq_mul,mul_one]
  field_simp [norm_ne_zero_iff.mpr (rawVec_ne hD s)]
/-- The prefix-dependent linear form reads precisely the rescaled residual. -/
lemma readingForm_formula {D n:ℕ} (hD:3≤ D) (a s:word n) (k:ℕ):
    readingForm hD a k (direction s)/X hD (direction s)=
      (z s-prefixC a k-prefixD a k*t s)/Directional.Example.delta n k:=by
  rw [direction_ratio hD]
  simp only [readingForm,LinearMap.smul_apply,LinearMap.sub_apply,raw_X,raw_Y,raw_Z,smul_eq_mul,mul_one]
  ring
/-- All directions with one prescribed digit prefix in a given block. -/
def prefixSet {D n:ℕ} (a:word n) (k:ℕ):Set (EVec D):=
  {u|∃ s:word n,PrefixEq a s k ∧ u=direction s}
/-- All the normalized directions from blocks of length at least two. -/
def directions {D:ℕ} (hD:3≤ D):Set (EVec D):=
  ⋃ n:{n:ℕ//2≤ n},Set.range (direction (D:=D) (n:=n.val))
/-- Each proper prefix family lies in the complete example. -/
lemma prefixSet_subset_directions {D n:ℕ} (hD:3≤ D) (hn:2≤ n) (a:word n) (k:ℕ):
    prefixSet a k⊆directions hD:=by
  rintro u ⟨s,hs,rfl⟩
  exact mem_iUnion.mpr ⟨⟨n,hn⟩,⟨s,rfl⟩⟩
/-- Each child prefix belongs to its correct observation band. -/
lemma prefix_child_band {D n:ℕ} (hD:3≤ D) (hn:2≤ n) (a:word n)
    {k:ℕ} (hk:k<n) (b:Bool):
    prefixSet (Function.update a ⟨k,hk⟩ b) (k+1)⊆
      band (X hD) (readingForm hD a k) (1/(400*(n:ℝ))) (bitValue b) (prefixSet a k):=by
  rintro u ⟨s,hs,rfl⟩
  have hp:PrefixEq a s k:=by
    intro j hj
    have hne:j≠⟨k,hk⟩:=by
      intro h
      have H:=congrArg Fin.val h
      change j.val=k at H
      omega
    have H:=hs j (by omega)
    exact (Function.update_of_ne (β:=fun _ : Fin n=>Bool) hne b a).symm.trans H
  refine ⟨⟨s,hp,rfl⟩,direction_X_ne hD s,?_⟩
  have hb:s ⟨k,hk⟩=b:=by
    have H:=hs ⟨k,hk⟩ (by change k<k+1;omega)
    exact H.symm.trans (Function.update_self (β:=fun _ : Fin n=>Bool) ⟨k,hk⟩ b a)
  have hd:digit s k=bitValue b:=by simp [digit,hk,hb]
  rw [readingForm_formula hD,←hd]
  exact actual_digit_error hn hk hp
/-- The actual prefix tests realize every subtree down to the last digit. -/
theorem actual_example_prefix_tree {D n:ℕ} (hD:3≤ D) (hn:2≤ n)
    (m k:ℕ) (hkm:k+m=n) (a:word n):
    HasTree (X hD) (1/(400*(n:ℝ))) m (prefixSet a k):=by
  induction m generalizing k a with
  |zero=>
    exact ⟨direction a,⟨a,fun _ _=>rfl,rfl⟩,direction_X_ne hD a⟩
  |succ m ih=>
    have hk:k<n:=by omega
    have hstep:(k+1)+m=n:=by omega
    refine ⟨readingForm hD a k,
      (ih (k+1) hstep (Function.update a ⟨k,hk⟩ false)).mono ?_,
      (ih (k+1) hstep (Function.update a ⟨k,hk⟩ true)).mono ?_⟩
    · simpa [bitValue] using prefix_child_band hD hn a hk false
    · simpa [bitValue] using prefix_child_band hD hn a hk true
/-- The whole block contains a tree of its own word length. -/
theorem actual_example_tree {D n:ℕ} (hD:3≤ D) (hn:2≤ n):
    HasTree (X hD) (1/(400*(n:ℝ))) n (directions hD):=
  (actual_example_prefix_tree hD hn n 0 (by omega) (fun _=>false)).mono
    (prefixSet_subset_directions hD hn _ _)
/-- Decompose the raw vector in the first three coordinate directions. -/
lemma rawVec_decomp {D n:ℕ} (hD:3 ≤ D) (s:word n):
    rawVec s=firstAxis hD+t s•EuclideanSpace.single (yIndex hD) 1+
      z s•EuclideanSpace.single (zIndex hD) 1:=by
  ext i
  change (if i.val=0 then 1 else if i.val=1 then t s else if i.val=2 then z s else 0)=
    (EuclideanSpace.single (xIndex hD) 1 i)+t s*(EuclideanSpace.single (yIndex hD) 1 i)+
      z s*(EuclideanSpace.single (zIndex hD) 1 i)
  simp only [PiLp.ofLp_single,Pi.single_apply,Fin.ext_iff,xIndex,yIndex,zIndex]
  by_cases h0:i.val=0
  · simp [h0]
  · by_cases h1:i.val=1
    · simp [h1]
    · by_cases h2:i.val=2
      · simp [h2]
      · simp [h0,h1,h2]
/-- The first coordinate alone gives infinite weight for every positive tolerance. -/
theorem actual_example_fixed_denominator_infinite {D:ℕ} (hD:3 ≤ D) {η:ℝ} (hη:0<η):
    treeWeight (X hD) η (directions hD)=⊤:=by
  by_contra h
  obtain ⟨k,hk⟩:=ENat.ne_top_iff_exists.mp h
  obtain ⟨n,hn⟩:=exists_nat_gt (1/(400*η))
  let m:=max (max n k) 2
  have hm2:2 ≤ m:=le_max_right _ _
  have hmk:k ≤ m:=(le_max_right n k).trans (le_max_left _ _)
  have hmn:n ≤ m:=(le_max_left n k).trans (le_max_left _ _)
  have hmR:0<(m:ℝ):=by exact_mod_cast (show 0 < m by omega)
  have hmN:(n:ℝ) ≤ m:=by exact_mod_cast hmn
  have hbound:1/(400*(m:ℝ)) ≤ η:=by
    apply (div_le_iff₀ (by positivity:0<400*(m:ℝ))).mpr
    have H:= (div_lt_iff₀ (by positivity:0<400*η)).mp (hn.trans_le hmN)
    nlinarith
  have ht:HasTree (X hD) η k (directions hD):=
    ((actual_example_tree hD hm2).tolerance hbound).truncate hmk
  have hw:(treeWeight (X hD) η (directions hD)) ≤ (k:ℕ∞):=hk.ge
  exact (treeWeight_le_iff.mp hw) ht
/-- The horizontal coordinate on the disjoint union of all blocks. -/
def timeOf (i:GlobalLeaf):ℝ:=t i.2
/-- The vertical coordinate on the disjoint union of all blocks. -/
def heightOf (i:GlobalLeaf):ℝ:=z i.2
/-- The horizontal exponent on the disjoint union. -/
def numberOf (i:GlobalLeaf):ℕ:=leafNumber i.2
/-- Injectivity uses disjoint blocks and injectivity of each chosen ordering. -/
lemma numberOf_injective:Function.Injective numberOf:=by
  rintro ⟨⟨n,hn⟩,s⟩ ⟨⟨m,hm⟩,w⟩ he
  have he0:leafNumber s=leafNumber w:=he
  have hnm:=leafNumber_same_block hn hm s w he0
  subst m
  change leafNumber s=leafNumber w at he0
  have hidx:(wordCode n s).val=(wordCode n w).val:=by
    simp only [leafNumber] at he0
    omega
  have hsw:s=w:=(wordCode n).injective (Fin.ext hidx)
  subst w
  rfl
/-- The horizontal scales are separated over the whole example. -/
lemma timeOf_separated:separated timeOf:=separated_of_number numberOf numberOf_injective
/-- The chosen coordinates are separated on each individual block. -/
lemma t_separated (n:ℕ):separated (fun s:word n=>t s):=by
  refine separated_of_number (fun s:word n=>leafNumber s) ?_
  intro s w h
  change leafNumber s=leafNumber w at h
  unfold leafNumber at h
  exact (wordCode n).injective (Fin.ext (by omega))
/-- Removing the prefix leaves exactly the remaining digit tail. -/
lemma prefix_residual {n:ℕ} {a s:word n} {k:ℕ} (hk:k ≤ n) (h:PrefixEq a s k):
    z s-prefixC a k-prefixD a k*t s=tail s k (n-k):=by
  have H:=prefix_decompose h
  have ht:tail s 0 n=tail s 0 k+tail s k (n-k):=by
    calc
      _=tail s 0 (k+(n-k)):=by congr 1;omega
      _=_:=tail_split s _ _
  unfold z
  rw [ht]
  linarith
/-- Signed digit difference relative to a comparison word. -/
def diffTerm {n:ℕ} (a s:word n) (k:ℕ):ℝ:=
  (digit s k-digit a k)*Directional.Example.delta n k*(1+rho k*t s)
/-- The nominal digit scale controls each signed difference. -/
lemma diffTerm_abs_bound {n:ℕ} (a s:word n) (k:ℕ):|diffTerm a s k| ≤ 2*Directional.Example.delta n k:=by
  unfold diffTerm
  have hst:0 ≤ 1+rho k*t s:=add_nonneg zero_le_one (mul_nonneg (rho_pos _).le (t_pos _).le)
  have hst1:1+rho k*t s ≤ 2:=by linarith [mul_le_one₀ (rho_le_one k) (t_pos s).le (t_le_one s)]
  rw [abs_mul,abs_mul,abs_of_pos (delta_pos _ _),abs_of_nonneg hst]
  calc
    _ ≤ 1*Directional.Example.delta n k*2:=mul_le_mul (mul_le_mul_of_nonneg_right (digit_abs_difference_le s a k) (delta_pos _ _).le)
      hst1 hst (mul_nonneg zero_le_one (delta_pos _ _).le)
    _=_:=by ring
/-- The whole difference tail is controlled by its first scale. -/
lemma diff_sum_bound {n:ℕ} (a s:word n) (k m:ℕ):
    |∑ j∈Finset.range m,diffTerm a s (k+j)| ≤ 3*Directional.Example.delta n k:=by
  have hsum:(∑ j∈Finset.range m,(q^2)^j) ≤ 3/2:=by
    have hG:(∑ j∈Finset.range m,(q^2)^j)*(1-q^2)=1-(q^2)^m:=geom_sum_mul_neg (q^2) m
    have hp:0 ≤ (q^2)^m:=by positivity
    have H:(∑ j∈Finset.range m,(q^2)^j)*(1-q^2) ≤ 1:=by rw [hG];linarith
    have hq:(1:ℝ)/(1-q^2) ≤ 3/2:=by norm_num [q]
    exact ((le_div_iff₀ (sub_pos.mpr q2_lt_one)).mpr H).trans hq
  calc
    _ ≤ ∑ j∈Finset.range m,|diffTerm a s (k+j)|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j∈Finset.range m, 2*Directional.Example.delta n k*(q^2)^j:=Finset.sum_le_sum (fun j _=>
      (diffTerm_abs_bound a s (k+j)).trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (delta_iter_bound n k j) (by norm_num)))
    _=2*Directional.Example.delta n k*(∑ j∈Finset.range m,(q^2)^j):=by rw [Finset.mul_sum]
    _ ≤ 2*Directional.Example.delta n k*(3/2):=mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) (delta_pos _ _).le)
    _=_:=by ring
/-- The first different digit separates from all subsequent errors. -/
lemma diff_residual_formula {n:ℕ} {a s:word n} {k:ℕ} (hk:k<n) (hp:PrefixEq a s k):
    z s-prefixC a n-prefixD a n*t s=
      diffTerm a s k+∑ j∈Finset.range (n-k-1),diffTerm a s (k+1+j):=by
  have H:prefixC a n+prefixD a n*t s=
      amplitude n*(1+sigma n*t s)+∑ j∈Finset.range n,digit a j*Directional.Example.delta n j*(1+rho j*t s):=by
    unfold prefixC prefixD
    rw [add_mul,Finset.sum_mul]
    have H':(∑ j∈Finset.range n,digit a j*Directional.Example.delta n j) +
        ∑ j∈Finset.range n,digit a j*Directional.Example.delta n j*rho j*t s=
      ∑ j∈Finset.range n,digit a j*Directional.Example.delta n j*(1+rho j*t s):=by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    linarith
  have Hd:tail s 0 n-(∑ j∈Finset.range n,digit a j*Directional.Example.delta n j*(1+rho j*t s))=
      ∑ j∈Finset.range n,diffTerm a s j:=by
    unfold tail
    simp only [Nat.zero_add]
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    unfold diffTerm term
    ring
  have Hz:z s-prefixC a n-prefixD a n*t s=∑ j∈Finset.range n,diffTerm a s j:=by unfold z;linarith
  have Hsplit: (∑ j∈Finset.range n,diffTerm a s j)=
      (∑ j∈Finset.range k,diffTerm a s j)+∑ j∈Finset.range (n-k),diffTerm a s (k+j):=by
    have he:k+(n-k)=n:=by omega
    rw [←Finset.sum_range_add,he]
  have Hzero: (∑ j∈Finset.range k,diffTerm a s j)=0:=by
    apply Finset.sum_eq_zero
    intro j hj
    unfold diffTerm
    rw [digit_eq_of_prefix hp (Finset.mem_range.mp hj),sub_self,zero_mul,zero_mul]
  rw [Hz,Hsplit,Hzero,zero_add,show n-k=1+(n-k-1) by omega,Finset.sum_range_add]
  simp [Nat.add_assoc]
/-- First disagreement determines the scale of the vertical residual. -/
theorem first_difference_scale {n:ℕ} {a s:word n} {k:ℕ} (hk:k<n)
    (hp:PrefixEq a s k) (hne:s ⟨k,hk⟩≠a ⟨k,hk⟩):
    Directional.Example.delta n k/2 ≤ |z s-prefixC a n-prefixD a n*t s| ∧
    |z s-prefixC a n-prefixD a n*t s| ≤ 2*Directional.Example.delta n k:=by
  rw [diff_residual_formula hk hp]
  let E:=∑ j∈Finset.range (n-k-1),diffTerm a s (k+1+j)
  have hE:|E| ≤ 3*Directional.Example.delta n (k+1):=diff_sum_bound a s (k+1) (n-k-1)
  have hE':|E| ≤ 3*(Directional.Example.delta n k*q^2):=
    hE.trans (mul_le_mul_of_nonneg_left (delta_succ_le n k) (by norm_num))
  have hmain:|diffTerm a s k|=Directional.Example.delta n k*(1+rho k*t s):=by
    unfold diffTerm
    rw [abs_mul,abs_mul,digit_ne_abs_difference hk hne,one_mul,
      abs_of_pos (delta_pos _ _),abs_of_nonneg (add_nonneg zero_le_one (mul_nonneg (rho_pos _).le (t_pos _).le))]
  have hh:rho k*t s ≤ q:=by
    have h1:rho k*t s ≤ rho k*1:=mul_le_mul_of_nonneg_left (t_le_one s) (rho_pos k).le
    simpa using h1.trans (by simpa using rho_le_q k)
  have h0:0 ≤ rho k*t s:=mul_nonneg (rho_pos _).le (t_pos _).le
  have hmain0:Directional.Example.delta n k ≤ |diffTerm a s k|:=by rw [hmain];nlinarith [delta_pos n k]
  have hmain1:|diffTerm a s k| ≤ Directional.Example.delta n k*(1+q):=by
    rw [hmain];exact mul_le_mul_of_nonneg_left (by linarith) (delta_pos _ _).le
  have H1:=abs_add_le (diffTerm a s k) E
  have H2:=abs_sub_abs_le_abs_sub (diffTerm a s k) (-E)
  rw [abs_neg,sub_neg_eq_add] at H2
  change Directional.Example.delta n k/2 ≤ |diffTerm a s k+E| ∧ |diffTerm a s k+E| ≤ 2*Directional.Example.delta n k
  have hconst:3*q^2 ≤ 1/2:=by norm_num [q]
  have hconst2:1+q+3*q^2 ≤ 2:=by norm_num [q]
  have Hp:=mul_le_mul_of_nonneg_left hconst (delta_pos n k).le
  have Hp2:=mul_le_mul_of_nonneg_left hconst2 (delta_pos n k).le
  constructor <;> nlinarith
/-- After a good split the remaining error satisfies the first-order test. -/
lemma tail_after_good_bound {n:ℕ} (hn:2 ≤ n) {a s:word n} {k:ℕ} (hk:k<n)
    (hp:PrefixEq a s (k+1)) (A B c d:ℝ) (hcd:c≠0∨d≠0)
    (hGood:(2/5)*Directional.Example.delta n k*max (|c| *rho k) |d| ≤ |detW a (k+1) A B c d|):
    detW a (k+1) A B c d≠0 ∧
    |z s-prefixC a (k+1)-prefixD a (k+1)*t s| *max |c| (|d| *t s) ≤
      |detW a (k+1) A B c d| *t s/4:=by
  have hM:0 < max (|c| *rho k) |d|:=by
    rcases hcd with hc|hd
    · exact (mul_pos (abs_pos.mpr hc) (rho_pos _)).trans_le (le_max_left _ _)
    · exact (abs_pos.mpr hd).trans_le (le_max_right _ _)
  have hW:0 < |detW a (k+1) A B c d|:=
    (mul_pos (mul_pos (by norm_num) (delta_pos _ _)) hM).trans_le hGood
  refine ⟨abs_pos.mp hW,?_⟩
  rw [prefix_residual (by omega) hp,abs_of_nonneg (tail_nonneg _ _ _)]
  have htail:tail s (k+1) (n-(k+1)) ≤ 3*Directional.Example.delta n k*rho k*Directional.Example.tau n*q^2:=by
    have H:=tail_bound s (k+1) (n-(k+1))
    rw [delta_succ] at H
    linarith
  have hgate:rho k*Directional.Example.tau n*max |c| (|d| *t s) ≤ t s*max (|c| *rho k) |d|:=by
    have hτ:Directional.Example.tau n ≤ t s:=tau_le_t hn s
    rw [mul_max_of_nonneg _ _ (mul_nonneg (rho_pos _).le (tau_pos _).le),
      mul_max_of_nonneg _ _ (t_pos s).le]
    apply max_le
    · exact (show rho k*Directional.Example.tau n*|c| ≤ t s*(|c| *rho k) by
        have H:=mul_le_mul_of_nonneg_right hτ (mul_nonneg (rho_pos k).le (abs_nonneg c))
        nlinarith).trans (le_max_left _ _)
    · exact (show rho k*Directional.Example.tau n*(|d| *t s) ≤ t s*|d| by
        have H:=mul_le_one₀ (rho_le_one k) (tau_pos n).le (tau_le_one n)
        have HH:=mul_le_mul_of_nonneg_right H (mul_nonneg (abs_nonneg d) (t_pos s).le)
        nlinarith).trans (le_max_right _ _)
  have H1:=mul_le_mul_of_nonneg_right htail (le_trans (abs_nonneg c) (le_max_left |c| (|d| * t s)))
  have H2:=mul_le_mul_of_nonneg_left hgate (show 0 ≤ 3*Directional.Example.delta n k*q^2 by exact mul_nonneg (mul_nonneg (by norm_num) (delta_pos _ _).le) (sq_nonneg _))
  have H3:=mul_le_mul_of_nonneg_right hGood (t_pos s).le
  have hq:3*q^2 ≤ (2/5)/4:=by norm_num [q]
  have H4:=mul_le_mul_of_nonneg_right hq (mul_nonneg (mul_nonneg (delta_pos n k).le (t_pos s).le) hM.le)
  nlinarith
/-- The normalized projective quotient on one block. -/
def quotient {n:ℕ} (s:word n) (A B c d:ℝ):ℝ:=(A+B*t s+z s)/(c+d*t s)
/-- Each class leaving a comparison path at a common level has a simple cover. -/
lemma path_group_simple_cover {n:ℕ} (hn:2 ≤ n) (A B c d:ℝ)
    (hcd:c≠0∨d≠0) (v:Bool) :
    let a:=finalPath n A B c d v
    let I:Type:={s:word n // matchesException s c d v ∧ s≠a}
    ∀ k:ℕ,SimpleCover 3 ((fun s:I=>quotient s.val A B c d) '' {s:I|firstDiff s.property.2=k}):=by
  dsimp
  let a:=finalPath n A B c d v
  let I:Type:={s:word n // matchesException s c d v ∧ s≠a}
  intro k
  let U:Set I:={s|firstDiff s.property.2=k}
  let f:=fun s:I=>quotient s.val A B c d
  change SimpleCover 3 (f '' U)
  by_cases h:U.Nonempty
  · obtain ⟨u,hu⟩:=h
    have hk:k<n:=by
      have H:=firstDiff_lt u.property.2
      change firstDiff u.property.2=k at hu
      rw [hu] at H
      exact H
    have hpre:PrefixEq a u.val k:=by
      change firstDiff u.property.2=k at hu
      rw [←hu]
      exact firstDiff_prefix u.property.2
    have hne:u.val ⟨k,hk⟩≠a ⟨k,hk⟩:=by
      have he:(⟨k,hk⟩:Fin n)=⟨firstDiff u.property.2,firstDiff_lt u.property.2⟩:=Fin.ext hu.symm
      rw [he]
      exact firstDiff_ne u.property.2
    have hOrd:¬exception c d (rho k):=by
      have H:=firstDiff_nonexception A B c d v u.val u.property.1 u.property.2
      change firstDiff u.property.2=k at hu
      rwa [hu] at H
    have hGood:=path_sibling_good A B c d v hk u.val hpre hne hOrd
    have hSame:∀ s:U,PrefixEq u.val s.val.val (k+1):=by
      intro s
      have he:firstDiff u.property.2=firstDiff s.val.property.2:=hu.trans s.property.symm
      have H:=firstDiff_group_prefix u.property.2 s.val.property.2 he
      change firstDiff u.property.2=k at hu
      rwa [hu] at H
    let e:=fun s:U=>z s.val.val-prefixC u.val (k+1)-prefixD u.val (k+1)*t s.val.val
    let T:=fun s:U=>t s.val.val
    have hW:detW u.val (k+1) A B c d≠0:=
      (tail_after_good_bound hn hk (hSame ⟨u,hu⟩) A B c d hcd hGood).1
    have htail:∀ s:U,|e s| *max |c| (|d| *T s) ≤
        |c*(B+prefixD u.val (k+1))-d*(A+prefixC u.val (k+1))| *T s/4:=
      fun s=>(tail_after_good_bound hn hk (hSame s) A B c d hcd hGood).2
    have H:=actual_first_order_cover T e (fun s=>t_pos s.val.val)
      (show separated T from fun i j hij=>t_separated n i.val.val j.val.val (fun he=>hij (Subtype.ext (Subtype.ext he))))
      (A+prefixC u.val (k+1)) (B+prefixD u.val (k+1)) c d hW htail
    have hEq:(fun s:U=>(A+prefixC u.val (k+1)+(B+prefixD u.val (k+1))*T s+e s)/(c+d*T s))=
        fun s:U=>f s.val:=by
      funext s
      dsimp [f,quotient,T,e]
      congr 1
      ring
    rw [hEq,range_subtype_image] at H
    exact H
  · rw [Set.not_nonempty_iff_eq_empty.mp h,image_empty]
    exact simpleCover_empty 3
/-- Combine the classes along one path with the terminal leaf. -/
theorem actual_path_cover {n:ℕ} (hn:2 ≤ n) (A B c d:ℝ) (hcd:c≠0∨d≠0) (v:Bool):
    SecondCover 12 3 ((fun s:word n=>quotient s A B c d) '' {s|matchesException s c d v}):=by
  let a:=finalPath n A B c d v
  let I:Type:={s:word n // matchesException s c d v ∧ s≠a}
  let T:=fun s:I=>t s.val
  let e:=fun s:I=>z s.val-prefixC a n-prefixD a n*t s.val
  let g:=fun s:I=>firstDiff s.property.2
  let f:=fun s:I=>quotient s.val A B c d
  have he:∀ s:I,Directional.Example.delta n (g s)/2 ≤ |e s| ∧ |e s| ≤ 2*Directional.Example.delta n (g s):=
    fun s=>first_difference_scale (firstDiff_lt s.property.2) (firstDiff_prefix s.property.2) (firstDiff_ne s.property.2)
  have hGroup:∀ k:ℕ,SimpleCover 3 (f '' {s:I|g s=k}):=
    path_group_simple_cover hn A B c d hcd v
  have hEq:(fun s:I=>(A+prefixC a n+(B+prefixD a n)*T s+e s)/(c+d*T s))=f:=by
    funext s
    dsimp [f,quotient,T,e];congr 1;ring
  have HGroup:∀ j,SimpleCover 3 ((fun s:I=>(A+prefixC a n+(B+prefixD a n)*T s+e s)/(c+d*T s)) '' {s|g s=j}):=by
    rw [hEq];exact hGroup
  have H:=actual_combine_groups T e g (Directional.Example.delta n) (fun _=>Directional.Example.tau n)
    (A+prefixC a n) (B+prefixD a n) c d hcd 3 (by norm_num)
    (fun s=>t_pos _) (fun s=>t_le_one _) (show separated T from fun i j hij=>t_separated n i.val j.val (fun he=>hij (Subtype.ext he)))
    (delta_pos n) (fun _=>⟨tau_pos _,tau_le_one _⟩) (actual_delta_sep n)
    (fun s=>tau_le_t hn s.val) he HGroup
  rw [hEq] at H
  have hA:SecondCover 1 3 ({quotient a A B c d}:Set ℝ):=
    secondCover_one (simplePart_second (by norm_num) (simplePart_subsingleton subsingleton_singleton))
  apply secondCover_mono (secondCover_union H hA)
  rintro x ⟨s,hs,rfl⟩
  by_cases h:s=a
  · subst s;exact Or.inr rfl
  · exact Or.inl ⟨⟨s,hs,h⟩,rfl⟩
/-- Two comparison paths cover every word of the block. -/
theorem actual_block_cover {n:ℕ} (hn:2 ≤ n) (A B c d:ℝ) (hcd:c≠0∨d≠0):
    SecondCover 24 3 (range (fun s:word n=>quotient s A B c d)):=by
  apply secondCover_mono (secondCover_union (actual_path_cover hn A B c d hcd false)
    (actual_path_cover hn A B c d hcd true))
  rintro x ⟨s,rfl⟩
  obtain ⟨b,hb⟩:=every_word_matches s c d
  cases b
  · exact Or.inl ⟨s,hb,rfl⟩
  · exact Or.inr ⟨s,hb,rfl⟩
/-- The total digit error meets the first-order criterion in an ordinary block. -/
lemma ordinary_block_tail {n:ℕ} (hn:2 ≤ n) (s:word n) (A B c d:ℝ)
    (hcd:c≠0∨d≠0) (h1:¬exception c d (sigma n)) (h2:¬nearBlock A B c d n):
    |tail s 0 n| *max |c| (|d| *t s) ≤
      |c*(B+amplitude n*sigma n)-d*(A+amplitude n)| *t s/4:=by
  rw [abs_of_nonneg (tail_nonneg _ _ _)]
  have hb:=ordinary_block_det A B c d hcd h1 h2
  have ht:tail s 0 n ≤ 3*amplitude n*sigma n*Directional.Example.tau n*q^2:=by
    have H:=tail_bound s 0 n
    rw [delta_zero] at H
    linarith
  have hτ:=tau_le_t hn s
  have hgate:sigma n*Directional.Example.tau n*max |c| (|d| *t s) ≤ t s*max (|c| *sigma n) |d|:=by
    rw [mul_max_of_nonneg _ _ (mul_nonneg (sigma_pos _).le (tau_pos _).le),
      mul_max_of_nonneg _ _ (t_pos s).le]
    apply max_le
    · have H:sigma n*Directional.Example.tau n*|c| ≤ t s*(|c| *sigma n):=by
        have H:=mul_le_mul_of_nonneg_right hτ (mul_nonneg (sigma_pos n).le (abs_nonneg c))
        nlinarith
      exact H.trans (le_max_left _ _)
    · have H:sigma n*Directional.Example.tau n*(|d| *t s) ≤ t s*|d|:=by
        have H:=mul_le_one₀ (sigma_le_one n) (tau_pos n).le (tau_le_one n)
        have HH:=mul_le_mul_of_nonneg_right H (mul_nonneg (abs_nonneg d) (t_pos s).le)
        nlinarith
      exact H.trans (le_max_right _ _)
  have H1:=mul_le_mul_of_nonneg_right ht (le_trans (abs_nonneg c) (le_max_left |c| (|d| *t s)))
  have H2:=mul_le_mul_of_nonneg_left hgate (show 0 ≤ 3*amplitude n*q^2 by
    exact mul_nonneg (mul_nonneg (by norm_num) (amplitude_pos _).le) (sq_nonneg _))
  have H3:=mul_le_mul_of_nonneg_right hb (t_pos s).le
  have hq:3*q^2 ≤ 1/8:=by norm_num [q]
  have H4:=mul_le_mul_of_nonneg_right hq (mul_nonneg (J_pos n hcd).le (t_pos s).le)
  unfold J at H3 H4
  nlinarith
/-- One ordinary block has a uniform simple cover. -/
theorem actual_ordinary_block_first {n:ℕ} (hn:2 ≤ n) (A B c d:ℝ) (hcd:c≠0∨d≠0)
    (h1:¬exception c d (sigma n)) (h2:¬nearBlock A B c d n):
    SimpleCover 3 (range (fun s:word n=>quotient s A B c d)):=by
  have hW: c*(B+amplitude n*sigma n)-d*(A+amplitude n)≠0:=
    abs_pos.mp ((half_pos (J_pos n hcd)).trans_le (ordinary_block_det A B c d hcd h1 h2))
  have H:=actual_first_order_cover (fun s:word n=>t s) (fun s=>tail s 0 n) (fun s=>t_pos s)
    (t_separated n) (A+amplitude n) (B+amplitude n*sigma n) c d hW
    (fun s=>ordinary_block_tail hn s A B c d hcd h1 h2)
  have hf:(fun s:word n=>(A+amplitude n+(B+amplitude n*sigma n)*t s+tail s 0 n)/(c+d*t s))=
    fun s:word n=>quotient s A B c d:=by
    funext s
    unfold quotient z
    congr 1
    ring
  rwa [hf] at H
/-- The normalized quotient on the entire disjoint union of blocks. -/
def globalQ (A B c d:ℝ) (s:GlobalLeaf):ℝ:=quotient s.2 A B c d
/-- Leaves in blocks passing both ordinary comparison tests. -/
def ordinaryLeaves (A B c d:ℝ):Set GlobalLeaf:=
  {s|¬exception c d (sigma s.1.val) ∧ ¬nearBlock A B c d s.1.val}
/-- Leaves with an exceptional horizontal slope. -/
def exceptionalLeaves1 (c d:ℝ):Set GlobalLeaf:=
  {s|exception c d (sigma s.1.val)}
/-- Leaves in the exceptional near-cancellation block. -/
def exceptionalLeaves2 (A B c d:ℝ):Set GlobalLeaf:=
  {s|nearBlock A B c d s.1.val}
/-- A single-block subfamily is controlled by the full block quotient. -/
lemma leaf_block_image_subset (A B c d:ℝ) (n:ℕ) (U:Set GlobalLeaf)
    (hU:∀ s∈U,s.1.val=n):
    globalQ A B c d '' U⊆range (fun s:word n=>quotient s A B c d):=by
  rintro x ⟨⟨⟨m,hm⟩,s⟩,hu,rfl⟩
  have he:m=n:=hU _ hu
  subst m
  exact ⟨s,rfl⟩
/-- Combine all ordinary block covers using separated block amplitudes. -/
theorem actual_ordinary_leaves_cover (A B c d:ℝ) (hcd:c≠0∨d≠0):
    SecondCover 11 3 (globalQ A B c d '' ordinaryLeaves A B c d):=by
  let U:=ordinaryLeaves A B c d
  let F:=globalQ A B c d
  let T:=fun s:U=>timeOf s.val
  let E:=fun s:U=>heightOf s.val
  let g:=fun s:U=>s.val.1.val-2
  have hId:∀ s:U,g s+2=s.val.1.val:=fun s=>by dsimp [g];have H:=s.val.1.property;omega
  have he:∀ s:U,amplitude (g s+2)/2 ≤ |E s| ∧ |E s| ≤ 2*amplitude (g s+2):=by
    intro s
    rw [hId]
    change amplitude s.val.1.val/2 ≤ |z s.val.2| ∧ |z s.val.2| ≤ 2*amplitude s.val.1.val
    rw [abs_of_nonneg ((amplitude_pos _).le.trans (z_lower s.val.2))]
    exact ⟨(show amplitude s.val.1.val/2 ≤ amplitude s.val.1.val by linarith [amplitude_pos s.val.1.val]).trans (z_lower _),z_upper s.val.1.property _⟩
  have hGroup:∀ j:ℕ,SimpleCover 3 ((fun s:U=>F s.val) '' {s:U|g s=j}):=by
    intro j
    let V:Set U:={s|g s=j}
    by_cases h:V.Nonempty
    · obtain ⟨s,hs⟩:=h
      have hs':g s=j:=hs
      have he:s.val.1.val=j+2:=(hId s).symm.trans (by rw [hs'])
      have hE1:¬exception c d (sigma (j+2)):=by rw [←he];exact s.property.1
      have hE2:¬nearBlock A B c d (j+2):=by rw [←he];exact s.property.2
      apply simpleCover_mono (actual_ordinary_block_first (n:=j+2) (by omega) A B c d hcd hE1 hE2)
      rintro x ⟨u,hu,rfl⟩
      have hu':g u=j:=hu
      have H:u.val.1.val=j+2:=(hId u).symm.trans (by rw [hu'])
      exact leaf_block_image_subset A B c d (j+2) {u.val} (fun t ht=>by have hEq:t=u.val:=ht;rw [hEq];exact H) ⟨u.val,rfl,rfl⟩
    · change SimpleCover 3 ((fun s:U=>F s.val) '' V)
      rw [Set.not_nonempty_iff_eq_empty.mp h,image_empty]
      exact simpleCover_empty 3
  have H:=actual_combine_groups T E g (fun j=>amplitude (j+2)) (fun j=>Directional.Example.tau (j+2))
    A B c d hcd 3 (by norm_num)
    (fun i=>t_pos i.val.2) (fun i=>t_le_one i.val.2)
    (separated_subtype timeOf_separated U)
    (fun j=>amplitude_pos _) (fun j=>⟨tau_pos _,tau_le_one _⟩)
    actual_amplitude_sep (fun s=>by change Directional.Example.tau (g s+2) ≤ t s.val.2;rw [hId];exact tau_le_t s.val.1.property s.val.2) he hGroup
  change SecondCover 11 3 (range (fun s:U=>F s.val)) at H
  rwa [range_subtype_image] at H
/-- The first exceptional class lies in at most one block. -/
theorem actual_exceptional_leaves_one (A B c d:ℝ) (hcd:c≠0∨d≠0):
    SecondCover 24 3 (globalQ A B c d '' exceptionalLeaves1 c d):=by
  by_cases h:(exceptionalLeaves1 c d).Nonempty
  · obtain ⟨i,hi⟩:=h
    apply secondCover_mono (actual_block_cover i.1.property A B c d hcd)
    apply leaf_block_image_subset
    intro s hs
    exact exceptional_unique sigma_pos (fun _ _=>sigma_scales_sep) hs hi
  · rw [Set.not_nonempty_iff_eq_empty.mp h,image_empty]
    exact secondCover_empty _ _
/-- The second exceptional class lies in at most one block. -/
theorem actual_exceptional_leaves_two (A B c d:ℝ) (hcd:c≠0∨d≠0):
    SecondCover 24 3 (globalQ A B c d '' exceptionalLeaves2 A B c d):=by
  by_cases h:(exceptionalLeaves2 A B c d).Nonempty
  · obtain ⟨i,hi⟩:=h
    apply secondCover_mono (actual_block_cover i.1.property A B c d hcd)
    apply leaf_block_image_subset
    intro s hs
    exact near_unique hcd s.1.property i.1.property hs hi
  · rw [Set.not_nonempty_iff_eq_empty.mp h,image_empty]
    exact secondCover_empty _ _
/-- The normalized global quotient has a uniform second-order cover. -/
theorem actual_normalized_global_cover (A B c d:ℝ) (hcd:c≠0∨d≠0):
    SecondCover 59 3 (range (globalQ A B c d)):=by
  apply secondCover_mono (secondCover_union (secondCover_union (actual_ordinary_leaves_cover A B c d hcd)
    (actual_exceptional_leaves_one A B c d hcd)) (actual_exceptional_leaves_two A B c d hcd))
  rintro x ⟨s,rfl⟩
  by_cases h:exception c d (sigma s.1.val)
  · exact Or.inl (Or.inr ⟨s,h,rfl⟩)
  by_cases h':nearBlock A B c d s.1.val
  · exact Or.inr ⟨s,h',rfl⟩
  exact Or.inl (Or.inl ⟨s,⟨h,h'⟩,rfl⟩)
/-- The horizontal range alone has a uniform second-order annular cover. -/
lemma time_annOrder:AnnOrder 2 59 (range timeOf):=by
  have H:=simple_from_distances timeOf timeOf 0 1 (by norm_num)
    (fun i=>t_pos _) timeOf_separated (fun i=>by
      have ht:0<timeOf i:=t_pos i.2
      rw [sub_zero,abs_of_pos ht]
      constructor <;> linarith [t_pos i.2])
  exact annOrder_promote 1 (by norm_num) (simpleCover_annOrder (by norm_num) (by norm_num:1 ≤ 59) (simpleCover_one H))
/-- Convert the normalized cover into annular order. -/
lemma normalized_annOrder (A B c d:ℝ) (hcd:c≠0∨d≠0):
    AnnOrder 2 59 (range (globalQ A B c d)):=
  secondCover_annOrder (by norm_num) le_rfl (by norm_num) (actual_normalized_global_cover A B c d hcd)
/-- Evaluate an arbitrary linear form before normalizing a direction. -/
def rawLinear (a b c:ℝ) (i:GlobalLeaf):ℝ:=a+b*timeOf i+c*heightOf i
/-- All quotient observations with nonzero denominator. -/
def rawQuot (a b c d e f:ℝ):Set ℝ:=
  (fun i:GlobalLeaf=>rawLinear a b c i/rawLinear d e f i) '' {i|rawLinear d e f i≠0}
/-- A constant quotient has at most one value. -/
lemma rawQuot_sub_singleton {a b c d e f w:ℝ}
    (h:∀ i:GlobalLeaf,rawLinear d e f i≠0 → rawLinear a b c i/rawLinear d e f i=w):
    rawQuot a b c d e f⊆{w}:=by
  rintro x ⟨i,hi,rfl⟩
  exact h i hi
/-- Undo row operations, treating poles and dependent rows explicitly. -/
theorem actual_raw_projective_cover (a b c d e f:ℝ):
    AnnOrder 2 (largeBound+1) (rawQuot a b c d e f):=by
  by_cases hc:c=0
  · by_cases hf:f=0
    · have H:=annOrder_fractional_range 2 59 timeOf time_annOrder (by norm_num) a b d e
      have hS:rawQuot a b c d e f⊆
          (fun i:GlobalLeaf=>fractionalMap a b d e (timeOf i)) '' {i|d+e*timeOf i≠0}:=by
        rintro x ⟨i,hi,rfl⟩
        refine ⟨i,?_,?_⟩
        · simpa [rawLinear,hf] using hi
        · simp [rawLinear,hc,hf,fractionalMap]
      exact annOrder_monoBound _ (by omega:largeBound ≤ largeBound+1) (annOrder_monoSet H hS)
    · by_cases hab:a=0∧b=0
      · apply annOrder_monoSet (annOrder_subsingleton 2 (show 1 ≤ largeBound+1 by omega) (S:={0}) subsingleton_singleton)
        apply rawQuot_sub_singleton
        intro i hi
        simp [rawLinear,hc,hab.1,hab.2]
      · have hab':a≠0∨b≠0:=by by_contra! H;exact hab H
        let T:=globalQ (d/f) (e/f) a b
        have hT:AnnOrder 2 59 (range T):=normalized_annOrder _ _ _ _ hab'
        have H:=annOrder_fractional_range 2 59 T hT (by norm_num) 1 0 0 f
        have H0:AnnOrder 2 1 ({0}:Set ℝ):=annOrder_subsingleton 2 le_rfl subsingleton_singleton
        apply annOrder_monoSet (annOrder_union 2 H H0)
        rintro x ⟨i,hi,rfl⟩
        change rawLinear d e f i≠0 at hi
        by_cases hD:rawLinear a b c i=0
        · apply Or.inr
          change rawLinear a b c i/rawLinear d e f i=0
          rw [hD,zero_div]
        · apply Or.inl
          have hD':a+b*timeOf i≠0:=by simpa [rawLinear,hc] using hD
          have hT_eq:T i=rawLinear d e f i/(f*(a+b*timeOf i)):=by
            have h0:f*(a+b*timeOf i)≠0:=mul_ne_zero hf hD'
            change (d/f+e/f*timeOf i+heightOf i)/(a+b*timeOf i)=_
            unfold rawLinear
            field_simp [hf,hD',h0] <;> ring
          have hU:f*T i≠0:=by rw [hT_eq,mul_ne_zero_iff];exact ⟨hf,div_ne_zero hi (mul_ne_zero hf hD')⟩
          refine ⟨i,by simpa using hU,?_⟩
          change fractionalMap 1 0 0 f (T i)=rawLinear a b c i/rawLinear d e f i
          unfold fractionalMap
          rw [zero_mul,add_zero,zero_add,hT_eq]
          have hF:rawLinear d e f i≠0:=hi
          unfold rawLinear at *
          rw [hc,zero_mul,add_zero]
          field_simp [hf,hF,hD',mul_ne_zero hf hD'] <;> ring
  · let C:=d-f*(a/c)
    let D:=e-f*(b/c)
    by_cases hCD:C=0∧D=0
    · have heq:∀ i:GlobalLeaf,rawLinear d e f i=(f/c)*rawLinear a b c i:=by
        intro i
        have h1:d=f*(a/c):=sub_eq_zero.mp hCD.1
        have h2:e=f*(b/c):=sub_eq_zero.mp hCD.2
        unfold rawLinear
        rw [h1,h2]
        field_simp [hc] <;> ring
      apply annOrder_monoSet (annOrder_subsingleton 2 (show 1 ≤ largeBound+1 by omega) (S:={c/f}) subsingleton_singleton)
      apply rawQuot_sub_singleton
      intro i hi
      have hf:f≠0:=by intro h;apply hi;rw [heq,h,zero_div,zero_mul]
      have hN:rawLinear a b c i≠0:=by intro h;apply hi;rw [heq,h,mul_zero]
      rw [heq]
      field_simp [hf,hc,hN] <;> ring
    · have hCD':C≠0∨D≠0:=by by_contra! H;exact hCD H
      let T:=globalQ (a/c) (b/c) C D
      have hT:AnnOrder 2 59 (range T):=normalized_annOrder _ _ _ _ hCD'
      have H:=annOrder_fractional_range 2 59 T hT (by norm_num) 0 c 1 f
      have H0:AnnOrder 2 1 ({c/f}:Set ℝ):=annOrder_subsingleton 2 le_rfl subsingleton_singleton
      apply annOrder_monoSet (annOrder_union 2 H H0)
      rintro x ⟨i,hi,rfl⟩
      change rawLinear d e f i≠0 at hi
      have heq:rawLinear d e f i=C+D*timeOf i+(f/c)*rawLinear a b c i:=by
        unfold rawLinear
        dsimp [C,D]
        field_simp [hc] <;> ring
      by_cases hD:C+D*timeOf i=0
      · apply Or.inr
        have hF:f≠0:=by intro h;apply hi;rw [heq,hD,h,zero_div,zero_mul,add_zero]
        have hN:rawLinear a b c i≠0:=by intro h;apply hi;rw [heq,hD,h,mul_zero,add_zero]
        change rawLinear a b c i/rawLinear d e f i=c/f
        rw [heq,hD,zero_add]
        field_simp [hc,hF,hN] <;> ring
      · apply Or.inl
        have hT_eq:T i=rawLinear a b c i/(c*(C+D*timeOf i)):=by
          change (a/c+b/c*timeOf i+heightOf i)/(C+D*timeOf i)=_
          unfold rawLinear
          field_simp [hc,hD,mul_ne_zero hc hD] <;> ring
        have hden:1+f*T i=rawLinear d e f i/(C+D*timeOf i):=by
          rw [hT_eq,heq]
          field_simp [hc,hD,mul_ne_zero hc hD] <;> ring
        refine ⟨i,by change 1+f*T i≠0;rw [hden];exact div_ne_zero hi hD,?_⟩
        change fractionalMap 0 c 1 f (T i)=rawLinear a b c i/rawLinear d e f i
        unfold fractionalMap
        rw [zero_add,hden,hT_eq]
        field_simp [hc,hD,hi,mul_ne_zero hc hD] <;> ring
/-- The quotient set of a pair of ambient linear forms on all directions. -/
def quotientOfForms {D:ℕ} (hD:3 ≤ D) (L H:Directional.Form (EVec D)):Set ℝ:=
  {r|∃ u∈directions hD,H u≠0 ∧ r=L u/H u}
/-- An ambient linear observation depends only on the three raw coordinates. -/
lemma rawVec_form {D n:ℕ} (hD:3 ≤ D) (L:Directional.Form (EVec D)) (s:word n):
    L (rawVec s)=L (firstAxis hD)+L (EuclideanSpace.single (yIndex hD) 1)*t s+
      L (EuclideanSpace.single (zIndex hD) 1)*z s:=by
  rw [rawVec_decomp hD s]
  simp only [map_add,map_smul,smul_eq_mul]
  ring
/-- All fixed pairs of ambient forms have the same uniform order-two bound. -/
theorem actual_all_forms_annOrder {D:ℕ} (hD:3 ≤ D) (L H:Directional.Form (EVec D)):
    AnnOrder 2 (largeBound+1) (quotientOfForms hD L H):=by
  let a:=L (firstAxis hD)
  let b:=L (EuclideanSpace.single (yIndex hD) 1)
  let c:=L (EuclideanSpace.single (zIndex hD) 1)
  let d:=H (firstAxis hD)
  let e:=H (EuclideanSpace.single (yIndex hD) 1)
  let f:=H (EuclideanSpace.single (zIndex hD) 1)
  apply annOrder_monoSet (actual_raw_projective_cover a b c d e f)
  rintro r ⟨u,hu,hH,hr⟩
  obtain ⟨n,s,rfl⟩:=mem_iUnion.mp hu
  let i:GlobalLeaf:=⟨n,s⟩
  have hL:rawLinear a b c i=L (rawVec s):=(rawVec_form hD L s).symm
  have hR:rawLinear d e f i=H (rawVec s):=(rawVec_form hD H s).symm
  have hraw:H (rawVec s)≠0:=by
    intro he
    apply hH
    simp [direction,tubeUnitAxis,map_smul,he]
  refine ⟨i,by change rawLinear d e f i≠0;rw [hR];exact hraw,?_⟩
  change rawLinear a b c i/rawLinear d e f i = r
  rw [hL,hR,hr]
  unfold direction tubeUnitAxis
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  field_simp [norm_ne_zero_iff.mpr (rawVec_ne hD s),hraw]

/-- The starting indices of a block coincide for every actual leaf length. -/
lemma coord_eq {n : ℕ} (hn : 2 ≤ n) (s : word n) :
    coord labels.order (encode n s) = t s := by
  rw [coord,geoScale,t,leafNumber]
  have hp := pow2_ge_add_two n hn
  change q ^ (2 ^ n - 4 + (wordCode n s).val + 1) = q ^ (2 ^ n - 3 + (wordCode n s).val)
  congr 1
  omega

/-- The numerical value of each digit is unchanged by the alphabet conversion. -/
lemma digit_eq {n : ℕ} (s : word n) (i : Fin n) :
    (((encode n s) i).val : ℝ) = digit s i.val := by
  rw [digit,dif_pos i.isLt]
  change ((finTwoEquiv.symm (s i)).val : ℝ) = bitValue (s i)
  cases s i <;> norm_num [finTwoEquiv,bitValue]

/-- The vertical coordinate includes exactly one term per digit of the original word. -/
lemma code_eq {n : ℕ} (hn : 2 ≤ n) (s : word n) :
    code labels.order (encode n s) = z s := by
  rw [code,geoAmp hn,geoScale,coord_eq hn,z,sigma]
  congr 1
  unfold digitTail tail
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Nat.zero_le,if_true,Nat.zero_add,term,digit_eq,geoDelta hn,
    geoScale,coord_eq hn,rho]

/-- Normalize the same raw leaf in Euclidean space, without changing its labels. -/
lemma direction_eq {D n : ℕ} (hn : 2 ≤ n) (s : word n) :
    let r := raw D (coord labels.order (encode n s)) (code labels.order (encode n s))
    ‖r‖⁻¹ • r = (direction s : Vec D) := by
  dsimp only
  rw [coord_eq hn,code_eq hn] <;> rfl

/-- The complete family agrees, including the restriction to blocks of length at least two. -/
lemma family_eq {D : ℕ} (hD : 3 ≤ D) : exampleSet D labels.order = directions hD := by
  ext x
  constructor
  · rintro ⟨_,⟨n,hn,s,rfl⟩,rfl⟩
    obtain ⟨w,rfl⟩ := (encode n).surjective s
    exact mem_iUnion.mpr ⟨⟨n,hn⟩,w,(direction_eq (D := D) hn w).symm⟩
  · intro hx
    obtain ⟨n,s,rfl⟩ := mem_iUnion.mp hx
    exact ⟨_,⟨n.val,n.property,encode n.val s,rfl⟩,direction_eq n.property s⟩

end End112Ordered

/-- Corollary 9.3. The very same explicit family works at every tolerance,
with the first coordinate as the common denominator in the infinite-rank witness. -/
theorem strict_separation (D : ℕ) (hD : 3 ≤ D) (o : OrderingOfWords) :
    let X : Form D := EuclideanSpace.projₗ (⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hD⟩ : Fin D)
    ∀ η : ℝ, 0 < η → η < 1 / 2 →
      fixedW η (exampleSet D o) < ⊤ ∧ weight η (exampleSet D o) X = ⊤ ∧
        rankW η (exampleSet D o) = ⊤ := by
  letI lab : End112Ordered.Indexing := ⟨o⟩
  intro X η hη hη'
  have he : exampleSet D o = End112Ordered.directions hD := End112Ordered.family_eq hD
  rw [he,end112_fixed_eq,r112WeightEq,r112RankEq]
  obtain ⟨m,hm⟩ := Directional.actual_annOrder_scalar_bound hη hη' 2
    (Directional.Example.largeBound + 1)
  have hb : Directional.fixedWeight η (End112Ordered.directions hD) ≤ (m : ℕ∞) :=
    iSup_le fun L => iSup_le fun H => hm _ (End112Ordered.actual_all_forms_annOrder hD L H)
  have hx : Directional.treeWeight X η (End112Ordered.directions hD) = ⊤ :=
    End112Ordered.actual_example_fixed_denominator_infinite hD hη
  refine ⟨hb.trans_lt (ENat.coe_lt_top m),hx,top_unique ?_⟩
  rw [← hx]
  exact le_iSup (fun h : Form D => Directional.treeWeight h η (End112Ordered.directions hD)) X

/-- At one exponent a bound for either operator precludes infinite
adaptive rank, using the finite Kakeya witnesses and indicator testing. -/
lemma end112_finite_of_strong (hD : 2 ≤ D) {S : Set (Vec D)} (hz : 0 ∉ S)
    {η p : ℝ} (hη : 0 < η) (hη' : η < 1 / 2) (hp : 1 < p)
    {t : Kind} (h : Strong t S p) : rankW η S < ⊤ := by
  have ho := kakeya_obstruction hD S hz η hη hη'
  apply lt_top_iff_ne_top.mpr
  intro ht
  exact ho.2.1 (ho.1 ht) p hp.le t (main112_strong_restricted (zero_lt_one.trans hp) h)

/-- Corollary 9.4. The implications between amended sublacunarity, Kakeya-type
sets and unboundedness, including both failures and the planar converse. -/
theorem amended_implications (D : ℕ) (hD : 2 ≤ D) :
    (∀ S : Set (Vec D), UnitSet S →
      (¬ SectionCover S → Kakeya S) ∧ (Kakeya S ↔ BothUnbounded S) ∧
      (D = 2 → (¬ SectionCover S ↔ Kakeya S))) ∧
    (3 ≤ D → (∃ S : Set (Vec D), UnitSet S ∧ Kakeya S ∧ SectionCover S) ∧
      ∃ S : Set (Vec D), UnitSet S ∧ BothUnbounded S ∧ SectionCover S) := by
  constructor
  · intro S hS
    have hz : 0 ∉ S := by
      intro h
      simpa using hS 0 h
    have h := (characterization D hD).1 S hS
    have hf := fixed_observations hD S hS (1/10) (by norm_num) (by norm_num)
    have hr : fixedW (1/10) S ≤ rankW (1/10) S := by
      rw [end112_fixed_eq,r112RankEq]
      exact Directional.fixedWeight_le_adaptive _ _
    have hfor : ¬ SectionCover S → Kakeya S := by
      intro hs
      by_contra hn
      exact hs (hf.1.mpr (hr.trans_lt (h.2.2.1.mpr hn)))
    refine ⟨hfor,⟨?_,?_⟩,?_⟩
    · intro hk p hp t ht
      exact (h.2.2.1.mp (end112_finite_of_strong hD hz (η := 1/10) (by norm_num) (by norm_num) hp ht)) hk
    · intro hu
      by_contra hk
      exact hu 2 (by norm_num) .line (h.2.1.mp (h.2.2.1.mpr hk) 2 (by norm_num) .line)
    · intro htwo
      refine ⟨hfor,fun hk hs => ?_⟩
      have hfin := hf.1.mp hs
      rw [hf.2 htwo] at hfin
      exact h.2.2.1.mp hfin hk
  · intro hd
    obtain ⟨K,hK⟩ := failure_of_2014
    obtain ⟨S,hS,hs,hk,hu⟩ := hK D hd
    have hc : SectionCover S := ⟨2,K,1/2,by norm_num,by norm_num,hs⟩
    exact ⟨⟨S,hS,hk,hc⟩,⟨S,hS,hu,hc⟩⟩

/-- Deleting the zero vector preserves the set of nonzero axis representatives. -/
lemma end112_parallel_delete_zero (U : Set (Vec D)) :
    parallelSet (U \ {0}) = parallelSet U := by
  ext v
  constructor
  · rintro ⟨hv,u,hu,a,ha⟩
    exact ⟨hv,u,hu.1,a,ha⟩
  · rintro ⟨hv,u,hu,a,ha⟩
    refine ⟨hv,u,⟨hu,?_⟩,a,ha⟩
    intro he
    have h0 : u = 0 := he
    exact hv (by rw [← ha,h0,smul_zero])

/-- A possible zero limit point contributes no segment or tube to the maximum. -/
lemma end112_delete_zero (t : Kind) (U : Set (Vec D)) :
    maximal t U = maximal t (U \ {0}) := by
  funext g x
  cases t with
  | tube => simp only [maximal,tubeMax,end112_parallel_delete_zero]
  | line =>
    simp only [maximal,lineMax]
    apply iSup_congr
    intro u
    by_cases h : u = 0
    · simp [h]
    · simp [h]

/-- Finite adaptive rank controls each operator on every finite subset even
if the indexed set contains the origin. -/
lemma end112_strong_of_finite (hD : 2 ≤ D) {S : Set (Vec D)} {η : ℝ}
    (hη : 0 < η) (hη' : η < 1 / 2) (h : rankW η S < ⊤)
    (p : ℝ) (hp : 1 < p) (t : Kind) : Strong t S p := by
  obtain ⟨R,hR⟩ := ENat.ne_top_iff_exists.mp h.ne
  obtain ⟨C,hC,hb⟩ := analytic_estimate D R hD p η hp hη hη'
  have hr : rankW η (S \ {0}) ≤ (R : ℕ∞) + 1 := by
    have hm : rankW η (S \ {0}) ≤ rankW η S := by
      rw [r112RankEq,r112RankEq]
      exact Directional.adaptiveWeight_mono diff_subset
    exact (hm.trans hR.ge).trans (le_add_of_nonneg_right (zero_le))
  have hs := (hb (S \ {0}) (by simp) hr).2
  refine ⟨C,hC,?_⟩
  intro U hU hu f hf
  have hm : U \ {0} ⊆ S \ {0} := fun _ hx => ⟨hU hx.1,hx.2⟩
  have he := hs _ hm (Or.inr (hu.subset diff_subset)) f hf
  rw [end112_delete_zero t U]
  cases t with
  | line => exact (le_add_of_nonneg_right (zero_le)).trans he
  | tube => exact (le_add_of_nonneg_left (zero_le)).trans he

/-- Proposition 10.1. Closure with an arbitrarily small increase in tolerance,
and closure invariance at each single exponent for each operator. -/
theorem closure_stability (hD : 2 ≤ D) (S : Set (Vec D)) (hS : 0 ∉ S)
    (η ε : ℝ) (hη : 0 < η) (hηε : η < ε) (he : ε < 1 / 2) :
    rankW η S ≤ rankW η (closure S) ∧ rankW η (closure S) ≤ rankW ε S ∧
    ∀ p : ℝ, 1 < p → ∀ t, Strong t S p ↔ Strong t (closure S) p := by
  have hr : rankW η S ≤ rankW η (closure S) ∧ rankW η (closure S) ≤ rankW ε S := by
    simp only [r112RankEq]
    exact Directional.actual_rank_closure hηε S
  refine ⟨hr.1,hr.2,?_⟩
  intro p hp t
  constructor
  · intro h
    have hfin := end112_finite_of_strong hD hS (hη.trans hηε) he hp h
    exact end112_strong_of_finite hD hη (hηε.trans he) (hr.2.trans_lt hfin) p hp t
  · rintro ⟨C,hC,h⟩
    exact ⟨C,hC,fun U hU hu => h U (hU.trans subset_closure) hu⟩

/-- Transversality of the base segment vectors and the strip displacements.
In particular both vectors of each pair are nonzero. -/
def Transverse (b v : Fin n → Vec 2) : Prop :=
  ∀ j, ∀ s t : ℝ, s • b j + t • v j = 0 → s = 0 ∧ t = 0

/-- The full planar union for a = 0 and the terminal half union for a = 1/2. -/
def strips (z b v : Fin n → Vec 2) (a : ℝ) : Set (Vec 2) :=
  {x | ∃ j : Fin n, ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc a 1, x = z j + s • b j + t • v j}

/-- Nonzero planar displacements realized by arbitrary signed multiples of the axes. -/
def projected (S : Set (Vec D)) (L : Vec D →ₗ[ℝ] Vec 2) :=
  (L '' parallelSet S) \ {0}

/-- The two descriptions of a planar strip union agree, with the closed
rectangle in the two scalar parameters and no restriction on the base points. -/
lemma end112_strips (z b v : Fin n → Vec 2) (a : ℝ) :
    strips z b v a = Directional.planarStripUnion z b v a := by
  ext x
  constructor
  · rintro ⟨j,s,hs,t,ht,he⟩
    exact mem_iUnion.mpr ⟨j,(s,t),⟨hs,ht⟩,he.symm⟩
  · intro hx
    obtain ⟨j,⟨s,t⟩,h,he⟩ := mem_iUnion.mp hx
    exact ⟨j,s,h.1,t,h.2,he.symm⟩

/-- For unit representatives a parallel nonzero vector is precisely an
allowed displacement by a nonzero signed scalar. -/
lemma end112_parallel_iff {S : Set (Vec D)} (hS : UnitSet S) (u : Vec D) :
    u ∈ parallelSet S ↔ Directional.axisAllowed S u := by
  constructor
  · rintro ⟨hu,v,hv,a,ha⟩
    refine ⟨v,hv,a,?_,ha.symm⟩
    intro h
    exact hu (by rw [← ha,h,zero_smul])
  · rintro ⟨v,hv,a,ha,rfl⟩
    have hv' : v ≠ 0 := by
      intro h
      simpa [h] using hS v hv
    exact ⟨smul_ne_zero ha hv',v,hv,a,rfl⟩

/-- Discarding the zero image after projection gives exactly the realized
displacement set in the lifting theorem. -/
lemma end112_projected {S : Set (Vec D)} (hS : UnitSet S) (L : Vec D →ₗ[ℝ] Vec 2) :
    projected S L = Directional.realizedProjected L S := by
  ext v
  constructor
  · rintro ⟨⟨u,hu,he⟩,hv⟩
    exact ⟨hv,u,(end112_parallel_iff hS u).mp hu,he⟩
  · rintro ⟨hv,u,hu,he⟩
    exact ⟨⟨u,(end112_parallel_iff hS u).mpr hu,he⟩,hv⟩

/-- A surjection onto the plane forces the ambient dimension to be at least two. -/
lemma end112_dim (L : Vec D →ₗ[ℝ] Vec 2) (h : Function.Surjective L) : 2 ≤ D := by
  simpa only [Vec,finrank_euclideanSpace_fin] using LinearMap.finrank_le_finrank_of_surjective h

/-- Proposition B.1. Geometric lifting of a finite planar family with extension factor four. -/
theorem planar_lifting (hn : 1 ≤ n) (S : Set (Vec D)) (hS : UnitSet S)
    (L : Vec D →ₗ[ℝ] Vec 2) (hL : Function.Surjective L) (z b v : Fin n → Vec 2)
    (ht : Transverse b v) (hv : ∀ j, v j ∈ projected S L)
    (γ δ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1) (hδ : 0 < δ) :
    Realizes S 4 δ ((1 - γ) * (volume.real (strips z b v 0) / volume.real (strips z b v (1 / 2)))) := by
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have ha : ∀ j, ∃ u, Directional.axisAllowed S u ∧ L u = v j := by
    intro j
    have h := hv j
    rw [end112_projected hS L] at h
    exact h.2
  choose u hu hLu using ha
  obtain ⟨T,_,hT,hp,hg⟩ := Directional.actual_planar_lift (end112_dim L hL) L hL z b v
    (fun j => LinearIndependent.pair_iff.mpr (ht j)) u hLu S hu hδ hγ hγ'
  rw [end112_strips,end112_strips]
  exact main112_of_finite_tubes T hT hp hg

/-- Lemma B.2. Continuity of both finite-union areas and lifting from the closure
of the nonzero projected displacements, with arbitrary positive loss and radius cap. -/
theorem planar_continuity (hn : 1 ≤ n) (z b v : Fin n → Vec 2) (ht : Transverse b v) :
    ContinuousAt (fun w => volume.real (strips z b w 0)) v ∧
    ContinuousAt (fun w => volume.real (strips z b w (1 / 2))) v ∧
    ∀ D : ℕ, ∀ S : Set (Vec D), UnitSet S → ∀ L : Vec D →ₗ[ℝ] Vec 2, Function.Surjective L →
      (∀ j, v j ∈ closure (projected S L)) → ∀ γ δ : ℝ, 0 < γ → γ < 1 → 0 < δ →
      Realizes S 4 δ ((1 - γ) * (volume.real (strips z b v 0) / volume.real (strips z b v (1 / 2)))) := by
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hi : ∀ j, LinearIndependent ℝ ![b j,v j] :=
    fun j => LinearIndependent.pair_iff.mpr (ht j)
  simp_rw [end112_strips]
  refine ⟨Directional.actual_planar_area_continuous z b v (by norm_num) hi,
    Directional.actual_planar_area_continuous z b v (by norm_num) hi,?_⟩
  intro D S hS L hL hc γ δ hγ hγ' hδ
  rw [end112_projected hS L] at hc
  obtain ⟨T,_,hT,hp,hg⟩ := Directional.actual_planar_lift_approx
    (end112_dim L hL) L hL z b v hi S hc hδ hγ hγ'
  exact main112_of_finite_tubes T hT hp hg

end PalomarR112
end
