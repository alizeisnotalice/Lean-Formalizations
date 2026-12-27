module

public import Mathlib
public import R163.ActualV10Full

/-! # Additive Energy on Varieties Without Real Lines

Comparison targets for Hexagon 2612.07284v3. Algebraic sets, components, dimension
and degree are described directly in affine coordinates over the complex numbers. -/

@[expose] public section

noncomputable section

open scoped Classical

namespace PalomarR163

/-- Real affine coordinates. -/
abbrev RealPoints (n : ℕ) := Fin n → ℝ

/-- Complex affine coordinates. -/
abbrev Points (n : ℕ) := Fin n → ℂ

variable {n k : ℕ}

/-- Coordinatewise inclusion of the real points into complex affine space. -/
def embed (x : RealPoints n) : Points n := fun i => (x i : ℂ)

/-- A Zariski closed set is a common zero set of complex polynomials. -/
def algebraic (V : Set (Points n)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n) ℂ),
    ∀ x, x ∈ V ↔ ∀ f ∈ S, MvPolynomial.eval x f = 0

/-- Nonempty algebraic set irreducible for the Zariski topology. -/
def irreducible (V : Set (Points n)) : Prop :=
  algebraic V ∧ V.Nonempty ∧ ∀ U W : Set (Points n),
    algebraic U → algebraic W → V ⊆ U ∪ W → V ⊆ U ∨ V ⊆ W

/-- A maximal irreducible algebraic subset of V. -/
def component (V U : Set (Points n)) : Prop :=
  irreducible U ∧ U ⊆ V ∧
    ∀ W : Set (Points n), irreducible W → U ⊆ W → W ⊆ V → W = U

/-- Existence of a chain of irreducible closed subsets with d strict inclusions. -/
def chain (V : Set (Points n)) (d : ℕ) : Prop :=
  ∃ c : Fin (d + 1) → Set (Points n), StrictMono c ∧ ∀ i, irreducible (c i) ∧ c i ⊆ V

/-- Complex dimension at most d, also valid for the empty set. -/
def dimAtMost (V : Set (Points n)) (d : ℕ) : Prop := ¬ chain V (d + 1)

/-- Complex dimension exactly d. -/
def dimExactly (V : Set (Points n)) (d : ℕ) : Prop := chain V d ∧ dimAtMost V d

/-- The possible sizes of finite complementary affine linear sections of U. -/
def sectionSizes (U : Set (Points n)) (d : ℕ) : Set ℕ :=
  {m | ∃ (L : Points n →ₗ[ℂ] Points d) (b : Points d),
    Function.Surjective L ∧ {z ∈ U | L z = b}.Finite ∧ {z ∈ U | L z = b}.ncard = m}

/-- Geometric degree of an irreducible component via the largest finite section. -/
def componentDegree (U : Set (Points n)) (e : ℕ) : Prop :=
  ∃ d : ℕ, dimExactly U d ∧ IsGreatest (sectionSizes U d) e

/-- Total degree bound, with a contribution from every maximal irreducible component. -/
def degreeAtMost (V : Set (Points n)) (B : ℝ) : Prop :=
  ∃ (s : Finset (Set (Points n))) (e : Set (Points n) → ℕ),
    (∀ U, U ∈ s ↔ component V U) ∧
    (∀ U ∈ s, componentDegree U (e U)) ∧ (∑ U ∈ s, (e U : ℝ)) ≤ B

/-- The real locus of V. -/
def realLocus (V : Set (Points n)) : Set (RealPoints n) := {x | embed x ∈ V}

/-- Exclusion of all real affine lines with nonzero direction. -/
def noLine (V : Set (Points n)) : Prop :=
  ¬ ∃ x v : RealPoints n, v ≠ 0 ∧ ∀ s : ℝ, x + s • v ∈ realLocus V

/-- The number of ordered additive quadruples, viewed as a real number. -/
def energy (A : Finset (RealPoints n)) : ℝ :=
  ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
    (fun z => z.1.1 + z.1.2 = z.2.1 + z.2.2)).card : ℝ)

/-- Dimension exponent aₖ including k = 0,1. -/
def exponent (k : ℕ) : ℝ := if k ≤ 1 then 2 else 3 - 2 / (k : ℝ)

/-- The geometric and cardinality hypotheses of Theorem 1.1. -/
def instanceOfProblem (k : ℕ) (B : ℝ) (V : Set (Points n))
    (A : Finset (RealPoints n)) : Prop :=
  algebraic V ∧ dimAtMost V k ∧ degreeAtMost V B ∧ noLine V ∧
    (∀ x ∈ A, x ∈ realLocus V) ∧ 1 ≤ A.card

/-- The translated intersection V ∩ (V + t) over the complex numbers. -/
def translatedIntersection (V : Set (Points n)) (t : RealPoints n) : Set (Points n) :=
  {z ∈ V | z - embed t ∈ V}

/-- Lemma 3.1. Fourth-root subadditivity without a disjointness hypothesis. -/
theorem lemma_3_1 (X Y : Finset (RealPoints n)) :
    energy (X ∪ Y) ^ ((1 : ℝ) / 4) ≤
      energy X ^ ((1 : ℝ) / 4) + energy Y ^ ((1 : ℝ) / 4) := by
  exact R163.addEnergy_union_rpow_le X Y

/-- The projection used in Sections 2 and 3, given by real linear forms on complex points. -/
def goodProjection (V : Set (Points n)) (B : ℝ) (π : RealPoints n →ₗ[ℝ] RealPoints k) :
    Prop :=
  ∃ L : Points n →ₗ[ℂ] Points k, (∀ x, L (embed x) = embed (π x)) ∧
    (∀ z : Points k, ∃ x ∈ V, L x = z) ∧
    ∀ z : Points k, {x ∈ V | L x = z}.Finite ∧ ({x ∈ V | L x = z}.ncard : ℝ) ≤ B

/-- Complement of the partition wall in the target of the projection. -/
def offWall (q : MvPolynomial (Fin k) ℝ) : Set (RealPoints k) :=
  {x | MvPolynomial.eval x q ≠ 0}

/-- Projected polynomial partition with the cell occupancy bound of Section 3. -/
def partition (Z : Finset (RealPoints k)) (q : MvPolynomial (Fin k) ℝ)
    (D : ℕ) (Cpart : ℝ) : Prop :=
  q ≠ 0 ∧ q.totalDegree ≤ D ∧ ∀ x ∈ offWall q,
    ((Z.filter (fun z => z ∈ connectedComponentIn (offWall q) x)).card : ℝ) ≤
      Cpart * Z.card / (D : ℝ) ^ k

/-- The cellular part Y of A. -/
def cellular (A : Finset (RealPoints n)) (π : RealPoints n →ₗ[ℝ] RealPoints k)
    (q : MvPolynomial (Fin k) ℝ) : Finset (RealPoints n) :=
  A.filter (fun x => π x ∈ offWall q)

/-- Occupied connected components, each counted just once. -/
def labels (A : Finset (RealPoints n)) (π : RealPoints n →ₗ[ℝ] RealPoints k)
    (q : MvPolynomial (Fin k) ℝ) : Finset (Set (RealPoints k)) :=
  (cellular A π q).image (fun x => connectedComponentIn (offWall q) (π x))

/-- The points of A above a single component of the complement of the wall. -/
def cell (A : Finset (RealPoints n)) (π : RealPoints n →ₗ[ℝ] RealPoints k)
    (U : Set (RealPoints k)) : Finset (RealPoints n) :=
  A.filter (fun x => π x ∈ U)

open R163.Actual Set
open scoped BigOperators
set_option maxHeartbeats 4000000

/-! ### Irreducible chains and quotient rings -/

lemma algebraic_to_ideal {V : Set (Points n)} (h : algebraic V) :
    IsAlgebraic V := by
  obtain ⟨S, hs⟩ := h
  apply le_antisymm (MvPolynomial.zeroLocus_vanishingIdeal_le (k := ℂ) _)
  intro x hx
  apply (hs x).mpr
  intro f hf
  exact hx f (fun y hy => (hs y).mp hy f hf)

lemma algebraic_of_ideal {V : Set (Points n)} (h : IsAlgebraic V) :
    algebraic V := by
  refine ⟨(MvPolynomial.vanishingIdeal ℂ V : Set (CoordRing n)), fun x => ?_⟩
  exact Iff.of_eq (congrArg (fun U => x ∈ U) h)

lemma subset_of_ideal {U V : Set (Points n)} (hV : IsAlgebraic V)
    (h : MvPolynomial.vanishingIdeal ℂ V ≤ MvPolynomial.vanishingIdeal ℂ U) : U ⊆ V := by
  intro x hx
  rw [hV]
  exact fun p hp => h hp x hx

lemma irreducible_to_prime {V : Set (Points n)} (h : irreducible V) :
    IsIrreducibleAlgebraic V := by
  refine ⟨algebraic_to_ideal h.1, ?_, ?_⟩
  · intro he
    obtain ⟨x, hx⟩ := h.2.1
    have h1 : (1 : CoordRing n) ∈ MvPolynomial.vanishingIdeal ℂ V := by
      rw [he]
      exact Submodule.mem_top
    have hzero : MvPolynomial.eval x (1 : CoordRing n) = 0 := h1 x hx
    simpa using hzero
  · intro p q hpq
    let Z := fun f : CoordRing n => {x : Points n | MvPolynomial.eval x f = 0}
    have hZ (f : CoordRing n) : algebraic (Z f) := by
      refine ⟨{f}, ?_⟩
      simp [Z]
    have hsub : V ⊆ Z p ∪ Z q := by
      intro x hx
      have h0 : MvPolynomial.eval x (p*q) = 0 := hpq x hx
      rw [map_mul, mul_eq_zero] at h0
      exact h0
    rcases h.2.2 _ _ (hZ p) (hZ q) hsub with hu | hw
    · exact Or.inl (fun _ hx => hu hx)
    · exact Or.inr (fun _ hx => hw hx)

lemma irreducible_of_prime {V : Set (Points n)} (h : IsIrreducibleAlgebraic V) :
    irreducible V := by
  refine ⟨algebraic_of_ideal h.1, ?_, ?_⟩
  · by_contra hne
    apply h.2.ne_top
    rw [Set.not_nonempty_iff_eq_empty.mp hne, MvPolynomial.vanishingIdeal_empty]
  · intro U W hU hW hsub
    have hle : MvPolynomial.vanishingIdeal ℂ U ⊓ MvPolynomial.vanishingIdeal ℂ W ≤
        MvPolynomial.vanishingIdeal ℂ V := by
      intro p hp x hx
      exact (hsub hx).elim (fun hu => hp.1 x hu) (fun hw => hp.2 x hw)
    exact (h.2.inf_le.mp hle).imp (subset_of_ideal (algebraic_to_ideal hU))
      (subset_of_ideal (algebraic_to_ideal hW))

lemma prime_locus {P : Ideal (CoordRing n)} (hp : P.IsPrime) :
    IsIrreducibleAlgebraic (MvPolynomial.zeroLocus ℂ P) := by
  letI := hp
  refine ⟨actual_zeroLocus_algebraic P, ?_⟩
  rwa [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]

/-- A closed irreducible chain lifts, in reverse order, to the quotient spectrum. -/
lemma chain_le_krull {V : Set (Points n)} {d : ℕ} (h : chain V d) :
    (d : WithBot ℕ∞) ≤ complexDimension V := by
  obtain ⟨c, hc, hs⟩ := h
  let p : Fin (d+1) → PrimeSpectrum (CoordRing n) :=
    fun i => ⟨MvPolynomial.vanishingIdeal ℂ (c i.rev),
      (irreducible_to_prime (hs i.rev).1).2⟩
  have hp : StrictMono p := by
    intro i j hij
    have hlt : c j.rev < c i.rev := hc (Fin.rev_lt_rev.mpr hij)
    change MvPolynomial.vanishingIdeal ℂ (c i.rev) < MvPolynomial.vanishingIdeal ℂ (c j.rev)
    refine lt_of_le_not_ge (MvPolynomial.vanishingIdeal_anti_mono hlt.le) ?_
    exact fun hle => hlt.not_ge (subset_of_ideal (algebraic_to_ideal (hs j.rev).1.1) hle)
  let s : LTSeries (PrimeSpectrum (CoordRing n)) :=
    ⟨d, p, fun i => hp (Fin.castSucc_lt_succ (i := i))⟩
  have hhead : MvPolynomial.vanishingIdeal ℂ V ≤ s.head.asIdeal :=
    MvPolynomial.vanishingIdeal_anti_mono (hs (0 : Fin (d+1)).rev).2
  obtain ⟨q, hlen⟩ := quotient_chain_lift _ s hhead
  have hq := Order.LTSeries.length_le_krullDim q
  rw [hlen] at hq
  exact hq

/-- Contract a quotient chain and take the zero sets of the resulting primes. -/
lemma krull_le_of_dimAtMost {V : Set (Points n)} (ha : algebraic V)
    (hd : dimAtMost V k) : complexDimension V ≤ (k : WithBot ℕ∞) := by
  let I := MvPolynomial.vanishingIdeal ℂ V
  let f := Ideal.Quotient.mk I
  apply ENat.WithBot.lt_add_one_iff.mp
  rw [← Nat.cast_succ]
  change Order.krullDim (PrimeSpectrum (CoordRing n ⧸ I)) < ((k+1 : ℕ) : WithBot ℕ∞)
  rw [Order.krullDim_lt_coe_iff]
  intro p
  by_contra! hlen
  let j : Fin (k+1+1) → Fin (p.length+1) := Fin.castLE (Nat.succ_le_succ hlen)
  let q := fun i : Fin (k+1+1) => PrimeSpectrum.comap f (p (j i.rev))
  have hq : StrictAnti q := by
    intro i l hil
    have hh : j l.rev < j i.rev := (show l.rev < i.rev from Fin.rev_lt_rev.mpr hil)
    exact RingHom.strictMono_comap_of_surjective
      (f := f) Ideal.Quotient.mk_surjective (p.strictMono hh)
  apply hd
  refine ⟨fun i => MvPolynomial.zeroLocus ℂ (q i).asIdeal, ?_, ?_⟩
  · intro i l hil
    have hlt : (q l).asIdeal < (q i).asIdeal := hq hil
    refine lt_of_le_not_ge (MvPolynomial.zeroLocus_anti_mono hlt.le) ?_
    intro hsub
    have hle := MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) hsub
    letI := (q i).isPrime
    letI := (q l).isPrime
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus,
      MvPolynomial.IsPrime.vanishingIdeal_zeroLocus] at hle
    exact hlt.not_ge hle
  · intro i
    refine ⟨irreducible_of_prime (prime_locus (q i).isPrime), ?_⟩
    have hle : I ≤ (q i).asIdeal := by
      change I ≤ Ideal.comap (Ideal.Quotient.mk I) (p (j i.rev)).asIdeal
      exact (show I = RingHom.ker (Ideal.Quotient.mk I) from Ideal.mk_ker.symm).le.trans
        (Ideal.ker_le_comap _)
    intro x hx
    rw [algebraic_to_ideal ha]
    exact MvPolynomial.zeroLocus_anti_mono hle hx

lemma dim_eq_krull {V : Set (Points n)} (ha : algebraic V) (hd : dimExactly V k) :
    complexDimension V = (k : WithBot ℕ∞) :=
  le_antisymm (krull_le_of_dimAtMost ha hd.2) (chain_le_krull hd.1)

lemma dimExactly_of_krull {V : Set (Points n)} (hi : irreducible V)
    (he : complexDimension V = (k : WithBot ℕ∞)) : dimExactly V k := by
  constructor
  · cases k with
    | zero =>
      refine ⟨fun _ => V, ?_, fun _ => ⟨hi, Set.Subset.rfl⟩⟩
      intro i j hij
      have hi : i.val = j.val := by omega
      exact (hij.ne (Fin.ext hi)).elim
    | succ d =>
      by_contra hc
      have hh := krull_le_of_dimAtMost hi.1 (k := d) hc
      rw [he] at hh
      have : d + 1 ≤ d := by exact_mod_cast hh
      omega
  · intro hc
    have hh := chain_le_krull hc
    rw [he] at hh
    have : k + 1 ≤ k := by exact_mod_cast hh
    omega

/-! ### Finite affine sections and the generic projective degree -/

lemma finite_section_bound {V : Set (Points n)} {d b : ℕ}
    (hi : IsIrreducibleAlgebraic V) (hd : complexDimension V = (d : WithBot ℕ∞))
    (hb : ProjectiveDegreeLE V d b) :
    ∀ m ∈ sectionSizes V d, m ≤ b := by
  rintro m ⟨L, y, _, hf, rfl⟩
  let C : Fin d → Points (n+1) := fun i =>
    Fin.cons (α := fun _ => ℂ) (-y i) (fun j => L (Pi.single j 1) i)
  have he : {x ∈ V | L x = y} = affineComplexSection V C := by
    ext x
    have hx (i : Fin d) : (∑ j : Fin n, L (Pi.single j 1) i * x j) = L x i := by
      simpa only [linearComponentPoly, map_sum, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X] using linearComponentPoly_eval L i x
    change (x ∈ V ∧ L x = y) ↔
      (x ∈ V ∧ ∀ i, C i 0 + ∑ j : Fin n, C i j.succ * x j = 0)
    refine and_congr_right (fun _ => ?_)
    constructor
    · intro h i
      simp only [C, Fin.cons_zero, Fin.cons_succ, hx, h, neg_add_cancel]
    · intro h
      funext i
      have hi' := h i
      simp only [C, Fin.cons_zero, Fin.cons_succ, hx] at hi'
      exact sub_eq_zero.mp (by rw [sub_eq_add_neg,add_comm]; exact hi' : L x i - y i = 0)
  rw [he] at hf ⊢
  exact actual_special_affine_section_le hi hd hb C hf

/-- A generic projective count is achieved by a surjective linear map with
a finite affine fiber. The good center removes points at infinity. -/
lemma attained_degree {V : Set (Points n)} {d : ℕ}
    (hi : IsIrreducibleAlgebraic V) (hd : complexDimension V = (d : WithBot ℕ∞)) :
    ∃ b : ℕ, 1 ≤ b ∧ ProjectiveDegreeLE V d b ∧ IsGreatest (sectionSizes V d) b := by
  obtain ⟨b, G, hb, hG, hcount⟩ := actual_generic_projective_count_positive hi hd
  have hdeg : ProjectiveDegreeLE V d b :=
    ⟨G, hG, fun C hC => ⟨(hcount C hC).1, (hcount C hC).2.le⟩⟩
  obtain ⟨M, y, hgate, hcenter, hfib⟩ :=
    actual_good_center_normalization_with_gate hi hd hG
  have hsize := (hcount (affineSectionParameters M (realEmbed y)) hgate).2
  rw [actual_projective_section_affine_eq hi.1 M hcenter,
    Set.ncard_image_of_injective _ (affine_projective_embedding_inj n)] at hsize
  refine ⟨b, hb, hdeg, ?_, finite_section_bound hi hd hdeg⟩
  refine ⟨complexMatrixProjection M, realEmbed y, ?_, (hfib _).1, hsize⟩
  intro z
  obtain ⟨x, _, hx⟩ := (hfib z).2
  exact ⟨x, hx⟩

lemma budget_of_degree {U : Set (Points n)} {e : ℕ}
    (hu : irreducible U) (he : componentDegree U e) :
    ∃ d : ℕ, ProjectiveIrredBudget d e U := by
  obtain ⟨d, hd, hmax⟩ := he
  have hi := irreducible_to_prime hu
  have hdim := dim_eq_krull hu.1 hd
  obtain ⟨b, hb, hdeg, hmax'⟩ := attained_degree hi hdim
  have hbe : b = e := hmax'.unique hmax
  subst e
  exact ⟨d, hi, hdim, hb, hdeg⟩

lemma degree_of_budget {U : Set (Points n)} {d b : ℕ}
    (h : ProjectiveIrredBudget d b U) : ∃ e ≤ b, componentDegree U e := by
  obtain ⟨e, _, _, hmax⟩ := attained_degree h.1 h.2.1
  exact ⟨e, finite_section_bound h.1 h.2.1 h.2.2.2 e hmax.1,
    d, dimExactly_of_krull (irreducible_of_prime h.1) h.2.1, hmax⟩

/-- A minimal prime below the point ideal gives a maximal irreducible subset. -/
lemma point_on_component {V : Set (Points n)} (ha : algebraic V) {x : Points n}
    (hx : x ∈ V) : ∃ U, component V U ∧ x ∈ U := by
  let I := MvPolynomial.vanishingIdeal ℂ V
  let J := MvPolynomial.vanishingIdeal ℂ ({x} : Set (Points n))
  letI : J.IsPrime := by unfold J; infer_instance
  have hIJ : I ≤ J := MvPolynomial.vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr hx)
  obtain ⟨P, hP, hPJ⟩ := Ideal.exists_minimalPrimes_le hIJ
  letI : P.IsPrime := hP.1.1
  let U := MvPolynomial.zeroLocus ℂ P
  have hvan : MvPolynomial.vanishingIdeal ℂ U = P :=
    MvPolynomial.IsPrime.vanishingIdeal_zeroLocus _
  have hUV : U ⊆ V := by
    apply subset_of_ideal (algebraic_to_ideal ha)
    rw [hvan]
    exact hP.1.2
  refine ⟨U, ⟨irreducible_of_prime (prime_locus hP.1.1), hUV, ?_⟩, ?_⟩
  · intro W hW hUW hWV
    have hWP : MvPolynomial.vanishingIdeal ℂ W ≤ P := by
      rw [← hvan]
      exact MvPolynomial.vanishingIdeal_anti_mono hUW
    have hPW : P ≤ MvPolynomial.vanishingIdeal ℂ W :=
      hP.2 ⟨(irreducible_to_prime hW).2, MvPolynomial.vanishingIdeal_anti_mono hWV⟩ hWP
    exact Set.Subset.antisymm (fun z hz p hp => hPW hp z hz) hUW
  · exact fun p hp => hPJ hp x (Set.mem_singleton x)

lemma budget_of_components {V : Set (Points n)} {B : ℝ}
    (ha : algebraic V) (hd : dimAtMost V k) (hb : degreeAtMost V B) :
    ProjectiveVarietyBudget k ⌊B⌋₊ V := by
  obtain ⟨s, e, hs, he, hB⟩ := hb
  let part : Fin s.card → Set (Points n) := fun i => (s.equivFin.symm i).val
  have hmem (i) : part i ∈ s := (s.equivFin.symm i).property
  have hc (i) := (hs (part i)).mp (hmem i)
  choose d hdb using fun i => budget_of_degree (hc i).1 (he _ (hmem i))
  refine ⟨s.card, part, d, fun i => e (part i), ?_, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨U, hu, hxu⟩ := point_on_component ha hx
      exact Set.mem_iUnion.mpr ⟨s.equivFin ⟨U, (hs U).mpr hu⟩, by simpa [part] using hxu⟩
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact (hc i).2.1 hi
  · intro i
    refine ⟨?_, hdb i⟩
    have h := (actual_dimension_mono (hc i).2.1).trans (krull_le_of_dimAtMost ha hd)
    rw [(hdb i).2.1] at h
    exact_mod_cast h
  · apply Nat.le_floor
    rw [Nat.cast_sum]
    have hsum := Equiv.sum_comp s.equivFin.symm (fun U : ↥s => (e U.val : ℝ))
    change ∑ i : Fin s.card, (e (s.equivFin.symm i).val : ℝ) ≤ B
    rw [hsum, Finset.sum_coe_sort s (fun U => (e U : ℝ))]
    exact hB

/-- Maximal components must occur among the elements of any finite
irreducible cover. Use one representative per component and discard repetitions. -/
lemma components_of_budget {V : Set (Points n)} {b : ℕ}
    (h : ProjectiveVarietyBudget k b V) : degreeAtMost V (b : ℝ) := by
  obtain ⟨m, P, d, w, hcov, hp, hsum⟩ := h
  have hsub (i : Fin m) : P i ⊆ V := by rw [hcov]; exact Set.subset_iUnion P i
  have hoccurs (U) (hU : component V U) : ∃ i, P i = U := by
    have hi := irreducible_to_prime hU.1
    have hle : (Finset.univ.inf fun i => MvPolynomial.vanishingIdeal ℂ (P i)) ≤
        MvPolynomial.vanishingIdeal ℂ U := by
      intro f hf x hx
      have hxV := hU.2.1 hx
      rw [hcov] at hxV
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxV
      have hstep : (Finset.univ.inf fun j => MvPolynomial.vanishingIdeal ℂ (P j)) ≤
          MvPolynomial.vanishingIdeal ℂ (P i) := Finset.inf_le (Finset.mem_univ i)
      exact hstep hf x hxi
    obtain ⟨i, _, hle'⟩ := hi.2.inf_le'.mp hle
    have hpi := (hp i).2.1
    exact ⟨i, hU.2.2 _ (irreducible_of_prime hpi) (subset_of_ideal hpi.1 hle') (hsub i)⟩
  let s := (Finset.univ.image P).filter (component V)
  have hs (U) : U ∈ s ↔ component V U := by
    refine ⟨fun hU => (Finset.mem_filter.mp hU).2, fun hu => ?_⟩
    obtain ⟨i, hi⟩ := hoccurs _ hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩, hu⟩
  choose f hf using fun U : ↥s => hoccurs U.val ((hs _).mp U.property)
  have hfi : Function.Injective f := by
    intro U W heq
    apply Subtype.ext
    exact (hf U).symm.trans ((congrArg P heq).trans (hf W))
  choose e he hd using fun i => degree_of_budget (hp i).2
  let g := fun U => if hU : U ∈ s then e (f ⟨U, hU⟩) else 0
  refine ⟨s, g, hs, ?_, ?_⟩
  · intro U hU
    have hh := hd (f ⟨U, hU⟩)
    rw [hf] at hh
    simpa only [g, dif_pos hU] using hh
  · have hbound : ∑ U ∈ s, g U ≤ b := by
      rw [← Finset.sum_coe_sort s g]
      refine le_trans ?_ hsum
      apply Finset.sum_le_sum_of_injOn f hfi.injOn (Finset.subset_univ _)
      · intro U _
        simpa only [g, dif_pos U.property] using he (f U)
      · intros
        exact Nat.zero_le _
    exact_mod_cast hbound

lemma irreducible_budget {V : Set (Points n)} {B : ℝ} (hi : irreducible V)
    (hd : dimExactly V k) (hb : degreeAtMost V B) :
    ∃ b : ℕ, (b : ℝ) ≤ B ∧ ProjectiveIrredBudget k b V := by
  obtain ⟨s, e, hs, he, hB⟩ := hb
  have hV : V ∈ s := (hs _).mpr
    ⟨hi, Set.Subset.rfl, fun W _ hVW hWV => Set.Subset.antisymm hWV hVW⟩
  obtain ⟨d, h⟩ := budget_of_degree hi (he V hV)
  have heq : d = k := by
    have h' := h.2.1.symm.trans (dim_eq_krull hi.1 hd)
    exact_mod_cast h'
  subst d
  exact ⟨e V, (Finset.single_le_sum (f := fun U => (e U : ℝ))
    (fun _ _ => by positivity) hV).trans hB, h⟩

lemma instance_budget {V : Set (Points n)} {A : Finset (RealPoints n)} {B : ℝ}
    (h : instanceOfProblem k B V A) :
    1 ≤ ⌊B⌋₊ ∧ ProjectiveVarietyBudget k ⌊B⌋₊ V := by
  have hb := budget_of_components h.1 h.2.1 h.2.2.1
  refine ⟨?_, hb⟩
  obtain ⟨m, P, d, b, hcov, hP, hsum⟩ := hb
  obtain ⟨x, hx⟩ := Finset.card_pos.mp h.2.2.2.2.2
  have hmem : embed x ∈ V := h.2.2.2.2.1 x hx
  rw [hcov] at hmem
  obtain ⟨i, _⟩ := Set.mem_iUnion.mp hmem
  exact (hP i).2.2.2.1.trans ((Finset.single_le_sum (f := b)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hsum)

/-- Theorem 1.1. Polynomial dependence on degree with a power loss, and logarithmic
loss at fixed degree for dimensions at least three. -/
theorem theorem_1_1 (n k : ℕ) :
    (∀ ε : ℝ, 0 < ε → ∃ C L : ℝ, 0 < C ∧ 0 ≤ L ∧
      ∀ (B : ℝ) (V : Set (Points n)) (A : Finset (RealPoints n)),
        instanceOfProblem k B V A →
        energy A ≤ C * B ^ L * (A.card : ℝ) ^ (exponent k + ε)) ∧
    (3 ≤ k → ∀ B : ℝ, ∃ C L : ℝ, 0 < C ∧ 0 ≤ L ∧
      ∀ (V : Set (Points n)) (A : Finset (RealPoints n)),
        instanceOfProblem k B V A →
        energy A ≤ C * (A.card : ℝ) ^ (exponent k) *
          (Real.log (2 + (A.card : ℝ))) ^ L) := by
  constructor
  · intro ε hε
    obtain ⟨C, L, hC, hL, H⟩ := R163_V10_theorem_1_1_eps n k ε hε
    refine ⟨C, L, hC, hL, ?_⟩
    intro B V A h
    obtain ⟨hb, hV⟩ := instance_budget h
    have hB : 1 ≤ B := (Nat.one_le_floor_iff B).mp hb
    have hf : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le (zero_le_one.trans hB)
    have hu := H _ hb V hV h.2.2.2.1 A (fun _ hx => h.2.2.2.2.1 _ hx)
    exact hu.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hf hL) hC.le)
      (by positivity))
  · intro hk B
    by_cases hb : 1 ≤ ⌊B⌋₊
    · obtain ⟨C, L, hC, hL, H⟩ := R163_V10_theorem_1_1_log n k _ hk hb
      refine ⟨C, L, hC, hL, ?_⟩
      intro V A h
      exact H V (instance_budget h).2 h.2.2.2.1 A (fun _ hx => h.2.2.2.2.1 _ hx)
    · refine ⟨1, 0, zero_lt_one, le_rfl, ?_⟩
      intro V A h
      exact (hb (instance_budget h).1).elim

/-- Lemma 2.1. Every nonzero real translation cuts the dimension by at least one. -/
theorem lemma_2_1 (V : Set (Points n)) (B : ℝ) (hk : 0 < k)
    (hirr : irreducible V) (hdim : dimExactly V k) (hdeg : degreeAtMost V B)
    (hreal : (realLocus V).Nonempty) (hline : noLine V) (t : RealPoints n) (ht : t ≠ 0) :
    dimAtMost (translatedIntersection V t) (k - 1) ∧
      degreeAtMost (translatedIntersection V t) (B ^ 2) := by
  obtain ⟨b, hb, hV⟩ := irreducible_budget hirr hdim hdeg
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨hd, hcover⟩ := paper_R163_translation_intersection hV hreal hline ht
  constructor
  · rw [Nat.add_sub_cancel]
    intro hc
    have hle : ((j+1 : ℕ) : WithBot ℕ∞) ≤
        complexDimension (V ∩ translated V (realEmbed t)) := chain_le_krull hc
    have hbad := (add_le_add hle (le_refl (1 : WithBot ℕ∞))).trans hd
    have : (j+1) + 1 ≤ j+1 := by exact_mod_cast hbad
    omega
  · obtain ⟨s, e, hs, he, hsum⟩ := components_of_budget hcover
    refine ⟨s, e, hs, he, hsum.trans ?_⟩
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) hb 2


/-! ### Crossing for the specified projection

Only finitely many points of the cellular part need to retain their labels.
Their constraints define an open neighborhood of the supplied matrix.
The generic section condition and finite normalization can both be imposed
inside that neighborhood. No condition is imposed on the old wall points. -/

lemma section_gate_in_open {d : ℕ} {H : CoordRing (d*(n+1))} (hH : H ≠ 0)
    (W : Set (Fin d → RealCoords n)) (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ M ∈ W, ∃ y : RealCoords d,
      MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y))) H ≠ 0 := by
  let rows := fun w : RealCoords (d*(n+1)) =>
    fun (i : Fin d) (j : Fin n) => w (finProdFinEquiv (i,j.succ))
  have hrows : Continuous rows :=
    continuous_pi fun i => continuous_pi fun j => continuous_apply _
  have hne' : (rows ⁻¹' W).Nonempty := by
    obtain ⟨M, hM⟩ := hne
    let w : RealCoords (d*(n+1)) := fun u =>
      Fin.cons (α := fun _ => ℝ) 0 (M (finProdFinEquiv.symm u).1)
        (finProdFinEquiv.symm u).2
    have he : rows w = M := by
      funext i j
      change Fin.cons (α:=fun _=>ℝ) 0 (M (finProdFinEquiv.symm (finProdFinEquiv (i,j.succ))).1)
        (finProdFinEquiv.symm (finProdFinEquiv (i,j.succ))).2 = M i j
      rw [Equiv.symm_apply_apply]
      rfl
    exact ⟨w, show rows w ∈ W by rwa [he]⟩
  obtain ⟨w, hw, hwH⟩ : ∃ w ∈ rows ⁻¹' W, MvPolynomial.eval (realEmbed w) H ≠ 0 := by
    by_contra! h
    exact hH (complexPoly_zero_of_real_open H _ (hW.preimage hrows) hne' h)
  let y : RealCoords d := fun i => -w (finProdFinEquiv (i,0))
  refine ⟨rows w, hw, y, ?_⟩
  have he : sectionParameters (affineSectionParameters (rows w) (realEmbed y)) = realEmbed w := by
    funext u
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective u
    simp only [sectionParameters, Equiv.symm_apply_apply, affineSectionParameters]
    cases j using Fin.cases with
    | zero => simp [y, realEmbed]
    | succ j => rfl
  rwa [he]

set_option synthInstance.maxHeartbeats 200000

/-- The elimination argument of ActualProjectedIntersectionB2 with the
normalization chosen in a prescribed nonempty open matrix set. -/
lemma annihilator_in_open {n k B : ℕ} {V : Set (ComplexCoords n)}
    (hV : ProjectiveIrredBudget k B V) (hp : (realPart V).Nonempty)
    (hl : ¬ R163.ContainsRealLine (realPart V))
    (W : Set (Fin k → RealCoords n)) (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ M ∈ W, ∀ t : RealCoords n, t ≠ 0 →
      ∃ F : MvPolynomial (Fin k) ℝ, F ≠ 0 ∧ F.totalDegree ≤ B^2 ∧
        ∀ x ∈ realPart V ∩ {x | x-t ∈ realPart V},
          MvPolynomial.eval (realMatrixProjection M x) F = 0 := by
  obtain ⟨H,hH,hgen⟩ := hV.2.2.2
  obtain ⟨M0,hM0,y0,h0⟩ := section_gate_in_open hH W hW hne
  let U : Set (Fin k → RealCoords n) :=
    {M | MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y0))) H ≠ 0}
  obtain ⟨M,⟨hMW,hMU⟩,g,hgi,hgin,hM⟩ :=
    actual_normalization_dense n k hV.1 hV.2.1 (W ∩ U)
      (hW.inter (section_coeff_matrix_open H _)) ⟨M0,hM0,h0⟩
  let π := complexMatrixProjection M
  have hsurj : π '' V = univ := linearNormalization_surjective hV.1.1 g M hM hgin hgi
  refine ⟨M,hMW,?_⟩
  intro t ht
  obtain ⟨z,hz,hzV⟩:=translated_set_has_exterior hV.1.1 hp hl ht
  let T:=V∩π⁻¹'{π z}
  have hTf:T.Finite:=linearNormalization_finite_fibers g M hM hgin _
  obtain ⟨a,ha⟩:=exists_real_row_separating_finite hTf (fun h=>hzV h.1)
  let π':=complexMatrixProjection (Fin.cons a M)
  obtain ⟨p',hp',himage⟩:=integral_extension_image_hypersurface hV.1 hV.2.1 g M hM hgin a
  have hPd:p'.totalDegree≤B:=actual_projective_extra_image_degree H hgen M y0 hMU a hp' himage
  have hpx:MvPolynomial.eval (π' z) p'≠0:=by
    intro he
    have H':π' z∈π' '' V:=himage.symm ▸ (show π' z∈{u|MvPolynomial.eval u p'=0} from he)
    obtain ⟨u,hu,huz⟩:=H'
    have huT:u∈T:=⟨hu,by
      have H:=congrArg Fin.tail huz
      rw [extraProjection_tail,extraProjection_tail] at H
      exact H⟩
    exact ha u huT (congrFun huz 0).symm
  let q:=translatePoly (π' (realEmbed t)) p'
  have hq:Prime q:=translatePoly_prime _ hp'
  have hqd:q.totalDegree≤B:=(translatePoly_degree _ _).trans hPd
  have hqzero (w:ComplexCoords n) (hw:w∈translated V (realEmbed t)):MvPolynomial.eval (π' w) q=0:=by
    change w-realEmbed t∈V at hw
    dsimp [q]
    rw [translatePoly_eval,←map_sub]
    have H':π' (w-realEmbed t)∈π' '' V:=⟨_,hw,rfl⟩
    rw [himage] at H'
    exact H'
  have hnd:¬p'∣q:=by
    rintro ⟨r,hr⟩
    have hu:IsUnit r:=(hq.irreducible.isUnit_or_isUnit hr).resolve_left hp'.not_unit
    have hev:=hqzero z hz
    rw [hr,map_mul] at hev
    exact (hu.map (MvPolynomial.eval (π' z))).ne_zero ((mul_eq_zero.mp hev).resolve_left hpx)
  have hpfirst:0<(MvPolynomial.finSuccEquiv ℂ k p').natDegree:=by
    apply positive_first_degree_of_surjective_tail hp'.ne_zero
    intro y
    obtain ⟨x,hx,hxy⟩:(∃ x∈V,π x=y):=by
      have H:y∈π '' V:=by rw [hsurj];trivial
      exact H
    refine ⟨π' x 0,?_⟩
    have H:Fin.cons (π' x 0) y=π' x:=by
      rw [←hxy,←extraProjection_tail a M x,Fin.cons_self_tail]
    rw [H]
    change π' x∈{z|MvPolynomial.eval z p'=0}
    rw [←himage]
    exact ⟨x,hx,rfl⟩
  have hqfirst:0<(MvPolynomial.finSuccEquiv ℂ k q).natDegree:=by
    apply positive_first_degree_of_surjective_tail hq.ne_zero
    intro y
    have H:y-π (realEmbed t)∈π '' V:=by rw [hsurj];trivial
    obtain ⟨x,hx,hxy⟩:=H
    let w:=x+realEmbed t
    have hw:π w=y:=by simp [w,map_add,hxy]
    have hw' : w∈translated V (realEmbed t):=by change x+realEmbed t-realEmbed t∈V;simpa
    refine ⟨π' w 0,?_⟩
    have H':Fin.cons (π' w 0) y=π' w:=by rw [←hw,←extraProjection_tail a M w,Fin.cons_self_tail]
    rw [H']
    exact hqzero w hw'
  obtain ⟨R,hR,hRd,hRzero⟩:=actual_prime_intersection_projection_equation hp' hq hnd hpfirst hqfirst
  have hRd':R.totalDegree≤B^2:=
    hRd.trans (by rw [pow_two];exact Nat.mul_le_mul hPd hqd)
  have hRreal:∀ x∈realPart V∩{x|x-t∈realPart V},MvPolynomial.eval (realEmbed (realMatrixProjection M x)) R=0:=by
    intro x hx
    rw [←matrixProjection_real_compatible]
    change MvPolynomial.eval (π (realEmbed x)) R=0
    rw [←extraProjection_tail a M]
    apply hRzero
    · change π' (realEmbed x)∈{z|MvPolynomial.eval z p'=0}
      rw [←himage]
      exact ⟨_,hx.1,rfl⟩
    · apply hqzero
      change realEmbed x-realEmbed t∈V
      rw [←realEmbed_sub]
      exact hx.2
  by_cases hre:realCoeffPoly R≠0
  · refine ⟨realCoeffPoly R,hre,(realCoeffPoly_degree R).trans hRd',?_⟩
    intro x hx
    rw [realCoeffPoly_eval,hRreal x hx,Complex.zero_re]
  · have him:imagCoeffPoly R≠0:=by
      intro he
      apply hR
      apply complexPoly_eq_zero_of_real_eval
      intro x
      apply Complex.ext
      · rw [←realCoeffPoly_eval,not_ne_iff.mp hre,map_zero,Complex.zero_re]
      · rw [←imagCoeffPoly_eval,he,map_zero,Complex.zero_im]
    refine ⟨imagCoeffPoly R,him,(imagCoeffPoly_degree R).trans hRd',?_⟩
    intro x hx
    rw [imagCoeffPoly_eval,hRreal x hx,Complex.zero_im]

/-- In positive dimension line exclusion forces n ≥ 2, even in the
curve case. This is the only lower bound needed to absorb B² into Bⁿ. -/
lemma ambient_ge_two {b : ℕ} {V : Set (Points n)} (hk : 0 < k)
    (hV : ProjectiveIrredBudget k b V) (hl : noLine V) : 2 ≤ n := by
  have hkn := actual_irred_dimension_le_ambient hV.1 hV.2.1
  have hproper : V ⊂ (univ : Set (Points n)) := by
    refine ⟨subset_univ _, ?_⟩
    intro hall
    apply hl
    refine ⟨0, fun _ => 1, ?_, fun _ => hall (mem_univ _)⟩
    intro he
    have h0 : (1 : ℝ) = 0 := congrFun he (⟨0, by omega⟩ : Fin n)
    exact one_ne_zero h0
  have hu := affine_univ_budget n
  have h := proper_dimension_drop hu.1 hV.1.1 hproper
  rw [hV.2.1, hu.2.1] at h
  have h' : k+1 ≤ n := by exact_mod_cast h
  omega

/-- Sharp crossing with a normalization in any prescribed nonempty open
matrix set. The coefficient bound is uniform over all such neighborhoods. -/
lemma crossing_in_open {n k B : ℕ} {V : Set (ComplexCoords n)}
    (hV : ProjectiveIrredBudget k B V) (hp : (realPart V).Nonempty)
    (hl : ¬ R163.ContainsRealLine (realPart V)) (hk : 0 < k)
    (W : Set (Fin k → RealCoords n)) (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ M ∈ W, ∀ (D : ℕ) (q : MvPolynomial (Fin k) ℝ), 1 ≤ D → q.totalDegree ≤ D →
      ∀ t : RealCoords n, t ≠ 0 →
      let S := projectedCrossLabels
        ((realMatrixProjection M) '' (realPart V ∩ {x | x-t ∈ realPart V}))
        (polynomialComplement q) (realMatrixProjection M t)
      S.Finite ∧ S.ncard ≤ sharpCrossingConstant n * B^n * D^(k-1) := by
  obtain ⟨M,hMW,hann⟩ := annihilator_in_open hV hp hl W hW hne
  have hn := ambient_ge_two hk hV hl
  refine ⟨M,hMW,?_⟩
  intro D q hD hq t ht
  have hkn:k ≤ n:=actual_irred_dimension_le_ambient hV.1 hV.2.1
  have hB:1 ≤ B:=hV.2.2.1
  let π:=realMatrixProjection M
  let S:=projectedCrossLabels (π '' (realPart V∩{x|x-t∈realPart V})) (polynomialComplement q) (π t)
  by_cases hsmall:D ≤ B^2
  · let T:=projectedCrossLabels univ (polynomialComplement q) (π t)
    have hST:S⊆T:=image_mono (by intro z hz;exact ⟨⟨mem_univ _,hz.1.2⟩,hz.2⟩)
    obtain ⟨hTf,hTc⟩:=actual_all_cross_labels_bound q (π t)
    refine ⟨hTf.subset hST,(Set.ncard_le_ncard hST hTf).trans (hTc.trans ?_)⟩
    calc
      _ ≤ (5*D)^k:=Nat.pow_le_pow_left (by omega) _
      _=5^k*D*D^(k-1):=by
        obtain ⟨j,rfl⟩:∃ j:ℕ,k=j+1:=⟨k-1,by omega⟩
        rw [mul_pow,pow_succ (D:ℕ) j,Nat.add_sub_cancel]
        ring
      _ ≤ sharpCrossingConstant n*B^n*D^(k-1):=by
        have h5:5^k ≤ sharpCrossingConstant n:=(Nat.pow_le_pow_right (by decide) hkn).trans (Nat.le_add_right _ _)
        have hB2:D ≤ B^n:=hsmall.trans (Nat.pow_le_pow_right hB (by omega))
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h5 hB2)
  · obtain ⟨F,hFn,hFd,hF⟩:=hann t ht
    obtain ⟨j,rfl⟩:∃ j:ℕ,k=j+1:=⟨k-1,by omega⟩
    let T:=projectedCrossLabels {x|MvPolynomial.eval x F=0} (polynomialComplement q) (π t)
    have hST:S⊆T:=by
      apply image_mono
      intro x hx
      refine ⟨⟨?_,hx.1.2⟩,hx.2⟩
      obtain ⟨y,hy,rfl⟩:=hx.1.1
      exact hF y hy
    obtain ⟨hTf,hTc⟩:=actual_hypersurface_crossing_mixed F q hFn (π t) D hD (hFd.trans (by omega)) hq
    refine ⟨hTf.subset hST,(Set.ncard_le_ncard hST hTf).trans (hTc.trans ?_)⟩
    have hh:(j+1) ≤ n:=hkn
    have hB2:B^2 ≤ B^n:=Nat.pow_le_pow_right hB (by omega)
    have h8:8^j ≤ 8^n:=Nat.pow_le_pow_right (by decide) (by omega)
    calc
      _ ≤ (j+1)*(2*B^2)*(8*D)^j:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hFd))
      _=(2*(j+1)*8^j)*B^2*D^j:=by rw [mul_pow];ring
      _ ≤ sharpCrossingConstant n*B^n*D^j:=by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul _ hB2
        exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hh) h8).trans (Nat.le_add_left _ _)

/-- Stability only concerns the original cellular points. The family of
sets over which the energy sum is taken never changes. -/
lemma label_neighborhood (A : Finset (RealPoints n))
    (π : RealPoints n →ₗ[ℝ] RealPoints k) (q : MvPolynomial (Fin k) ℝ) :
    ∃ W : Set (Fin k → RealCoords n), IsOpen W ∧ W.Nonempty ∧
      ∀ M ∈ W, ∀ x ∈ cellular A π q,
        realMatrixProjection M x ∈ connectedComponentIn (offWall q) (π x) := by
  let T := fun x : RealPoints n =>
    {M : Fin k → RealCoords n | realMatrixProjection M x ∈ connectedComponentIn (offWall q) (π x)}
  have hopen (x) : IsOpen (T x) := by
    have hcont : Continuous (fun M : Fin k → RealCoords n => realMatrixProjection M x) := by
      apply continuous_pi
      intro i
      change Continuous (fun M : Fin k → RealCoords n => ∑ j : Fin n, M i j * x j)
      fun_prop
    have hu : IsOpen (offWall q) := polynomialComplement_open q
    exact (hu.connectedComponentIn (x := π x)).preimage hcont
  refine ⟨⋂ x ∈ cellular A π q, T x, isOpen_biInter_finset (fun x _ => hopen x),
    ⟨realLinearMatrix π, ?_⟩, ?_⟩
  · refine Set.mem_iInter₂.mpr (fun x hx => ?_)
    change realMatrixProjection (realLinearMatrix π) x ∈ connectedComponentIn (offWall q) (π x)
    rw [realLinearMatrix_projection_eq]
    exact mem_connectedComponentIn (Finset.mem_filter.mp hx).2
  · exact fun _ hM x hx => Set.mem_iInter₂.mp hM x hx

lemma cell_properties (A : Finset (RealPoints n))
    (π : RealPoints n →ₗ[ℝ] RealPoints k) (q : MvPolynomial (Fin k) ℝ)
    {U : Set (RealPoints k)} (hu : U ∈ labels A π q)
    {x : RealPoints n} (hx : x ∈ cell A π U) :
    x ∈ cellular A π q ∧ connectedComponentIn (offWall q) (π x) = U := by
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨ha, hmem⟩ := Finset.mem_filter.mp hx
  exact ⟨Finset.mem_filter.mpr ⟨ha, connectedComponentIn_subset _ _ hmem⟩,
    (connectedComponentIn_eq hmem).symm⟩

lemma cell_decomposition (A : Finset (RealPoints n))
    (π : RealPoints n →ₗ[ℝ] RealPoints k) (q : MvPolynomial (Fin k) ℝ) :
    (labels A π q).biUnion (cell A π) = cellular A π q ∧
    ((labels A π q) : Set (Set (RealPoints k))).PairwiseDisjoint (cell A π) := by
  constructor
  · ext x
    constructor
    · intro hx
      obtain ⟨U, hu, hxU⟩ := Finset.mem_biUnion.mp hx
      exact (cell_properties A π q hu hxU).1
    · intro hx
      obtain ⟨ha, hπ⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_biUnion.mpr ⟨connectedComponentIn (offWall q) (π x),
        Finset.mem_image.mpr ⟨x, hx, rfl⟩, Finset.mem_filter.mpr ⟨ha, mem_connectedComponentIn hπ⟩⟩
  · intro U hu W hw hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hy
    exact hne ((cell_properties A π q hu hx).2.symm.trans (cell_properties A π q hw hy).2)

/-- Section 3 and Proposition 3.2. Polynomial partitioning of the projected set
and the crossing estimate for each such partition, with constants depending only on n. -/
theorem proposition_3_2 (n : ℕ) :
    ∃ Cpart C : ℝ, 0 < Cpart ∧ 0 < C ∧
    ∀ (k : ℕ) (B : ℝ) (D : ℕ) (V : Set (Points n))
      (A : Finset (RealPoints n)) (π : RealPoints n →ₗ[ℝ] RealPoints k),
      0 < k → 1 ≤ B → 4 * B ≤ D → irreducible V → dimExactly V k →
      degreeAtMost V B → noLine V → (realLocus V).Nonempty →
      (∀ x ∈ A, x ∈ realLocus V) → goodProjection V B π →
      (∃ q : MvPolynomial (Fin k) ℝ, partition (A.image π) q D Cpart) ∧
      ∀ q : MvPolynomial (Fin k) ℝ, partition (A.image π) q D Cpart →
        let K := C * B ^ n * (D : ℝ) ^ (k - 1)
        energy (cellular A π q) ≤ (1 + K) * (A.card : ℝ) ^ 2 +
          K ^ 2 * ∑ U ∈ labels A π q, energy (cell A π U) := by
  have hC : 0 < (sharpCrossingConstant n : ℝ) := by
    unfold sharpCrossingConstant
    positivity
  refine ⟨partitionConstant n, sharpCrossingConstant n, partitionConstant_pos n, hC, ?_⟩
  intro k B D V A π hk hB hD hi hd hdeg hl hp hA _hπ
  have hD' : 1 ≤ D := by
    have : (1 : ℝ) ≤ (D : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨b, hb, hV⟩ := irreducible_budget hi hd hdeg
  constructor
  · -- The finite-set partition theorem also covers k = 1.
    have hkn := actual_irred_dimension_le_ambient hV.1 hV.2.1
    obtain ⟨q, hq, hqd, hbal⟩ := actual_polynomial_partition_from_bisectors
      (actual_polynomial_bisector_of_odd_zero finiteOddZero_proved) hk hD' (A.image π)
    refine ⟨q, hq, hqd, fun z hz => (hbal z hz).trans ?_⟩
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (partitionConstant_mono_dim hkn) (by positivity))
      (by positivity)
  intro q hq
  dsimp only
  obtain ⟨W, hW, hne, hlabels⟩ := label_neighborhood A π q
  obtain ⟨M, hMW, hcross⟩ := crossing_in_open hV hp hl hk W hW hne
  obtain ⟨hY, hdisj⟩ := cell_decomposition A π q
  let K₀ := sharpCrossingConstant n * b^n * D^(k-1)
  let K := (sharpCrossingConstant n : ℝ) * B^n * (D : ℝ)^(k-1)
  have hcell : ∀ U ∈ labels A π q, ∀ x ∈ cell A π U, x ∈ realPart V ∧
      realMatrixProjection M x ∈ polynomialComplement q ∧
      connectedComponentIn (polynomialComplement q) (realMatrixProjection M x) = U := by
    intro U hu x hx
    obtain ⟨hy, he⟩ := cell_properties A π q hu hx
    have hm := hlabels M hMW x hy
    exact ⟨hA x (Finset.mem_filter.mp hx).1, connectedComponentIn_subset _ _ hm,
      (connectedComponentIn_eq hm).symm.trans he⟩
  have hbound := actual_labelled_partition_cross_energy (V := V) (realMatrixProjection M)
    (polynomialComplement q) (labels A π q) (cell A π) id Function.injective_id.injOn
    hdisj hcell K₀ (hcross D q hD' hq.2.1)
  rw [hY] at hbound
  have hK : (K₀ : ℝ) ≤ K := by
    dsimp only [K₀, K]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) hC.le) (by positivity)
  have hcard : ((cellular A π q).card : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card (show cellular A π q ⊆ A from Finset.filter_subset _ _))
  have hK0 : 0 ≤ (K₀ : ℝ) := by positivity
  have hsum : 0 ≤ ∑ U ∈ labels A π q, energy (cell A π U) :=
    Finset.sum_nonneg (fun _ _ => by unfold energy; positivity)
  refine hbound.trans (add_le_add ?_ ?_)
  · exact mul_le_mul (add_le_add le_rfl hK) (pow_le_pow_left₀ (by positivity) hcard 2)
      (sq_nonneg _) (add_nonneg zero_le_one (hK0.trans hK))
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK0 hK 2) hsum

end PalomarR163
