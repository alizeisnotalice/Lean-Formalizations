module

public import R163.Geometry
public import R163.Induction
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal

/-! ## R163.ActualAlgebraic -/

@[expose] public section

/-! Actual algebraic geometry for R163. Polynomial restrictions are made in
the true complex coordinate ring; no modeled incidence count is used here. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators

abbrev RealCoords (n : ℕ) := Fin n → ℝ
abbrev ComplexCoords (n : ℕ) := Fin n → ℂ
abbrev CoordRing (n : ℕ) := MvPolynomial (Fin n) ℂ

/-- Specialization of the Nullstellensatz API to the complex ground field.
The evaluation on an algebra over itself is the ordinary ring evaluation. -/
lemma mem_complex_point_ideal {n : ℕ} (x : ComplexCoords n) (p : CoordRing n) :
    p ∈ MvPolynomial.vanishingIdeal ℂ {x} ↔ MvPolynomial.eval x p = 0 :=
  MvPolynomial.mem_vanishingIdeal_singleton_iff (k := ℂ) x p

lemma complex_zeroLocus_span {n : ℕ} (S : Set (CoordRing n)) :
    MvPolynomial.zeroLocus ℂ (Ideal.span S) =
      {x : ComplexCoords n | ∀ p ∈ S, MvPolynomial.eval x p = 0} :=
  MvPolynomial.zeroLocus_span (K := ℂ) S

def realEmbed {n : ℕ} (x : RealCoords n) : ComplexCoords n :=
  fun i => (x i : ℂ)

def realPart {n : ℕ} (V : Set (ComplexCoords n)) : Set (RealCoords n) :=
  realEmbed ⁻¹' V

def IsAlgebraic {n : ℕ} (V : Set (ComplexCoords n)) : Prop :=
  V = MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ V)

def IsIrreducibleAlgebraic {n : ℕ} (V : Set (ComplexCoords n)) : Prop :=
  IsAlgebraic V ∧ (MvPolynomial.vanishingIdeal ℂ V).IsPrime

noncomputable def complexDimension {n : ℕ} (V : Set (ComplexCoords n)) : WithBot ℕ∞ :=
  ringKrullDim (CoordRing n ⧸ MvPolynomial.vanishingIdeal ℂ V)

/-- Genuine coordinate-ring evaluation along an affine complex line. -/
noncomputable def linePoly {n : ℕ} (p v : ComplexCoords n) (f : CoordRing n) :
    Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (p i) + Polynomial.X * Polynomial.C (v i)) f

lemma linePoly_eval {n : ℕ} (p v : ComplexCoords n) (f : CoordRing n) (z : ℂ) :
    (linePoly p v f).eval z = MvPolynomial.eval (p + z • v) f := by
  unfold linePoly
  change Polynomial.evalRingHom z (eval₂Hom Polynomial.C _ f) = _
  rw [MvPolynomial.map_eval₂Hom]
  have hC : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id ℂ := by
    ext c
    simp
  rw [hC]
  congr 1
  ext i <;> simp [MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- A polynomial vanishing on all integral forward parameters vanishes on the
entire complex line. -/
lemma linePoly_zero_of_nat {n : ℕ} (p v : ComplexCoords n) (f : CoordRing n)
    (h : ∀ m : ℕ, MvPolynomial.eval (p + (m:ℂ) • v) f = 0) :
    linePoly p v f = 0 := by
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun m : Fin ((linePoly p v f).natDegree+1) => (m.val:ℂ))
  · intro a b hab
    apply Fin.ext
    change (a.val:ℂ)=(b.val:ℂ) at hab
    exact_mod_cast hab
  · intro m
    rw [linePoly_eval]
    exact h m.val
  · simp

def translated {n : ℕ} (V : Set (ComplexCoords n)) (t : ComplexCoords n) :
    Set (ComplexCoords n) := {z | z-t∈V}

/-- Translation by a fixed complex vector is induced by affine substitution. -/
noncomputable def translatePoly {n : ℕ} (t : ComplexCoords n) (f : CoordRing n) : CoordRing n :=
  eval₂Hom MvPolynomial.C (fun i => X i - MvPolynomial.C (t i)) f

lemma translatePoly_eval {n : ℕ} (t x : ComplexCoords n) (f : CoordRing n) :
    MvPolynomial.eval x (translatePoly t f) = MvPolynomial.eval (x-t) f := by
  unfold translatePoly
  rw [MvPolynomial.map_eval₂Hom]
  have hC : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id ℂ := by
    ext c
    simp
  rw [hC]
  congr 1
  ext i <;> simp [MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X, Pi.sub_apply]

lemma translated_algebraic {n : ℕ} {V : Set (ComplexCoords n)} (hV : IsAlgebraic V)
    (t : ComplexCoords n) : IsAlgebraic (translated V t) := by
  unfold IsAlgebraic
  apply le_antisymm (MvPolynomial.zeroLocus_vanishingIdeal_le (k := ℂ) (K := ℂ) _)
  intro x hx
  change x-t ∈ V
  rw [hV]
  intro f hf
  have hp : translatePoly t f ∈ MvPolynomial.vanishingIdeal ℂ (translated V t) := by
    intro y hy
    change MvPolynomial.eval y (translatePoly t f) = 0
    rw [translatePoly_eval]
    exact hf (y-t) hy
  change MvPolynomial.eval (x - t) f = 0
  rw [← translatePoly_eval]
  exact hx _ hp

lemma inter_algebraic {n : ℕ} {V W : Set (ComplexCoords n)}
    (hV : IsAlgebraic V) (hW : IsAlgebraic W) : IsAlgebraic (V∩W) := by
  unfold IsAlgebraic
  apply le_antisymm (MvPolynomial.zeroLocus_vanishingIdeal_le (k := ℂ) (K := ℂ) _)
  intro x hx
  constructor
  · rw [hV]
    exact fun p hp => hx p (MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) inter_subset_left hp)
  · rw [hW]
    exact fun p hp => hx p (MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) inter_subset_right hp)

/-- One-sided translation invariance already forces a line through any real
point. This avoids relying on an unproved geometric dimension theorem. -/
theorem real_line_of_translation_subset {n : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsAlgebraic V) (hp : (realPart V).Nonempty) {t : RealCoords n} (ht : t≠0)
    (hsub : V ⊆ translated V (realEmbed t)) :
    ContainsRealLine (realPart V) := by
  obtain ⟨p,hp⟩ := hp
  let v := -t
  have hv : v≠0 := by
    simpa [v] using ht
  refine ⟨p,v,hv,?_⟩
  have hstep : ∀ z ∈ V, z + realEmbed v ∈ V := by
    intro z hz
    have hh := hsub hz
    change z-realEmbed t ∈ V at hh
    convert hh using 1
    ext i
    simp [realEmbed,v,sub_eq_add_neg]
  have hnat : ∀ m : ℕ, realEmbed p + (m:ℂ) • realEmbed v ∈ V := by
    intro m
    induction m with
    | zero => simpa using (show realEmbed p ∈ V from hp)
    | succ m ih =>
      convert hstep _ ih using 1
      ext i
      simp [Nat.cast_succ,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul]
      ring
  intro r
  change realEmbed (p+r • v) ∈ V
  rw [hV]
  intro f hf
  have hlo : linePoly (realEmbed p) (realEmbed v) f = 0 :=
    linePoly_zero_of_nat _ _ f (fun m => hf _ (hnat m))
  have he := congrArg (Polynomial.eval (r:ℂ)) hlo
  rw [linePoly_eval, Polynomial.eval_zero] at he
  change MvPolynomial.eval (realEmbed (p + r • v)) f = 0
  convert he using 1
  congr 1
  ext i <;> simp [MvPolynomial.eval_X,realEmbed,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

/-- Exact properness of the complex intersection for every nonzero real shift
on any algebraic set with a nonempty line-free real locus. -/
theorem translated_inter_proper {n : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsAlgebraic V) (hp : (realPart V).Nonempty)
    (hline : ¬ ContainsRealLine (realPart V)) {t : RealCoords n} (ht : t≠0) :
    V ∩ translated V (realEmbed t) ⊂ V := by
  refine ⟨inter_subset_left,?_⟩
  intro hsub
  exact hline (real_line_of_translation_subset hV hp ht (hsub.trans inter_subset_right))

/-- The genuine coordinate-ring dimension drops by at least one under a
proper closed subvariety of an irreducible complex affine variety. -/
theorem proper_dimension_drop {n : ℕ} {V W : Set (ComplexCoords n)}
    (hV : IsIrreducibleAlgebraic V) (hW : IsAlgebraic W) (hsub : W ⊂ V) :
    complexDimension W + 1 ≤ complexDimension V := by
  let I := MvPolynomial.vanishingIdeal ℂ V
  let J := MvPolynomial.vanishingIdeal ℂ W
  have hIJ : I ≤ J := MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) hsub.1
  have hnot : ¬ J ≤ I := by
    intro hJI
    have hh := le_antisymm hIJ hJI
    have heq : V=W := by
      rw [show V=MvPolynomial.zeroLocus ℂ I from hV.1,show W=MvPolynomial.zeroLocus ℂ J from hW,hh]
    exact hsub.2 heq.subset
  obtain ⟨p,hpJ,hpI⟩ := Set.not_subset.mp hnot
  letI : I.IsPrime := hV.2
  letI : IsDomain (CoordRing n ⧸ I) := Ideal.Quotient.isDomain I
  let q : (CoordRing n ⧸ I) →+* (CoordRing n ⧸ J) := Ideal.Quotient.factor hIJ
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk I a,rfl⟩
  have hpn : Ideal.Quotient.mk I p ≠ 0 := fun h => hpI (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hpq : q (Ideal.Quotient.mk I p)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hpJ
  exact ringKrullDim_succ_le_of_surjective q hq (mem_nonZeroDivisors_of_ne_zero hpn) hpq

/-- Actual dimension statement from the first argument of Section 2,
formulated without arithmetic on a bounded dimension approximation. -/
theorem translated_inter_dimension_drop {n : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsIrreducibleAlgebraic V) (hp : (realPart V).Nonempty)
    (hline : ¬ ContainsRealLine (realPart V)) {t : RealCoords n} (ht : t≠0) :
    complexDimension (V ∩ translated V (realEmbed t)) + 1 ≤ complexDimension V :=
  proper_dimension_drop hV (inter_algebraic hV.1 (translated_algebraic hV.1 _))
    (translated_inter_proper hV.1 hp hline ht)

end R163.Actual

end

/-! ## R163.ActualDegree -/

@[expose] public section

namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators

lemma pointIdeal_injective {n : ℕ} :
    Function.Injective (fun x : ComplexCoords n => MvPolynomial.vanishingIdeal ℂ {x}) := by
  intro x y h
  funext i
  have hx : X i - C (x i) ∈ MvPolynomial.vanishingIdeal ℂ {x} := by
    rw [mem_complex_point_ideal]
    simp
  change MvPolynomial.vanishingIdeal ℂ {x}=MvPolynomial.vanishingIdeal ℂ {y} at h
  rw [h,mem_complex_point_ideal] at hx
  simp at hx
  exact (sub_eq_zero.mp hx).symm

/-- A finite-dimensional affine algebraic locus of Krull dimension zero has
finitely many actual complex points. Proof uses finitely many minimal prime
ideals of the Noetherian coordinate ring, rather than assuming a finite model. -/
theorem actual_zero_dim_finite {n : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsAlgebraic V) (hd : complexDimension V≤0) : V.Finite := by
  let I := MvPolynomial.vanishingIdeal ℂ V
  let R := CoordRing n ⧸ I
  letI : Ring.KrullDimLE 0 R := by
    rw [Ring.KrullDimLE,Order.krullDimLE_iff,Nat.cast_zero]
    exact hd
  have hfinite := Ideal.finite_minimalPrimes_of_isNoetherianRing (CoordRing n) I
  refine Set.Finite.of_finite_image (f:=fun x : ComplexCoords n => MvPolynomial.vanishingIdeal ℂ {x})
    (hfinite.subset ?_) pointIdeal_injective.injOn
  rintro M ⟨x,hx,rfl⟩
  let J := MvPolynomial.vanishingIdeal ℂ {x}
  have hIJ : I≤J := MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) (singleton_subset_iff.mpr hx)
  let f := Ideal.Quotient.mk I
  have hprime : (J.map f).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
    rw [Ideal.mk_ker]
    exact hIJ)
  rw [Ideal.minimalPrimes_eq_comap]
  refine ⟨J.map f,?_,?_⟩
  · exact Ring.KrullDimLE.mem_minimalPrimes_iff.mpr ⟨hprime,bot_le⟩
  · rw [Ideal.comap_map_of_surjective f Ideal.Quotient.mk_surjective,←RingHom.ker_eq_comap_bot,
      show RingHom.ker f=I from Ideal.mk_ker]
    exact sup_eq_left.mpr hIJ

/-- Geometric degree bounded in the actual affine-section cardinality
formulation: upper bound on all finite intersections with affine fibers
of a linear map to the coordinate-dimensional target.  Equivalence to
projective degree, via generic transverse sections and Bezout, is an
additional algebraic-geometry theorem, not proved by this definition. -/
def AffineDegreeLE {n : ℕ} (V : Set (ComplexCoords n)) (d B : ℕ) : Prop :=
  ∀ (L : ComplexCoords n →ₗ[ℂ] ComplexCoords d) (z : ComplexCoords d),
    (V ∩ L ⁻¹' {z}).Finite → (V ∩ L ⁻¹' {z}).ncard≤B

lemma actual_zero_dim_card {n : ℕ} {V : Set (ComplexCoords n)} (B : ℕ)
    (hV : IsAlgebraic V) (hd : complexDimension V≤0) (hB : AffineDegreeLE V 0 B) :
    V.ncard≤B := by
  have hf := actual_zero_dim_finite hV hd
  let L : ComplexCoords n →ₗ[ℂ] ComplexCoords 0 := 0
  have he : V∩L ⁻¹' {0}=V := by
    ext x
    simp [L]
  have h := hB L 0 (he.symm ▸ hf)
  rwa [he] at h

/-- Actual irreducible closed complex loci with a finite dimension number
and geometric affine-section degree budget. -/
def IrredBudget {n : ℕ} (k B : ℕ) (V : Set (ComplexCoords n)) : Prop :=
  IsIrreducibleAlgebraic V ∧ complexDimension V = (k:WithBot ℕ∞) ∧
    1≤B ∧ AffineDegreeLE V k B

/-- Actual finite irreducible algebraic cover, recording dimension bounds
and the sum of affine-section degrees, rather than treating a variety as
an unspecified predicate on a group. -/
def VarietyBudget {n : ℕ} (k B : ℕ) (V : Set (ComplexCoords n)) : Prop :=
  ∃ (m : ℕ) (part : Fin m → Set (ComplexCoords n)) (d b : Fin m → ℕ),
    V=(⋃ i,part i) ∧ (∀ i,d i≤k ∧ IrredBudget (d i) (b i) (part i)) ∧ ∑ i,b i≤B

lemma irred_to_variety {n k B : ℕ} {V : Set (ComplexCoords n)} (h : IrredBudget k B V) :
    VarietyBudget k B V := by
  refine ⟨1,fun _=>V,fun _=>k,fun _=>B,?_,fun i=>⟨le_rfl,h⟩,?_⟩
  · rw [Set.iUnion_const]
  · simp

lemma irredBudget_degree_mono {n k B B' : ℕ} {V : Set (ComplexCoords n)}
    (h : IrredBudget k B V) (hB : B≤B') : IrredBudget k B' V :=
  ⟨h.1,h.2.1,h.2.2.1.trans hB,fun L z hf=>(h.2.2.2 L z hf).trans hB⟩

lemma varietyBudget_dim_mono {n k k' B : ℕ} {V : Set (ComplexCoords n)}
    (h : VarietyBudget k B V) (hk : k≤k') : VarietyBudget k' B V := by
  obtain ⟨m,p,d,b,hV,hp,hB⟩ := h
  exact ⟨m,p,d,b,hV,fun i=>⟨(hp i).1.trans hk,(hp i).2⟩,hB⟩

end R163.Actual

namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
attribute [local instance] Classical.propDecidable

lemma dim_le_zero_of_add_one_le_one {a : WithBot ℕ∞} (h : a+1≤1) : a≤0 := by
  induction a using WithBot.recBotCoe with
  | bot => simp
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      have hh : (⊤:ℕ∞)+1≤1 := by exact_mod_cast h
      simp at hh
    | coe a =>
      have hh : a+1≤1 := by exact_mod_cast h
      have ha : a=0 := by omega
      simp [ha]

/-- Actual zero-dimensional intersection for irreducible curves, independent
of the numerical degree bound on that intersection. -/
theorem curve_intersection_finite {n : ℕ} {V : Set (ComplexCoords n)} (B : ℕ)
    (hV : IrredBudget 1 B V) (hp : (realPart V).Nonempty)
    (hline : ¬ ContainsRealLine (realPart V)) {t : RealCoords n} (ht : t≠0) :
    (V∩translated V (realEmbed t)).Finite := by
  apply actual_zero_dim_finite (inter_algebraic hV.1.1 (translated_algebraic hV.1.1 _))
  apply dim_le_zero_of_add_one_le_one
  have h := translated_inter_dimension_drop hV.1 hp hline ht
  simpa [hV.2.1] using h

/-- Actual irreducible component subsets carry the line exclusion property. -/
lemma lineFree_of_subset {n : ℕ} {V W : Set (ComplexCoords n)}
    (h : W⊆V) (hV : ¬ ContainsRealLine (realPart V)) :
    ¬ ContainsRealLine (realPart W) := by
  rintro ⟨p,v,hv,hl⟩
  exact hV ⟨p,v,hv,fun t => h (hl t)⟩

lemma card_le_complex_ncard {n : ℕ} {V : Set (ComplexCoords n)}
    (A : Finset (RealCoords n)) (hA : (A:Set (RealCoords n))⊆realPart V)
    (hfin : V.Finite) : A.card≤V.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card V hfin]
  apply Finset.card_le_card_of_injOn realEmbed
  · intro x hx
    exact hfin.mem_toFinset.mpr (hA hx)
  · intro x _ y _ hxy
    funext i
    have hi := congrFun hxy i
    change (x i:ℂ)=(y i:ℂ) at hi
    exact_mod_cast hi

def RealVarietyBudget (n k B : ℕ) (S : Set (RealCoords n)) : Prop :=
  ∃ V : Set (ComplexCoords n), VarietyBudget k B V ∧ S=realPart V ∧ ¬ContainsRealLine S

def RealIrredBudget (n k B : ℕ) (S : Set (RealCoords n)) : Prop :=
  ∃ V : Set (ComplexCoords n), IrredBudget k B V ∧ S=realPart V ∧ ¬ContainsRealLine S

lemma realVariety_mono_dim {n k k' B : ℕ} {S : Set (RealCoords n)}
    (hk : k≤k') (h : RealVarietyBudget n k B S) : RealVarietyBudget n k' B S := by
  obtain ⟨V,hV,hS,hl⟩ := h
  exact ⟨V,varietyBudget_dim_mono hV hk,hS,hl⟩

/-- Exact finite input component decomposition by the actual irreducible
cover. It may overlap on boundaries (the energy union estimate is designed
for this), so no extra disjointness assumption is needed. -/
lemma realVariety_decompose {n k B : ℕ} {S : Set (RealCoords n)}
    (hS : RealVarietyBudget n k B S) (A : Finset (RealCoords n))
    (hA : (A:Set (RealCoords n))⊆S) :
    ∃ (m : ℕ) (d b : Fin m → ℕ) (V : Fin m → Set (ComplexCoords n))
      (part : Fin m → Finset (RealCoords n)),
      m≤B ∧ (∑ i,b i)≤B ∧
      A=Finset.univ.biUnion part ∧
      (∀ i,part i⊆A ∧ (part i:Set (RealCoords n))⊆realPart (V i)) ∧
      (∀ i,d i≤k ∧ IrredBudget (d i) (b i) (V i) ∧ ¬ContainsRealLine (realPart (V i))) := by
  obtain ⟨V,hV,hS,hl⟩ := hS
  obtain ⟨m,p,d,b,hVp,hp,hB⟩ := hV
  let part : Fin m → Finset (RealCoords n) := fun i=>A.filter (fun x=>x∈realPart (p i))
  have hbi : ∀ i,1≤b i := fun i=>(hp i).2.2.2.1
  have hm : m≤B := by
    calc
      m = ∑ _i : Fin m,1 := by simp
      _ ≤ ∑ i,b i := Finset.sum_le_sum (fun i _=>hbi i)
      _ ≤ B := hB
  have hpc : ∀ i,p i⊆V := fun i=> by rw [hVp]; exact subset_iUnion p i
  refine ⟨m,d,b,p,part,hm,hB,?_,fun i=>⟨Finset.filter_subset _ _,fun x hx=>(Finset.mem_filter.mp hx).2⟩,
    fun i=>⟨(hp i).1,(hp i).2,lineFree_of_subset (hpc i) (hS ▸ hl)⟩⟩
  ext x
  constructor
  · intro hx
    have hxV : realEmbed x∈V := by
      have hh := hA hx
      rw [hS] at hh
      exact hh
    rw [hVp,mem_iUnion] at hxV
    obtain ⟨i,hi⟩ := hxV
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,hi⟩⟩
  · intro hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hi).1

theorem realVariety_dim_zero_bound {n B : ℕ} {S : Set (RealCoords n)}
    (hS : RealVarietyBudget n 0 B S) (A : Finset (RealCoords n))
    (hA : (A:Set (RealCoords n))⊆S) : A.card≤B := by
  obtain ⟨m,d,b,V,part,hm,hB,hAp,hpart,hVp⟩ := realVariety_decompose hS A hA
  have hd : ∀ i,d i=0 := fun i=>Nat.eq_zero_of_le_zero (hVp i).1
  have hp : ∀ i, (part i).card≤b i := by
    intro i
    have hv := (hVp i).2.1
    rw [hd i] at hv
    have hdim : complexDimension (V i)≤0 := hv.2.1.le
    exact (card_le_complex_ncard _ (hpart i).2 (actual_zero_dim_finite hv.1.1 hdim)).trans
      (actual_zero_dim_card _ hv.1.1 hdim hv.2.2.2)
  rw [hAp]
  exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun i _=>hp i)).trans hB)

end R163.Actual

end

/-! ## R163.ActualEquations -/

@[expose] public section

/-! Actual bounded-degree real defining equations from complex equations. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators

noncomputable def realCoeffPoly {n : ℕ} (P : CoordRing n) :
    MvPolynomial (Fin n) ℝ := ∑ m ∈ P.support, monomial m (P.coeff m).re

noncomputable def imagCoeffPoly {n : ℕ} (P : CoordRing n) :
    MvPolynomial (Fin n) ℝ := ∑ m ∈ P.support, monomial m (P.coeff m).im

lemma realCoeffPoly_degree {n : ℕ} (P : CoordRing n) :
    (realCoeffPoly P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_finsetSum_le
  intro m hm
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hm)

lemma imagCoeffPoly_degree {n : ℕ} (P : CoordRing n) :
    (imagCoeffPoly P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_finsetSum_le
  intro m hm
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hm)

lemma realCoeffPoly_eval {n : ℕ} (P : CoordRing n) (x : RealCoords n) :
    MvPolynomial.eval x (realCoeffPoly P) = ((MvPolynomial.eval (realEmbed x)) P).re := by
  rw [realCoeffPoly,map_sum,MvPolynomial.eval_eq']
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [MvPolynomial.eval_monomial]
  simp only [realEmbed]
  have hprod : (∏ i : Fin n, (x i:ℂ) ^ m i) = ((∏ i : Fin n, x i ^ m i : ℝ):ℂ) := by
    push_cast
    rfl
  have hre := congrArg Complex.re hprod
  have him := congrArg Complex.im hprod
  simp only [Complex.ofReal_re] at hre
  simp only [Complex.ofReal_im] at him
  rw [Complex.mul_re,hre,him]
  simp [Finsupp.prod_pow]

lemma imagCoeffPoly_eval {n : ℕ} (P : CoordRing n) (x : RealCoords n) :
    MvPolynomial.eval x (imagCoeffPoly P) = ((MvPolynomial.eval (realEmbed x)) P).im := by
  rw [imagCoeffPoly,map_sum,MvPolynomial.eval_eq']
  rw [Complex.im_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [MvPolynomial.eval_monomial]
  simp only [realEmbed]
  have hprod : (∏ i : Fin n, (x i:ℂ) ^ m i) = ((∏ i : Fin n, x i ^ m i : ℝ):ℂ) := by
    push_cast
    rfl
  have hre := congrArg Complex.re hprod
  have him := congrArg Complex.im hprod
  simp only [Complex.ofReal_re] at hre
  simp only [Complex.ofReal_im] at him
  rw [Complex.mul_im,hre,him]
  simp [Finsupp.prod_pow]

/-- True real polynomial of degree ≤2B representing the common real zeros
of any finite complex equation list of degree ≤B. -/
noncomputable def sumSquaresEquation {n m : ℕ} (P : Fin m → CoordRing n) :
    MvPolynomial (Fin n) ℝ :=
  ∑ j, ((realCoeffPoly (P j))^2 + (imagCoeffPoly (P j))^2)

theorem sumSquaresEquation_degree {n m : ℕ} (P : Fin m → CoordRing n) {B : ℕ}
    (hB : ∀ j, (P j).totalDegree≤B) :
    (sumSquaresEquation P).totalDegree≤2*B := by
  unfold sumSquaresEquation
  apply totalDegree_finsetSum_le
  intro j hj
  apply (totalDegree_add _ _).trans
  apply max_le
  · rw [pow_two]
    exact (totalDegree_mul _ _).trans (by
      have h := (realCoeffPoly_degree (P j)).trans (hB j)
      omega)
  · rw [pow_two]
    exact (totalDegree_mul _ _).trans (by
      have h := (imagCoeffPoly_degree (P j)).trans (hB j)
      omega)

theorem sumSquaresEquation_zero_iff {n m : ℕ} (P : Fin m → CoordRing n) (x : RealCoords n) :
    MvPolynomial.eval x (sumSquaresEquation P) = 0 ↔
      ∀ j, MvPolynomial.eval (realEmbed x) (P j)=0 := by
  simp only [sumSquaresEquation, map_sum, map_add, map_pow, realCoeffPoly_eval, imagCoeffPoly_eval]
  constructor
  · intro h j
    have hnonneg : ∀ i : Fin m, i ∈ Finset.univ →
      0≤((MvPolynomial.eval (realEmbed x)) (P i)).re^2+((MvPolynomial.eval (realEmbed x)) (P i)).im^2 :=
      fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h j (Finset.mem_univ _)
    apply Complex.ext
    · simp only [Complex.zero_re]
      have h1 : (((MvPolynomial.eval (realEmbed x)) (P j)).re)^2=0 := by
        nlinarith [sq_nonneg ((MvPolynomial.eval (realEmbed x)) (P j)).im]
      exact sq_eq_zero_iff.mp h1
    · simp only [Complex.zero_im]
      have h1 : (((MvPolynomial.eval (realEmbed x)) (P j)).im)^2=0 := by
        nlinarith [sq_nonneg ((MvPolynomial.eval (realEmbed x)) (P j)).re]
      exact sq_eq_zero_iff.mp h1
  · intro h
    simp [h]

/-- Affine translation of a coordinate-ring polynomial does not increase
total degree. -/
theorem translatePoly_degree {n : ℕ} (t : ComplexCoords n) (P : CoordRing n) :
    (translatePoly t P).totalDegree≤P.totalDegree := by
  unfold translatePoly
  rw [MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_eq']
  apply totalDegree_finsetSum_le
  intro m hm
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ i : Fin n, m i := by
      apply Finset.sum_le_sum
      intro i hi
      have hd : (X i - C (t i)).totalDegree≤1 :=
        (totalDegree_sub _ _).trans (by simp)
      exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) hd)
    _ = m.sum (fun _ e => e) := by
      symm
      exact Finsupp.sum_fintype _ _ (fun _ => rfl)
    _ ≤ _ := le_totalDegree hm

/-- A finite complex family of degree ≤B defining V yields one actual real
polynomial of degree ≤2B defining the real translated intersection.
This proves the real-equation step assuming the low-degree separation
theorem, not assuming a real component bound. -/
theorem translated_real_equation {n m : ℕ} (V : Set (ComplexCoords n))
    (P : Fin m → CoordRing n) (B : ℕ)
    (hV : V={x | ∀ j,MvPolynomial.eval x (P j)=0})
    (hB : ∀ j,(P j).totalDegree≤B) (t : RealCoords n) :
    ∃ F : MvPolynomial (Fin n) ℝ, F.totalDegree≤2*B ∧
      {x | MvPolynomial.eval x F=0}=realPart (V∩translated V (realEmbed t)) := by
  let Q : Fin (m+m) → CoordRing n :=
    Fin.addCases P (fun j => translatePoly (realEmbed t) (P j))
  refine ⟨sumSquaresEquation Q,sumSquaresEquation_degree Q (fun j => ?_),?_⟩
  · refine Fin.addCases ?_ ?_ j
    · intro i
      simpa [Q] using hB i
    · intro i
      simpa only [Q,Fin.addCases_right] using (translatePoly_degree (realEmbed t) (P i)).trans (hB i)
  · ext x
    change MvPolynomial.eval x (sumSquaresEquation Q)=0 ↔ realEmbed x∈V∩translated V (realEmbed t)
    rw [sumSquaresEquation_zero_iff]
    change (∀ j, MvPolynomial.eval (realEmbed x) (Q j)=0) ↔
      realEmbed x∈V ∧ realEmbed x-realEmbed t∈V
    rw [hV]
    constructor
    · intro h
      exact ⟨fun i => by simpa [Q] using h (Fin.castAdd m i),
        fun i => by simpa only [Q,Fin.addCases_right,translatePoly_eval] using h (Fin.natAdd m i)⟩
    · rintro ⟨h1,h2⟩ j
      refine Fin.addCases ?_ ?_ j
      · intro i
        simpa [Q] using h1 i
      · intro i
        simpa only [Q,Fin.addCases_right,translatePoly_eval] using h2 i

end R163.Actual

end

/-! ## R163.ActualCells -/

@[expose] public section

/-! Exact finite difference and connected-component receiver arguments on
actual Euclidean/complex coordinates. -/
namespace R163.Actual
open Set
open scoped BigOperators

lemma realEmbed_injective {n : ℕ} : Function.Injective (@realEmbed n) := by
  intro x y h
  funext i
  have hi := congrFun h i
  change (x i:ℂ)=(y i:ℂ) at hi
  exact_mod_cast hi

lemma realEmbed_sub {n : ℕ} (x y : RealCoords n) :
    realEmbed (x-y)=realEmbed x-realEmbed y := by
  ext i
  simp [realEmbed,Pi.sub_apply]

/-- Every actual representation of a given difference injects into the
complex translated intersection through its first endpoint. -/
theorem diffCount_le_intersection {n : ℕ} {V : Set (ComplexCoords n)}
    (A : Finset (RealCoords n)) (hA : (A:Set (RealCoords n)) ⊆ realPart V)
    {t : RealCoords n} (hfin : (V∩translated V (realEmbed t)).Finite) :
    diffCount A A t ≤ (V∩translated V (realEmbed t)).ncard := by
  classical
  rw [diffCount,Set.ncard_eq_toFinset_card _ hfin]
  apply Finset.card_le_card_of_injOn (fun p => realEmbed p.1)
  · intro p hp
    apply hfin.mem_toFinset.mpr
    have hp' := Finset.mem_filter.mp hp
    have hm := Finset.mem_product.mp hp'.1
    refine ⟨hA hm.1,?_⟩
    change realEmbed p.1-realEmbed t ∈ V
    rw [←realEmbed_sub,←hp'.2,sub_sub_cancel]
    exact hA hm.2
  · intro p hp q hq heq
    have ha := realEmbed_injective heq
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    apply Prod.ext ha
    have hb : p.1-p.2=q.1-q.2 := hp'.trans hq'.symm
    rw [ha] at hb
    exact sub_right_inj.mp hb

/-- Exact additive energy base receiver with a bound only on nonzero
difference representations, including the diagonal term separately. -/
theorem energy_of_diffBound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (M : ℕ) (hM : ∀ t ≠ 0, diffCount A A t ≤ M) :
    addEnergy A ≤ (1+M)*A.card^2 := by
  classical
  let S := insert 0 (diffSupport A A)
  have hS : diffSupport A A ⊆ S := Finset.subset_insert _ _
  have h0 : (0:G)∈S := Finset.mem_insert_self _ _
  rw [addEnergy_eq_sum_diffCount_sq_of_subset A hS,← Finset.sum_erase_add _ _ h0,diffCount_zero]
  have hsum : ∑ t ∈ S.erase 0, diffCount A A t^2 ≤ M*∑ t ∈ S.erase 0,diffCount A A t := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (hM t (Finset.mem_erase.mp ht).1)
  have hle : ∑ t ∈ S.erase 0,diffCount A A t ≤ A.card^2 := by
    calc
      _ ≤ ∑ t ∈ S,diffCount A A t := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
      _ = A.card^2 := by rw [sum_diffCount A A hS,pow_two]
  calc
    _ ≤ M*∑ t ∈ S.erase 0,diffCount A A t + A.card^2 := Nat.add_le_add_right hsum _
    _ ≤ M*A.card^2 + A.card^2 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) _
    _ = _ := by ring

/-- Actual irreducible-curve energy receiver after the geometric finite
intersection and degree (Bezout) input; no abstract scalar energy premise. -/
theorem actual_curve_energy {n : ℕ} {V : Set (ComplexCoords n)} (B : ℕ)
    (A : Finset (RealCoords n)) (hA : (A:Set (RealCoords n)) ⊆ realPart V)
    (hBezout : ∀ t : RealCoords n, t≠0 →
      (V∩translated V (realEmbed t)).Finite ∧ (V∩translated V (realEmbed t)).ncard≤B^2) :
    addEnergy A ≤ (1+B^2)*A.card^2 := by
  apply energy_of_diffBound
  intro t ht
  obtain ⟨hf,hB⟩ := hBezout t ht
  exact (diffCount_le_intersection A hA hf).trans hB

/-- Components of a genuine topological set as actual subsets. -/
noncomputable def componentsOf {X : Type*} [TopologicalSpace X] (S : Set X) : Set (Set X) :=
  connectedComponentIn S '' S

/-- An actual cell witness through x in S and its shifted endpoint y in S.
The two image cell labels remain constant on the connected component of x
in the doubly cut set. -/
lemma cell_labels_of_component {n k : ℕ} (π : RealCoords n → RealCoords k)
    (hπ : Continuous π) {U : Set (RealCoords k)}
    {W : Set (RealCoords n)} (t : RealCoords n)
    {x x' : RealCoords n}
    (hx : x∈W) (hx' : x' ∈ connectedComponentIn W x)
    (hW1 : W ⊆ π ⁻¹' U) (hW2 : W ⊆ (fun z => π (z-t)) ⁻¹' U) :
    connectedComponentIn U (π x)=connectedComponentIn U (π x') ∧
    connectedComponentIn U (π (x-t))=connectedComponentIn U (π (x'-t)) := by
  have h1 := hπ.image_connectedComponentIn_subset hx (mem_image_of_mem π hx')
  have h2 := connectedComponentIn_mono (π x) (show π '' W ⊆ U from image_subset_iff.mpr hW1)
  have hcont : Continuous (fun z : RealCoords n => π (z-t)) := hπ.comp (continuous_id.sub continuous_const)
  have h3 := hcont.image_connectedComponentIn_subset hx (mem_image_of_mem _ hx')
  have h4 := connectedComponentIn_mono (π (x-t)) (show (fun z => π (z-t)) '' W ⊆ U from image_subset_iff.mpr hW2)
  exact ⟨connectedComponentIn_eq (h2 h1),connectedComponentIn_eq (h4 h3)⟩

/-- Real doubly cut translated intersection. For a polynomial partition use
U={z | q(z)≠0}; labels are precisely the components of U. -/
def doublyCut {n k : ℕ} (V : Set (RealCoords n)) (π : RealCoords n → RealCoords k)
    (U : Set (RealCoords k)) (t : RealCoords n) : Set (RealCoords n) :=
  {x | x∈V ∧ x-t∈V ∧ π x∈U ∧ π (x-t)∈U}

/-- Exact injection from ordered contributing cell pairs into genuine
connected components of the doubly cut set. The finite component bound
itself is a geometric theorem, but the transfer to pair count is proven. -/
theorem crossing_le_components {n k : ℕ}
    (V : Set (RealCoords n)) (π : RealCoords n → RealCoords k) (hπ : Continuous π)
    (U : Set (RealCoords k)) (I : Finset ℕ) (cell : ℕ→Finset (RealCoords n))
    (label : ℕ→Set (RealCoords k))
    (hlabelinj : Set.InjOn label (I:Set ℕ))
    (hcell : ∀ i∈I, ∀ x∈cell i, x∈V ∧ π x∈U ∧ connectedComponentIn U (π x)=label i)
    (t : RealCoords n) (hfin : (componentsOf (doublyCut V π U t)).Finite) :
    ((I ×ˢ I).filter (fun p => 0<diffCount (cell p.1) (cell p.2) t)).card ≤
      (componentsOf (doublyCut V π U t)).ncard := by
  classical
  let S := (I ×ˢ I).filter (fun p => 0<diffCount (cell p.1) (cell p.2) t)
  let W := doublyCut V π U t
  have hw : ∀ p∈S, ∃ x : RealCoords n,
      x∈W ∧ connectedComponentIn U (π x)=label p.1 ∧
        connectedComponentIn U (π (x-t))=label p.2 := by
    intro p hp
    have hh := Finset.mem_filter.mp hp
    have hi := Finset.mem_product.mp hh.1
    obtain ⟨z,hz⟩ := Finset.card_pos.mp hh.2
    have hz' := Finset.mem_filter.mp hz
    have hm := Finset.mem_product.mp hz'.1
    have h1 := hcell _ hi.1 _ hm.1
    have h2 := hcell _ hi.2 _ hm.2
    have hy : z.1-t=z.2 := by rw [←hz'.2,sub_sub_cancel]
    exact ⟨z.1,⟨h1.1,by rw [hy]; exact h2.1,h1.2.1,by rw [hy]; exact h2.2.1⟩,h1.2.2,by rw [hy]; exact h2.2.2⟩
  let F : ℕ×ℕ → Set (RealCoords n) := fun p =>
    if hp : p∈S then connectedComponentIn W (Classical.choose (hw p hp)) else ∅
  have hF : ∀ (p : ℕ×ℕ) (hp : p∈S), F p=connectedComponentIn W (Classical.choose (hw p hp)) := by
    intro p hp
    simp [F,hp]
  rw [Set.ncard_eq_toFinset_card _ hfin]
  apply Finset.card_le_card_of_injOn F
  · intro p hp
    apply hfin.mem_toFinset.mpr
    exact ⟨Classical.choose (hw p hp),(Classical.choose_spec (hw p hp)).1,(hF p hp).symm⟩
  · intro p hp q hq heq
    have hsp := Classical.choose_spec (hw p hp)
    have hsq := Classical.choose_spec (hw q hq)
    have hcomp : connectedComponentIn W (Classical.choose (hw p hp)) =
        connectedComponentIn W (Classical.choose (hw q hq)) :=
      (hF p hp).symm.trans (heq.trans (hF q hq))
    have hQmem := mem_connectedComponentIn hsq.1
    rw [←hcomp] at hQmem
    have hlabels := cell_labels_of_component π hπ t hsp.1 hQmem
      (fun _ hx => hx.2.2.1) (fun _ hx => hx.2.2.2)
    rw [hsp.2.1,hsq.2.1,hsp.2.2,hsq.2.2] at hlabels
    have hpi := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hqi := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    exact Prod.ext (hlabelinj hpi.1 hqi.1 hlabels.1) (hlabelinj hpi.2 hqi.2 hlabels.2)

end R163.Actual

end

/-! ## R163.ActualPartition -/

@[expose] public section

namespace R163.Actual
open Set
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Exact cardinality transfer through a map with at most B preimages in the
finite input. No assumptions about separation or injectivity. -/
lemma card_le_mul_image_card {α β : Type*} [DecidableEq β]
    (A S : Finset α) (hS : S ⊆ A) (π : α→β) (B : ℕ)
    (hB : ∀ y, (A.filter (fun x => π x=y)).card≤B) :
    S.card ≤ B*(S.image π).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f:=π) (t:=S.image π)
    (fun x hx => Finset.mem_image.mpr ⟨x,hx,rfl⟩)]
  calc
    _ ≤ ∑ _y ∈ S.image π,B := by
      apply Finset.sum_le_sum
      intro y hy
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hS)).trans (hB y)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]; rfl

/-- The proof's actual partition transfer. The continuous map and open
set U will be the real projection and complement of the partition
polynomial zero locus. Cell balance and real component bounds are genuine
geometric inputs rather than assumed additive energy inequalities. -/
theorem actual_partition_transfer {n k : ℕ}
    (V : Set (RealCoords n)) (A : Finset (RealCoords n))
    (hA : (A:Set (RealCoords n))⊆V)
    (π : RealCoords n → RealCoords k) (hπ : Continuous π)
    (U : Set (RealCoords k)) (B : ℕ) {L K : ℝ}
    (hB : ∀ y, (A.filter (fun x => π x=y)).card≤B)
    (hbalance : ∀ z∈U, (((A.image π).filter (fun y => y∈connectedComponentIn U z)).card:ℝ)≤L)
    (hcross : ∀ t : RealCoords n, t≠0 →
      (componentsOf (doublyCut V π U t)).Finite ∧
        ((componentsOf (doublyCut V π U t)).ncard:ℝ)≤K) :
    ∃ (W : Finset (RealCoords n)) (I : Finset ℕ) (cell : ℕ→Finset (RealCoords n)),
      W=A.filter (fun x=>π x∉U) ∧ A=W∪I.biUnion cell ∧
      W⊆A ∧ (∀ i∈I,cell i⊆A) ∧ (I:Set ℕ).PairwiseDisjoint cell ∧
      (∀ i∈I,((cell i).card:ℝ)≤(B:ℝ)*L) ∧
      (∀ t : RealCoords n,t≠0 →
        (((I ×ˢ I).filter (fun p => 0<diffCount (cell p.1) (cell p.2) t)).card:ℝ)≤K) := by
  classical
  let Y := A.filter (fun x=>π x∈U)
  let J := Y.image (fun x => connectedComponentIn U (π x))
  let I := Finset.range J.card
  let label : ℕ→Set (RealCoords k) := fun i =>
    if hi : i<J.card then (J.equivFin.symm ⟨i,hi⟩).val else ∅
  let cell : ℕ→Finset (RealCoords n) := fun i =>
    A.filter (fun x => π x∈U ∧ connectedComponentIn U (π x)=label i)
  let W := A.filter (fun x=>π x∉U)
  have hlab : ∀ i∈I,label i∈J := by
    intro i hi
    have hh : i<J.card := Finset.mem_range.mp hi
    simp only [label,dif_pos hh]
    exact (J.equivFin.symm ⟨i,hh⟩).property
  have hinj : Set.InjOn label (I:Set ℕ) := by
    intro i hi j hj heq
    have hi' : i<J.card := Finset.mem_range.mp hi
    have hj' : j<J.card := Finset.mem_range.mp hj
    simp only [label,dif_pos hi',dif_pos hj'] at heq
    have hh : J.equivFin.symm ⟨i,hi'⟩=J.equivFin.symm ⟨j,hj'⟩ := Subtype.ext heq
    exact congrArg Fin.val (J.equivFin.symm.injective hh)
  have hcover : A=W∪I.biUnion cell := by
    ext x
    constructor
    · intro hx
      by_cases h : π x∈U
      · apply Finset.mem_union_right
        apply Finset.mem_biUnion.mpr
        have hj : connectedComponentIn U (π x)∈J :=
          Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,h⟩,rfl⟩
        let j := J.equivFin ⟨connectedComponentIn U (π x),hj⟩
        refine ⟨j.val,Finset.mem_range.mpr j.isLt,Finset.mem_filter.mpr ⟨hx,h,?_⟩⟩
        simp [label,j]
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hw | hy
      · exact (Finset.mem_filter.mp hw).1
      · obtain ⟨j,hj,hx⟩ := Finset.mem_biUnion.mp hy
        exact (Finset.mem_filter.mp hx).1
  have hdisj : (I:Set ℕ).PairwiseDisjoint cell := by
    intro i hi j hj hij
    rw [Function.onFun,Finset.disjoint_left]
    intro x hxi hxj
    exact hij (hinj hi hj ((Finset.mem_filter.mp hxi).2.2.symm.trans (Finset.mem_filter.mp hxj).2.2))
  have hsize : ∀ i∈I,((cell i).card:ℝ)≤(B:ℝ)*L := by
    intro i hi
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (hlab i hi)
    have hxU : π x∈U := (Finset.mem_filter.mp hx).2
    have hsub : (cell i).image π ⊆ (A.image π).filter (fun y=>y∈connectedComponentIn U (π x)) := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      have hh := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z,hh.1,rfl⟩,?_⟩
      rw [he,←hh.2.2]
      exact mem_connectedComponentIn hh.2.1
    have h1 : ((cell i).card:ℝ) ≤ (B:ℝ)*(((cell i).image π).card:ℝ) := by
      exact_mod_cast card_le_mul_image_card A (cell i) (Finset.filter_subset _ _) π B hB
    have h2 : (((cell i).image π).card:ℝ) ≤
        (((A.image π).filter (fun y=>y∈connectedComponentIn U (π x))).card:ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (hbalance _ hxU)) (by positivity))
  refine ⟨W,I,cell,rfl,hcover,Finset.filter_subset _ _,fun i hi => Finset.filter_subset _ _,hdisj,hsize,?_⟩
  intro t ht
  obtain ⟨hf,hK⟩ := hcross t ht
  have hs : ∀ i∈I,∀ x∈cell i,x∈V ∧ π x∈U ∧ connectedComponentIn U (π x)=label i :=
    fun i _ x hx => ⟨hA (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
  exact (show (((I ×ˢ I).filter (fun p=>0<diffCount (cell p.1) (cell p.2) t)).card:ℝ)≤
    ((componentsOf (doublyCut V π U t)).ncard:ℝ) by
      exact_mod_cast crossing_le_components V π hπ U I cell label hinj hs t hf).trans hK

end R163.Actual

end

/-! ## R163.ActualMain -/

@[expose] public section

/-! Real geometric inputs to R163, separated from the already-proven
multiplicity and induction arguments. All unproved external inputs are
ordinary named hypotheses, not new logical axioms. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def CurveBezout (n : ℕ) : Prop :=
  ∀ (B : ℕ) (V : Set (ComplexCoords n)), IrredBudget 1 B V →
    ∀ t : RealCoords n, t≠0 → (V∩translated V (realEmbed t)).Finite →
      (V∩translated V (realEmbed t)).ncard≤B^2

/-- Dimension-one base for a reducible actual affine algebraic locus.
Only the finite-intersection Bezout degree bound is an external premise.
The B⁴ union factor avoids applying the irreducible estimate to the whole
reducible locus. -/
theorem realVariety_dim_one_bound {n B : ℕ} {S : Set (RealCoords n)}
    (hBezout : CurveBezout n)
    (hS : RealVarietyBudget n 1 B S) (A : Finset (RealCoords n))
    (hA : (A:Set (RealCoords n))⊆S) :
    addEnergy A ≤ 2*B^6*A.card^2 := by
  classical
  obtain ⟨m,d,b,V,part,hm,hB,hAp,hpart,hVp⟩ := realVariety_decompose hS A hA
  have hb : ∀ i,b i≤B := fun i=>(Finset.single_le_sum (f:=b) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)).trans hB
  have hp : ∀ i, addEnergy (part i)≤(1+B^2)*A.card^2 := by
    intro i
    have hi := (hVp i).2.1
    have hN := Finset.card_le_card (hpart i).1
    have hdd := (hVp i).1
    by_cases hd : d i=0
    · rw [hd] at hi
      have hdim : complexDimension (V i)≤0 := hi.2.1.le
      have hcard := (card_le_complex_ncard _ (hpart i).2 (actual_zero_dim_finite hi.1.1 hdim)).trans
        (actual_zero_dim_card _ hi.1.1 hdim hi.2.2.2)
      have hc : b i≤1+B^2 := by
        have hbb : B≤B^2 := by
          by_cases h0 : B=0
          · simp [h0]
          · nlinarith
        exact (hb i).trans (hbb.trans (by omega))
      calc
        _ ≤ (part i).card^3 := addEnergy_le_card_cube _
        _ = (part i).card*(part i).card^2 := by ring
        _ ≤ (1+B^2)*A.card^2 := Nat.mul_le_mul (hcard.trans hc) (Nat.pow_le_pow_left hN _)
    · have hd1 : d i=1 := by omega
      rw [hd1] at hi
      by_cases h0 : part i=∅
      · simp [h0,addEnergy_empty]
      · have hne := Finset.nonempty_iff_ne_empty.mpr h0
        obtain ⟨x,hx⟩ := hne
        have hnon : (realPart (V i)).Nonempty := ⟨x,(hpart i).2 hx⟩
        have hcurve := actual_curve_energy (b i) (part i) (hpart i).2
          (fun t ht=> by
            have hf := curve_intersection_finite _ hi hnon (hVp i).2.2 ht
            exact ⟨hf,hBezout _ _ hi t ht hf⟩)
        exact hcurve.trans (Nat.mul_le_mul (Nat.add_le_add_left (Nat.pow_le_pow_left (hb i) _) _) (Nat.pow_le_pow_left hN _))
  have hs : (∑ i : Fin m,addEnergy (part i)) ≤ m * ((1+B^2)*A.card^2) := by
    calc
      _ ≤ ∑ _i : Fin m,((1+B^2)*A.card^2) := Finset.sum_le_sum (fun i _=>hp i)
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  have hu := addEnergy_biUnion_le (Finset.univ : Finset (Fin m)) part
  rw [←hAp,Finset.card_univ,Fintype.card_fin] at hu
  have hCoeff : B^4*(1+B^2)≤2*B^6 := by
    by_cases h0 : B=0
    · simp [h0]
    · have hB2 : 1≤B^2 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero h0)
      calc
        _ ≤ B^4*(2*B^2) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
  calc
    _ ≤ m^3*(m*((1+B^2)*A.card^2)) := hu.trans (Nat.mul_le_mul_left _ hs)
    _ = m^4*(1+B^2)*A.card^2 := by ring
    _ ≤ B^4*(1+B^2)*A.card^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm _))
    _ ≤ _ := Nat.mul_le_mul_right _ hCoeff

/-- The honest finite-dimensional geometric projection theorem: actual real
and complex linear maps agree on real points, the restriction to V is onto
and all complex fibers are finite and degree bounded. -/
def RealProjectionBridge (n : ℕ) : Prop :=
  ∀ (k B : ℕ) (V : Set (ComplexCoords n)), IrredBudget k B V →
    (realPart V).Nonempty → ¬ContainsRealLine (realPart V) →
    ∃ (π : RealCoords n →L[ℝ] RealCoords k) (πC : ComplexCoords n →ₗ[ℂ] ComplexCoords k),
      (∀ x, πC (realEmbed x)=realEmbed (π x)) ∧ πC '' V=univ ∧
      ∀ z, (V∩πC ⁻¹' {z}).Finite ∧ (V∩πC ⁻¹' {z}).ncard≤B

/-- The actual Guth--Katz polynomial partition theorem in real coordinates,
restricted to the ambient dimensions considered in the proof. -/
def PolynomialPartitionBridge (n : ℕ) (C : ℝ) : Prop :=
  ∀ (k B D : ℕ) (V : Set (ComplexCoords n)), IrredBudget k B V →
    ∀ (A : Finset (RealCoords k)), 2≤k → 1≤D →
    ∃ q : MvPolynomial (Fin k) ℝ, q≠0 ∧ q.totalDegree≤D ∧
      ∀ z, MvPolynomial.eval z q≠0 →
        ((A.filter (fun y=>y∈connectedComponentIn {y | MvPolynomial.eval y q≠0} z)).card:ℝ)≤
          C*(A.card:ℝ)/(D:ℝ)^k

/-- Genuine low-degree complex algebraic equations; the projective
separation argument of Section 2 is not yet formalized. -/
def LowDegreeEquationBridge (n : ℕ) : Prop :=
  ∀ (k B : ℕ) (V : Set (ComplexCoords n)), IrredBudget k B V →
    ∃ (m : ℕ) (P : Fin m → CoordRing n),
      V={z | ∀ i,MvPolynomial.eval z (P i)=0} ∧ ∀ i,(P i).totalDegree≤B

def actualWall {n k : ℕ} (V : Set (ComplexCoords n))
    (πC : ComplexCoords n →ₗ[ℂ] ComplexCoords k) (q : MvPolynomial (Fin k) ℝ) :
    Set (ComplexCoords n) := V ∩ {z | MvPolynomial.eval (πC z) (MvPolynomial.map Complex.ofRealHom q)=0}

/-- Actual wall degree theorem, which includes the geometric irreducible
decomposition/Bezout degree part not in Mathlib. -/
def WallDegreeBridge (n : ℕ) : Prop :=
  ∀ (k B D : ℕ) (V : Set (ComplexCoords n)), IrredBudget k B V →
    2≤k → 4*B≤D →
    ∀ (πC : ComplexCoords n →ₗ[ℂ] ComplexCoords k), πC '' V=univ →
      ∀ q : MvPolynomial (Fin k) ℝ, q≠0 → q.totalDegree≤D →
        VarietyBudget (k-1) (B*D) (actualWall V πC q)

/-- The Barone--Basu real-component theorem with its real-vs-complex
dimension comparison. Inputs are actual complex algebraic dimension, one
actual real bounded-degree zero polynomial, and two affine-pullback cuts.
No cell-pair cardinality or energy inequality is assumed. -/
def ComponentCountBridge (n : ℕ) (C : ℝ) : Prop :=
  ∀ (k B D : ℕ) (W : Set (ComplexCoords n)), 2≤k → 1≤B → 4*B≤D →
    IsAlgebraic W → complexDimension W+1≤(k:WithBot ℕ∞) →
    ∀ (F : MvPolynomial (Fin n) ℝ), F.totalDegree≤2*B →
      {x | MvPolynomial.eval x F=0}=realPart W →
      ∀ (π : RealCoords n →L[ℝ] RealCoords k) (q : MvPolynomial (Fin k) ℝ),
        q.totalDegree≤D → ∀ t : RealCoords n, 
          let U := {z | MvPolynomial.eval z q≠0}
          let Ccut := componentsOf (realPart W ∩ π ⁻¹' U ∩ (fun x=>π (x-t)) ⁻¹' U)
          Ccut.Finite ∧ (Ccut.ncard:ℝ)≤ C*(B:ℝ)^n*(D:ℝ)^(k-1)

structure GeometryBridges (n : ℕ) where
  C : ℝ
  C_pos : 0<C
  bezout : CurveBezout n
  projection : RealProjectionBridge n
  partition : PolynomialPartitionBridge n C
  equations : LowDegreeEquationBridge n
  wall : WallDegreeBridge n
  components : ComponentCountBridge n C

lemma realVariety_empty (n k B : ℕ) : RealVarietyBudget n k B ∅ := by
  refine ⟨∅,⟨0,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,?_,?_,?_⟩,?_,?_⟩
  · ext x
    simp
  · intro i
    exact Fin.elim0 i
  · simp
  · simp [realPart]
  · rintro ⟨p,v,hv,h⟩
    exact h 0

lemma actualWall_realPart {n k : ℕ} {V : Set (ComplexCoords n)}
    (π : RealCoords n →L[ℝ] RealCoords k) (πC : ComplexCoords n →ₗ[ℂ] ComplexCoords k)
    (hπ : ∀ x,πC (realEmbed x)=realEmbed (π x)) (q : MvPolynomial (Fin k) ℝ) :
    realPart (actualWall V πC q)={x | x∈realPart V ∧ MvPolynomial.eval (π x) q=0} := by
  ext x
  change realEmbed x∈V ∧ MvPolynomial.eval (πC (realEmbed x)) (MvPolynomial.map Complex.ofRealHom q)=0 ↔
    realEmbed x∈V ∧ MvPolynomial.eval (π x) q=0
  rw [hπ,MvPolynomial.eval_map]
  have h := MvPolynomial.eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ) (π x) q
  change (Complex.ofReal (MvPolynomial.eval (π x) q)) =
    MvPolynomial.eval₂ (Complex.ofRealHom.comp (RingHom.id ℝ)) (realEmbed (π x)) q at h
  rw [RingHom.comp_id] at h
  rw [←h,Complex.ofReal_eq_zero]

lemma projected_fiber_card {n k : ℕ} {V : Set (ComplexCoords n)}
    (A : Finset (RealCoords n)) (hA : (A:Set (RealCoords n))⊆realPart V)
    (π : RealCoords n →L[ℝ] RealCoords k) (πC : ComplexCoords n →ₗ[ℂ] ComplexCoords k)
    (hπ : ∀ x,πC (realEmbed x)=realEmbed (π x)) (B : ℕ)
    (hfib : ∀ z,(V∩πC ⁻¹' {z}).Finite ∧ (V∩πC ⁻¹' {z}).ncard≤B) :
    ∀ y, (A.filter (fun x=>π x=y)).card≤B := by
  intro y
  obtain ⟨hf,hB⟩ := hfib (realEmbed y)
  apply le_trans (card_le_complex_ncard _ ?_ hf) hB
  intro x hx
  obtain ⟨ha,hx⟩ := Finset.mem_filter.mp hx
  exact ⟨hA ha,by change πC (realEmbed x)=realEmbed y; rw [hπ,hx]⟩

/-- The actual Barone--Basu count for both cut polynomials and the real
translated intersection, using the proved complex dimension drop and
sum-of-squares real equation. -/
lemma actual_component_cross_bound {n k B D : ℕ} (G : GeometryBridges n)
    {V : Set (ComplexCoords n)} (hV : IrredBudget k B V) (hp : (realPart V).Nonempty)
    (hl : ¬ ContainsRealLine (realPart V)) (hk : 2≤k) (hB : 1≤B) (hD : 4*B≤D)
    (π : RealCoords n →L[ℝ] RealCoords k) (q : MvPolynomial (Fin k) ℝ) (hq : q.totalDegree≤D)
    (t : RealCoords n) (ht : t≠0) :
    (componentsOf (doublyCut (realPart V) π {z | MvPolynomial.eval z q≠0} t)).Finite ∧
      ((componentsOf (doublyCut (realPart V) π {z | MvPolynomial.eval z q≠0} t)).ncard:ℝ)≤
        G.C*(B:ℝ)^n*(D:ℝ)^(k-1) := by
  let W := V∩translated V (realEmbed t)
  obtain ⟨m,P,hPV,hP⟩ := G.equations k B V hV
  obtain ⟨F,hF,hFW⟩ := translated_real_equation V P B hPV hP t
  have hd := translated_inter_dimension_drop hV.1 hp hl ht
  rw [hV.2.1] at hd
  have hW := inter_algebraic hV.1.1 (translated_algebraic hV.1.1 (realEmbed t))
  have hc := G.components k B D W hk hB hD hW hd F hF hFW π q hq t
  have he : doublyCut (realPart V) π {z | MvPolynomial.eval z q≠0} t =
      realPart W ∩ (⇑π) ⁻¹' {z | MvPolynomial.eval z q≠0} ∩
        (fun x=>π (x-t)) ⁻¹' {z | MvPolynomial.eval z q≠0} := by
    ext x
    simp only [doublyCut,mem_setOf_eq,mem_inter_iff,realPart,mem_preimage,W,translated,realEmbed_sub]
    tauto
  rw [he]
  exact hc

/-- Genuine connected cells and actual wall coupled to the original
induction interface. The external assumptions are exactly named geometric
inputs; there is no assumed additive-energy bound. -/
theorem actual_geometric_partition {n k B D : ℕ} (G : GeometryBridges n)
    (hk : 2≤k) (hB : 1≤B) (hD : 4*B≤D)
    {S : Set (RealCoords n)} (hS : RealIrredBudget n k B S)
    (A : Finset (RealCoords n)) (hA : (A:Set (RealCoords n))⊆S) :
    ∃ (W : Finset (RealCoords n)) (I : Finset ℕ) (cell : ℕ → Finset (RealCoords n))
      (S_W : Set (RealCoords n)),
      A = W ∪ I.biUnion cell ∧ W⊆A ∧ (∀ i∈I,cell i⊆A) ∧
      (I:Set ℕ).PairwiseDisjoint cell ∧
      (∀ i∈I,((cell i).card:ℝ)≤G.C*(B:ℝ)*(A.card:ℝ)/(D:ℝ)^k) ∧
      (∀ t : RealCoords n,t≠0 →
        (((I ×ˢ I).filter (fun p=>0<diffCount (cell p.1) (cell p.2) t)).card:ℝ)≤
          G.C*(B:ℝ)^n*(D:ℝ)^(k-1)) ∧
      RealVarietyBudget n (k-1) (B*D) S_W ∧ (W:Set (RealCoords n))⊆S_W := by
  classical
  by_cases h0 : A=∅
  · subst A
    exact ⟨∅,∅,fun _=>∅,∅,by simp,by simp,by simp,by simp [Set.PairwiseDisjoint],
      by simp,by intro t ht; simp; exact mul_nonneg (mul_nonneg G.C_pos.le (by positivity)) (by positivity),realVariety_empty _ _ _,by simp⟩
  obtain ⟨V,hV,rfl,hl⟩ := hS
  obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr h0
  have hp : (realPart V).Nonempty := ⟨x,hA hx⟩
  obtain ⟨π,πC,hπ,honto,hfib⟩ := G.projection k B V hV hp hl
  have hD1 : 1≤D := by omega
  obtain ⟨q,hq0,hq,hbal⟩ := G.partition k B D V hV (A.image π) hk hD1
  let U : Set (RealCoords k) := {z | MvPolynomial.eval z q≠0}
  have hbalance : ∀ z∈U, (((A.image π).filter (fun y=>y∈connectedComponentIn U z)).card:ℝ)≤
      G.C*(A.card:ℝ)/(D:ℝ)^k := by
    intro z hz
    have hb := hbal z hz
    exact hb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_image_le) G.C_pos.le)
      (by positivity))
  have hcross := actual_component_cross_bound G hV hp hl hk hB hD π q hq
  obtain ⟨W,I,cell,hwall,hcover,hWA,hcell,hdis,hsize,hpair⟩ :=
    actual_partition_transfer (realPart V) A hA π π.continuous U B
      (projected_fiber_card A hA π πC hπ B hfib) hbalance hcross
  let V_W := actualWall V πC q
  have hVW : VarietyBudget (k-1) (B*D) V_W := G.wall k B D V hV hk hD πC honto q hq0 hq
  have hlW : ¬ContainsRealLine (realPart V_W) := lineFree_of_subset inter_subset_left hl
  have hwallSub : (W:Set (RealCoords n))⊆realPart V_W := by
    intro x hx
    rw [show V_W=actualWall V πC q from rfl,actualWall_realPart π πC hπ q]
    have hh : x∈A ∧ π x∉U := by
      simpa only [hwall,Finset.mem_coe,Finset.mem_filter] using hx
    exact ⟨hA hh.1,not_not.mp hh.2⟩
  refine ⟨W,I,cell,realPart V_W,hcover,hWA,hcell,hdis,?_,hpair,⟨V_W,hVW,rfl,hlW⟩,hwallSub⟩
  intro i hi
  convert hsize i hi using 1
  ring

/-- Actual finite irreducible cover supplies the induction's decomposition
field, using a range reindexing and the genuine degree budgets. -/
lemma actual_decompose_range {n k B : ℕ} (hk : 2≤k) (hB0 : 1≤B)
    {S : Set (RealCoords n)} (hS : RealVarietyBudget n k B S)
    (A : Finset (RealCoords n)) (hA : (A:Set (RealCoords n))⊆S) :
    ∃ (m : ℕ) (part : ℕ → Finset (RealCoords n)),
      m≤B ∧ A=(Finset.range m).biUnion part ∧
      (∀ j∈Finset.range m,part j⊆A) ∧
      (∀ j∈Finset.range m,
        (∃ W : Set (RealCoords n),RealVarietyBudget n (k-1) B W ∧ (part j:Set (RealCoords n))⊆W) ∨
        (∃ W : Set (RealCoords n),RealIrredBudget n k B W ∧ (part j:Set (RealCoords n))⊆W)) := by
  obtain ⟨m,d,b,V,a,hm,hB,ha,ha1,hV⟩ := realVariety_decompose hS A hA
  let part : ℕ → Finset (RealCoords n) := fun i=>if hi : i < m then a ⟨i,hi⟩ else ∅
  have hb : ∀ i,b i≤B := fun i=>(Finset.single_le_sum (f:=b) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)).trans hB
  refine ⟨m,part,hm,?_,?_,?_⟩
  · rw [ha]
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨i.val,Finset.mem_range.mpr i.isLt,by simpa [part] using hx⟩
    · intro hx
      obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
      have hlt := Finset.mem_range.mp hi
      exact Finset.mem_biUnion.mpr ⟨⟨i,hlt⟩,Finset.mem_univ _,by simpa [part,hlt] using hx⟩
  · intro i hi
    have hlt:=Finset.mem_range.mp hi
    simpa [part,hlt] using (ha1 ⟨i,hlt⟩).1
  · intro j hj
    have hj':=Finset.mem_range.mp hj
    let i : Fin m := ⟨j,hj'⟩
    have ha2 : (part j:Set (RealCoords n))⊆realPart (V i) := by simpa [part,hj',i] using (ha1 i).2
    have hir := irredBudget_degree_mono (hV i).2.1 (hb i)
    by_cases hd : d i=k
    · right
      exact ⟨realPart (V i),⟨V i,hd ▸ hir,rfl,(hV i).2.2⟩,ha2⟩
    · left
      have hdk : d i≤k-1 := by have hh:=(hV i).1; omega
      exact ⟨realPart (V i),⟨V i,varietyBudget_dim_mono (irred_to_variety hir) hdk,rfl,(hV i).2.2⟩,ha2⟩

/-- Concrete construction of all abstract induction fields from the
actual-algebraic class and the six named external geometry statements. -/
noncomputable def concretePartitioningInput (n : ℕ) (G : GeometryBridges n) :
    PartitioningInput (RealCoords n) where
  n := n
  C_n := G.C
  hC_n_pos := G.C_pos
  IsVariety := RealVarietyBudget n
  IsIrredVariety := RealIrredBudget n
  mono_dim := realVariety_mono_dim
  dim_zero_card_le := realVariety_dim_zero_bound
  dim_one_energy_le := by
    intro B S hS A hA
    exact_mod_cast realVariety_dim_one_bound G.bezout hS A hA
  decompose_irred := by
    intro k B V hk hB hV A hA
    exact actual_decompose_range hk hB hV A hA
  partition := by
    intro k B D V hk hB hD hV A hA
    exact actual_geometric_partition G hk hB hD hV A hA

/-- Actual R163 theorem with the external geometric results exposed and with
the genuine algebraic (rather than arbitrary abstract group) class. Uniform
constants in B, coefficients, finite sets and all degree/dimension bounds. -/
theorem actual_energy_epsilon (n : ℕ) (G : GeometryBridges n)
    (k : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ C L : ℝ,0<C ∧ 0≤L ∧
      ∀ B : ℕ,1≤B → ∀ V : Set (ComplexCoords n), VarietyBudget k B V →
        ¬ContainsRealLine (realPart V) → ∀ A : Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V →
            (addEnergy A:ℝ)≤C*(B:ℝ)^L*(A.card:ℝ)^(exponent k+ε) := by
  obtain ⟨C,L,hC,hL,h⟩ := thm_1_1_eps (concretePartitioningInput n G) k ε hε
  refine ⟨C,L,hC,hL,?_⟩
  intro B hB V hV hl A hA
  exact h B hB (realPart V) (show RealVarietyBudget n k B (realPart V) from ⟨V,hV,rfl,hl⟩) A hA

theorem actual_energy_log (n : ℕ) (G : GeometryBridges n)
    (k B : ℕ) (hk : 3≤k) (hB : 1≤B) :
    ∃ C L : ℝ,0<C ∧ 0≤L ∧
      ∀ V : Set (ComplexCoords n), VarietyBudget k B V →
        ¬ContainsRealLine (realPart V) → ∀ A : Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V →
            (addEnergy A:ℝ)≤C*(A.card:ℝ)^(exponent k)*(Real.log (2+A.card))^L := by
  obtain ⟨C,L,hC,hL,h⟩ := thm_1_1_log (concretePartitioningInput n G) k hk B hB
  refine ⟨C,L,hC,hL,?_⟩
  intro V hV hl A hA
  exact h (realPart V) (show RealVarietyBudget n k B (realPart V) from ⟨V,hV,rfl,hl⟩) A hA

end R163.Actual

end

/-! ## R163.ActualLinearNormalization -/

@[expose] public section

/-! Real-coefficient linear Noether normalization: geometric linear
elimination rather than the non-linear substitution used by the bundled
general normalization theorem. -/
namespace R163.Actual
open Set MvPolynomial Polynomial Ideal RingHom
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 6000000

theorem realCoeffPoly_coeff {n : ℕ} (p : CoordRing n) (m : Fin n →₀ ℕ) :
    (realCoeffPoly p).coeff m=(p.coeff m).re := by
  classical
  unfold realCoeffPoly
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m∈p.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b hb hne
      simp [MvPolynomial.coeff_monomial,hne,hne.symm]
    · intro h
      exact False.elim (h hm)
  · have hz := MvPolynomial.notMem_support_iff.mp hm
    rw [hz]
    simp only [Complex.zero_re]
    apply Finset.sum_eq_zero
    intro b hb
    have hne : b≠m := fun e=>hm (e ▸ hb)
    simp [MvPolynomial.coeff_monomial,hne,hne.symm]

theorem imagCoeffPoly_coeff {n : ℕ} (p : CoordRing n) (m : Fin n →₀ ℕ) :
    (imagCoeffPoly p).coeff m=(p.coeff m).im := by
  classical
  unfold imagCoeffPoly
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m∈p.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b hb hne
      simp [MvPolynomial.coeff_monomial,hne,hne.symm]
    · intro h
      exact False.elim (h hm)
  · have hz := MvPolynomial.notMem_support_iff.mp hm
    rw [hz]
    simp only [Complex.zero_im]
    apply Finset.sum_eq_zero
    intro b hb
    have hne : b≠m := fun e=>hm (e ▸ hb)
    simp [MvPolynomial.coeff_monomial,hne,hne.symm]

/-- A complex polynomial cannot vanish identically on the real coordinate
plane. This detects the real direction needed for linear normalization. -/
theorem complexPoly_eq_zero_of_real_eval {n : ℕ} (p : CoordRing n)
    (h : ∀ x : RealCoords n,MvPolynomial.eval (realEmbed x) p=0) : p=0 := by
  have hr : realCoeffPoly p=0 := MvPolynomial.funext (fun x=>by rw [realCoeffPoly_eval,h]; simp)
  have hi : imagCoeffPoly p=0 := MvPolynomial.funext (fun x=>by rw [imagCoeffPoly_eval,h]; simp)
  ext m
  apply Complex.ext
  · rw [←realCoeffPoly_coeff,hr]; simp
  · rw [←imagCoeffPoly_coeff,hi]; simp

theorem topHomogeneous_ne_zero {n : ℕ} {p : CoordRing n} (hp : p≠0) :
    homogeneousComponent p.totalDegree p≠0 := by
  classical
  obtain ⟨m,hm,hdeg⟩ := Finset.exists_max_image p.support
    (fun s : Fin n→₀ ℕ=>s.sum (fun _ e=>e)) (MvPolynomial.support_nonempty.mpr hp)
  have hd : m.degree=p.totalDegree := by
    apply le_antisymm
    · exact le_totalDegree hm
    · exact Finset.sup_le hdeg
  intro h
  have hc := congrArg (fun q : CoordRing n => q.coeff m) h
  rw [coeff_homogeneousComponent,if_pos hd,MvPolynomial.coeff_zero] at hc
  exact (MvPolynomial.mem_support_iff.mp hm) hc

theorem exists_real_linear_direction {n : ℕ} {p : CoordRing n} (hp : p≠0) :
    ∃ c : RealCoords n, (∀ i,c i≠0) ∧
      MvPolynomial.eval (realEmbed c) (homogeneousComponent p.totalDegree p)≠0 := by
  classical
  let q := (∏ i : Fin n,MvPolynomial.X i)*homogeneousComponent p.totalDegree p
  have hq : q≠0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _=>MvPolynomial.X_ne_zero i)) (topHomogeneous_ne_zero hp)
  obtain ⟨c,hc⟩ : ∃ c : RealCoords n,MvPolynomial.eval (realEmbed c) q≠0 := by
    by_contra! h
    exact hq (complexPoly_eq_zero_of_real_eval q h)
  rw [show q=(∏ i:Fin n,MvPolynomial.X i)*homogeneousComponent p.totalDegree p from rfl,map_mul,map_prod] at hc
  simp only [MvPolynomial.eval_X] at hc
  have hdir : ∀ i, c i≠0 := by
    intro i hi
    have hz : ∏ i : Fin n,realEmbed c i=0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [realEmbed,hi])
    exact hc (by rw [hz,zero_mul])
  exact ⟨c,hdir,right_ne_zero_of_mul hc⟩

def linearSubst {n : ℕ} (c : RealCoords (n+1)) : CoordRing (n+1) →ₐ[ℂ] CoordRing (n+1) :=
  MvPolynomial.aeval (Fin.cases (MvPolynomial.C ((c 0):ℂ)*MvPolynomial.X 0)
    (fun i : Fin n=>MvPolynomial.X i.succ+MvPolynomial.C ((c i.succ):ℂ)*MvPolynomial.X 0))

def linearSubstInv {n : ℕ} (c : RealCoords (n+1)) : CoordRing (n+1) →ₐ[ℂ] CoordRing (n+1) :=
  MvPolynomial.aeval (Fin.cases (MvPolynomial.C (((c 0):ℂ)⁻¹)*MvPolynomial.X 0)
    (fun i : Fin n=>MvPolynomial.X i.succ-MvPolynomial.C (((c i.succ):ℂ)/((c 0):ℂ))*MvPolynomial.X 0))

theorem linearSubst_comp_inv {n : ℕ} {c : RealCoords (n+1)} (hc : c 0≠0) :
    (linearSubst c).comp (linearSubstInv c)=AlgHom.id _ _ := by
  have hc' : ((c 0):ℂ)≠0 := by exact_mod_cast hc
  apply MvPolynomial.algHom_ext
  intro i
  cases i using Fin.cases
  · simp only [AlgHom.comp_apply,linearSubstInv,MvPolynomial.aeval_X,Fin.cases_zero,
      map_mul,MvPolynomial.aeval_C,linearSubst,algebraMap_eq,AlgHom.id_apply]
    rw [←mul_assoc,←map_mul,inv_mul_cancel₀ hc',MvPolynomial.C_1,one_mul]
  · simp only [AlgHom.comp_apply,linearSubstInv,MvPolynomial.aeval_X,Fin.cases_succ,
      map_sub,map_mul,MvPolynomial.aeval_C,linearSubst,Fin.cases_zero,algebraMap_eq,AlgHom.id_apply]
    rw [←mul_assoc,←map_mul,div_mul_cancel₀ _ hc']
    ring

theorem linearSubstInv_comp {n : ℕ} {c : RealCoords (n+1)} (hc : c 0≠0) :
    (linearSubstInv c).comp (linearSubst c)=AlgHom.id _ _ := by
  have hc' : ((c 0):ℂ)≠0 := by exact_mod_cast hc
  apply MvPolynomial.algHom_ext
  intro i
  cases i using Fin.cases
  · simp only [AlgHom.comp_apply,linearSubst,MvPolynomial.aeval_X,Fin.cases_zero,
      map_mul,MvPolynomial.aeval_C,linearSubstInv,algebraMap_eq,AlgHom.id_apply]
    rw [←mul_assoc,←map_mul,mul_inv_cancel₀ hc',MvPolynomial.C_1,one_mul]
  · simp only [AlgHom.comp_apply,linearSubst,MvPolynomial.aeval_X,Fin.cases_succ,
      map_add,map_mul,MvPolynomial.aeval_C,linearSubstInv,Fin.cases_zero,algebraMap_eq,AlgHom.id_apply]
    rw [←mul_assoc,←map_mul,div_eq_mul_inv]
    ring

def linearSubstEquiv {n : ℕ} (c : RealCoords (n+1)) (hc : c 0≠0) :
    CoordRing (n+1) ≃ₐ[ℂ] CoordRing (n+1) :=
  AlgEquiv.ofAlgHom (linearSubst c) (linearSubstInv c) (linearSubst_comp_inv hc) (linearSubstInv_comp hc)

def linearElimHom {n : ℕ} (c : RealCoords (n+1)) :
    CoordRing (n+1) →ₐ[ℂ] Polynomial (CoordRing n) :=
  (MvPolynomial.finSuccEquiv ℂ n).toAlgHom.comp (linearSubst c)

theorem linearElimHom_X_zero {n : ℕ} (c : RealCoords (n+1)) :
    linearElimHom c (MvPolynomial.X 0)=Polynomial.C (MvPolynomial.C ((c 0):ℂ))*Polynomial.X := by
  simp only [linearElimHom,AlgHom.comp_apply,linearSubst,MvPolynomial.aeval_X,Fin.cases_zero,
    map_mul]
  change MvPolynomial.finSuccEquiv ℂ n (MvPolynomial.C ((c 0):ℂ))*MvPolynomial.finSuccEquiv ℂ n (MvPolynomial.X 0)=_
  rw [MvPolynomial.finSuccEquiv_X_zero]
  rw [MvPolynomial.finSuccEquiv_apply,MvPolynomial.eval₂Hom_C]
  rfl

theorem linearElimHom_X_succ {n : ℕ} (c : RealCoords (n+1)) (i : Fin n) :
    linearElimHom c (MvPolynomial.X i.succ)=Polynomial.C (MvPolynomial.X i)+
      Polynomial.C (MvPolynomial.C ((c i.succ):ℂ))*Polynomial.X := by
  simp only [linearElimHom,AlgHom.comp_apply,linearSubst,MvPolynomial.aeval_X,Fin.cases_succ,
    map_add,map_mul]
  change MvPolynomial.finSuccEquiv ℂ n (MvPolynomial.X i.succ)+MvPolynomial.finSuccEquiv ℂ n (MvPolynomial.C ((c i.succ):ℂ))*MvPolynomial.finSuccEquiv ℂ n (MvPolynomial.X 0)=_
  rw [MvPolynomial.finSuccEquiv_X_zero,MvPolynomial.finSuccEquiv_X_succ]
  rw [MvPolynomial.finSuccEquiv_apply,MvPolynomial.eval₂Hom_C]
  rfl

theorem linearElim_X_natDegree {n : ℕ} {c : RealCoords (n+1)} (hc : ∀ i,c i≠0) (i : Fin (n+1)) :
    (linearElimHom c (MvPolynomial.X i)).natDegree=1 := by
  have hci : (MvPolynomial.C ((c i):ℂ) : CoordRing n)≠0 := by simp [hc i]
  cases i using Fin.cases
  · rw [linearElimHom_X_zero,Polynomial.natDegree_C_mul_X _ hci]
  · rw [linearElimHom_X_succ,Polynomial.natDegree_add_eq_right_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X _ hci
    · rw [Polynomial.natDegree_C,Polynomial.natDegree_C_mul_X _ hci]; omega

theorem linearElim_X_leadingCoeff {n : ℕ} {c : RealCoords (n+1)} (hc : ∀ i,c i≠0) (i : Fin (n+1)) :
    (linearElimHom c (MvPolynomial.X i)).leadingCoeff=MvPolynomial.C ((c i):ℂ) := by
  rw [Polynomial.leadingCoeff,linearElim_X_natDegree hc]
  cases i using Fin.cases
  · rw [linearElimHom_X_zero]; simp
  · rw [linearElimHom_X_succ]; simp

theorem linearElim_monomial {n : ℕ} {c : RealCoords (n+1)} (hc : ∀ i,c i≠0)
    (m : Fin (n+1)→₀ ℕ) {a : ℂ} (ha : a≠0) :
    (linearElimHom c (MvPolynomial.monomial m a)).natDegree=m.degree ∧
    (linearElimHom c (MvPolynomial.monomial m a)).leadingCoeff=
      MvPolynomial.C (a*∏ i : Fin (n+1),(c i:ℂ)^m i) := by
  have hn : ∀ i : Fin (n+1), linearElimHom c (MvPolynomial.X i)≠0 := by
    intro i h
    have hdeg := linearElim_X_natDegree hc i
    rw [h] at hdeg
    simp at hdeg
  have hC : linearElimHom c (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by simp [linearElimHom,linearSubst]
  rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype]
  simp only [map_mul,map_prod,map_pow,hC]
  constructor
  · rw [Polynomial.natDegree_mul (by simp [ha]) (Finset.prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (hn i))),
      Polynomial.natDegree_C,zero_add,Polynomial.natDegree_prod _ _ (fun i _=>pow_ne_zero _ (hn i))]
    simp only [Polynomial.natDegree_pow,linearElim_X_natDegree hc,mul_one]
    change (∑ i,m i)=m.sum (fun _ e=>e)
    rw [Finsupp.sum_fintype _ _ (fun _=>rfl)]
  · simp only [Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C,Polynomial.leadingCoeff_prod,
      Polynomial.leadingCoeff_pow,map_mul,map_prod,map_pow]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [linearElim_X_leadingCoeff hc]
  · exact fun _=>pow_zero _

/-- The true coefficient of highest total degree in the linear elimination
polynomial is independent of all remaining coordinates and equals the top
homogeneous form evaluated at the real direction. -/
theorem linearElim_top {n : ℕ} {p : CoordRing (n+1)} {c : RealCoords (n+1)}
    (hc : ∀ i,c i≠0) (h : MvPolynomial.eval (realEmbed c) (homogeneousComponent p.totalDegree p)≠0) :
    (linearElimHom c p).natDegree=p.totalDegree ∧ (linearElimHom c p).leadingCoeff=MvPolynomial.C
      (MvPolynomial.eval (realEmbed c) (homogeneousComponent p.totalDegree p)) := by
  classical
  let d := p.totalDegree
  let R := linearElimHom c p
  have he : R=∑ m∈p.support,linearElimHom c (MvPolynomial.monomial m (p.coeff m)) := by
    rw [←map_sum,p.support_sum_monomial_coeff]
  have hb : ∀ m∈p.support,(linearElimHom c (MvPolynomial.monomial m (p.coeff m))).natDegree≤d := by
    intro m hm
    rw [(linearElim_monomial hc m (mem_support_iff.mp hm)).1]
    exact le_totalDegree hm
  have hR : R.natDegree≤d := by
    rw [he]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ hb
  have hcoeff : R.coeff d=MvPolynomial.C
      (MvPolynomial.eval (realEmbed c) (homogeneousComponent d p)) := by
    rw [he,Polynomial.finsetSum_coeff,homogeneousComponent_apply,map_sum,map_sum]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    have hmdeg : m.degree≤d := le_totalDegree hm
    have hmono := linearElim_monomial hc m (mem_support_iff.mp hm)
    by_cases hed : m.degree=d
    · rw [if_pos hed,←hed,←hmono.1,Polynomial.coeff_natDegree,hmono.2]
      rw [MvPolynomial.eval_monomial,Finsupp.prod_pow]
      rfl
    · rw [if_neg hed]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hmono.1.trans_lt (lt_of_le_of_ne hmdeg hed))]
  have hne : R.coeff d≠0 := by rw [hcoeff]; simp [h,d]
  have hdeg : R.natDegree=d := le_antisymm hR (Polynomial.le_natDegree_of_ne_zero hne)
  refine ⟨hdeg,?_⟩
  rw [Polynomial.leadingCoeff,hdeg,hcoeff]

theorem linearElim_leadingCoeff {n : ℕ} {p : CoordRing (n+1)} {c : RealCoords (n+1)}
    (hc : ∀ i,c i≠0) (h : MvPolynomial.eval (realEmbed c) (homogeneousComponent p.totalDegree p)≠0) :
    (linearElimHom c p).leadingCoeff=MvPolynomial.C
      (MvPolynomial.eval (realEmbed c) (homogeneousComponent p.totalDegree p)) := (linearElim_top hc h).2

/-- One elimination step. Its coordinate-polynomial description is the
genuine projection along a real direction with nonzero first coordinate. -/
def linearElimEquiv {n : ℕ} (c : RealCoords (n+1)) (hc : c 0≠0) :
    CoordRing (n+1) ≃ₐ[ℂ] Polynomial (CoordRing n) :=
  (linearSubstEquiv c hc).trans (MvPolynomial.finSuccEquiv ℂ n)

theorem linearElimEquiv_apply {n : ℕ} (c : RealCoords (n+1)) (hc : c 0≠0) (p : CoordRing (n+1)) :
    linearElimEquiv c hc p=linearElimHom c p := rfl

def linearElimIdeal {n : ℕ} (I : Ideal (CoordRing (n+1))) (c : RealCoords (n+1)) (hc : c 0≠0) :
    Ideal (Polynomial (CoordRing n)) := I.map (linearElimEquiv c hc)

def linearElimQuotientEquiv {n : ℕ} (I : Ideal (CoordRing (n+1))) (c : RealCoords (n+1)) (hc : c 0≠0) :
    (Polynomial (CoordRing n) ⧸ linearElimIdeal I c hc) ≃ₐ[ℂ] (CoordRing (n+1) ⧸ I) :=
  Ideal.quotientEquivAlg (linearElimIdeal I c hc) I (linearElimEquiv c hc).symm (by
    unfold linearElimIdeal
    symm
    exact Ideal.map_of_equiv (I:=I) (linearElimEquiv c hc).toRingEquiv)

def linearElimBaseHom {n : ℕ} (I : Ideal (CoordRing (n+1))) (c : RealCoords (n+1)) (hc : c 0≠0) :
    CoordRing n →ₐ[CoordRing n] (Polynomial (CoordRing n) ⧸ linearElimIdeal I c hc) :=
  (Ideal.Quotient.mkₐ (CoordRing n) (linearElimIdeal I c hc)).comp
    (Algebra.ofId (CoordRing n) (Polynomial (CoordRing n)))

def linearElimStep {n : ℕ} (I : Ideal (CoordRing (n+1))) (c : RealCoords (n+1)) (hc : c 0≠0) :
    CoordRing n →ₐ[ℂ] (CoordRing (n+1) ⧸ I) :=
  (linearElimQuotientEquiv I c hc).toAlgHom.comp ((linearElimBaseHom I c hc).restrictScalars ℂ)

theorem linearElimStep_integral {n : ℕ} {I : Ideal (CoordRing (n+1))} {p : CoordRing (n+1)}
    (hp : p∈I) {c : RealCoords (n+1)} (hc : ∀ i,c i≠0)
    (h : MvPolynomial.eval (realEmbed c) (homogeneousComponent p.totalDegree p)≠0) :
    (linearElimStep I c (hc 0)).IsIntegral := by
  have hunit : IsUnit ((linearElimEquiv c (hc 0)) p).leadingCoeff := by
    rw [linearElimEquiv_apply,linearElim_leadingCoeff hc h]
    exact h.isUnit.map MvPolynomial.C
  have hmem : (linearElimEquiv c (hc 0)) p∈linearElimIdeal I c (hc 0) :=
    Ideal.mem_map_of_mem _ hp
  have hb : (linearElimBaseHom I c (hc 0)).IsIntegral := by
    exact (Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hunit).quotient_isIntegral
      (Submodule.smul_of_tower_mem _ hunit.unit⁻¹.val hmem)
  let F:=((linearElimBaseHom I c (hc 0)).restrictScalars ℂ).toRingHom
  let G:=(linearElimQuotientEquiv I c (hc 0)).toAlgHom.toRingHom
  have hF:F.IsIntegral:=hb
  have hGS:Function.Surjective G:=by
    intro x
    obtain ⟨y,hy⟩:=(linearElimQuotientEquiv I c (hc 0)).surjective x
    exact ⟨y,hy⟩
  change (G.comp F).IsIntegral
  intro x
  obtain ⟨y,hy⟩:=hGS x
  obtain ⟨q,hq,hzero⟩:=hF y
  refine ⟨q,hq,?_⟩
  rw [←hy,←Polynomial.hom_eval₂ (p:=q) (f:=F) (g:=G) y,hzero,map_zero]

theorem linearElimEquiv_symm_C_X {n : ℕ} (c : RealCoords (n+1)) (hc : c 0≠0) (i : Fin n) :
    (linearElimEquiv c hc).symm (Polynomial.C (MvPolynomial.X i))=
      MvPolynomial.X i.succ-MvPolynomial.C ((c i.succ:ℂ)/(c 0:ℂ))*MvPolynomial.X 0 := by
  change (linearSubstEquiv c hc).symm ((MvPolynomial.finSuccEquiv ℂ n).symm (Polynomial.C (MvPolynomial.X i)))=_
  rw [show (MvPolynomial.finSuccEquiv ℂ n).symm (Polynomial.C (MvPolynomial.X i))=MvPolynomial.X i.succ from
    (AlgEquiv.symm_apply_eq _).2 MvPolynomial.finSuccEquiv_X_succ.symm]
  change linearSubstInv c (MvPolynomial.X i.succ)=_
  simp [linearSubstInv]

theorem linearElimStep_X {n : ℕ} (I : Ideal (CoordRing (n+1))) (c : RealCoords (n+1)) (hc : c 0≠0) (i : Fin n) :
    linearElimStep I c hc (MvPolynomial.X i)=Ideal.Quotient.mk I
      (MvPolynomial.X i.succ-MvPolynomial.C ((c i.succ:ℂ)/(c 0:ℂ))*MvPolynomial.X 0) := by
  change (linearElimQuotientEquiv I c hc)
    (Ideal.Quotient.mk (linearElimIdeal I c hc) (Polynomial.C (MvPolynomial.X i)))=_
  change Ideal.Quotient.mk I ((linearElimEquiv c hc).symm (Polynomial.C (MvPolynomial.X i)))=_
  rw [linearElimEquiv_symm_C_X]


def realLinearForm {n : ℕ} (a : RealCoords n) : CoordRing n :=
  ∑ i : Fin n,MvPolynomial.C ((a i):ℂ)*MvPolynomial.X i

theorem realLinearForm_eval {n : ℕ} (a : RealCoords n) (z : ComplexCoords n) :
    MvPolynomial.eval z (realLinearForm a)=∑ i : Fin n,(a i:ℂ)*z i := by
  simp [realLinearForm]

theorem realLinearForm_basis {n : ℕ} (i : Fin n) :
    realLinearForm (fun j=>if j=i then 1 else 0)=MvPolynomial.X i := by
  classical
  unfold realLinearForm
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hne; simp [hne]
  · simp

def elimLiftRow {n : ℕ} (c : RealCoords (n+1)) (a : RealCoords n) : RealCoords (n+1) :=
  Fin.cons (-∑ j : Fin n,a j*c j.succ/c 0) a

theorem linearElimStep_form {n : ℕ} (I : Ideal (CoordRing (n+1))) (c : RealCoords (n+1)) (hc : c 0≠0)
    (a : RealCoords n) :
    linearElimStep I c hc (realLinearForm a)=Ideal.Quotient.mk I (realLinearForm (elimLiftRow c a)) := by
  unfold realLinearForm
  have hC (z : ℂ) : linearElimStep I c hc (MvPolynomial.C z)=Ideal.Quotient.mk I (MvPolynomial.C z) := by rw [MvPolynomial.algHom_C]; rfl
  simp only [map_sum,map_mul,hC,linearElimStep_X]
  simp only [←map_mul,←map_sum]
  congr 1
  rw [Fin.sum_univ_succ]
  simp only [elimLiftRow,Fin.cons_zero,Fin.cons_succ]
  push_cast
  simp_rw [mul_sub,←mul_assoc,←map_mul]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul,←map_sum, map_neg]
  have he : (∑ x : Fin n,(a x:ℂ)*((c x.succ:ℂ)/(c 0:ℂ)))=
      ∑ x : Fin n,(a x:ℂ)*(c x.succ:ℂ)/(c 0:ℂ) := by
    apply Finset.sum_congr rfl
    intro x hx
    ring
  rw [he]
  ring


end
end R163.Actual

end

/-! ## R163.ActualLinearNoether -/

@[expose] public section

namespace R163.Actual
open Set MvPolynomial Polynomial Ideal RingHom
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

/-- Linear Noether normalization, all coefficient rows real. This is the
algebraic statement before the geometric projection and dimension checks. -/
theorem exists_real_linear_integral_inj {n : ℕ} (I : Ideal (CoordRing n)) (hi : I≠⊤) :
    ∃ s≤n, ∃ (g : CoordRing s →ₐ[ℂ] (CoordRing n ⧸ I)) (M : Fin s→RealCoords n),
      Function.Injective g ∧ g.IsIntegral ∧
      ∀ i, g (MvPolynomial.X i)=Ideal.Quotient.mk I (realLinearForm (M i)) := by
  induction n with
  | zero =>
    refine ⟨0,le_rfl,Ideal.Quotient.mkₐ ℂ I,fun i=>Fin.elim0 i,?_,
      isIntegral_of_surjective _ (Ideal.Quotient.mkₐ_surjective ℂ I),fun i=>Fin.elim0 i⟩
    intro a b hab
    rw [Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq] at hab
    by_contra neq
    have eq := MvPolynomial.eq_C_of_isEmpty (a-b)
    have ne : (a-b).coeff 0≠0 := by
      intro h; apply sub_ne_zero_of_ne neq; rw [eq,h,map_zero]
    obtain ⟨c,_,eqr⟩ := isUnit_iff_exists.mp ne.isUnit
    have hone : c•(a-b)=1 := by
      rw [MvPolynomial.smul_eq_C_mul,eq,←RingHom.map_mul,eqr,MvPolynomial.C_1]
    exact hi ((Ideal.eq_top_iff_one I).mpr (hone ▸ I.smul_of_tower_mem c hab))
  | succ n ih =>
    by_cases hz : I=0
    · have hj := (Ideal.Quotient.mk_bijective_iff_eq_bot I).mpr hz
      refine ⟨n+1,le_rfl,Ideal.Quotient.mkₐ ℂ I,fun i j=>if j=i then 1 else 0,hj.1,
        isIntegral_of_surjective _ hj.2,?_⟩
      intro i
      rw [realLinearForm_basis]
      rfl
    obtain ⟨p,hp,hpn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
    obtain ⟨c,hc,htop⟩ := exists_real_linear_direction hpn
    let f := linearElimStep I c (hc 0)
    let φ := Ideal.kerLiftAlg f
    have hfi : f.IsIntegral := linearElimStep_integral hp hc htop
    haveI : Nontrivial (CoordRing (n+1) ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hi
    obtain ⟨s,hs,g,M,hgi,hgint,hM⟩ := ih f.ker (RingHom.ker_ne_top f.toRingHom)
    have hcomp : φ.comp (Ideal.Quotient.mkₐ ℂ f.ker)=f := by
      apply AlgHom.ext
      intro a
      simp [φ,Ideal.kerLiftAlg_mk]
    have hφinj : Function.Injective φ := Ideal.kerLiftAlg_injective f
    have hφint : φ.IsIntegral := by
      have hcint : (φ.comp (Ideal.Quotient.mkₐ ℂ f.ker)).IsIntegral := by rw [hcomp]; exact hfi
      exact hcint.tower_top (Ideal.Quotient.mkₐ ℂ f.ker).toRingHom φ.toRingHom
    have hj : Function.Injective (φ.comp g) := hφinj.comp hgi
    have hjint : (φ.comp g).IsIntegral := hgint.trans g.toRingHom φ.toRingHom hφint
    refine ⟨s,by omega,φ.comp g,fun i=>elimLiftRow c (M i),hj,hjint,?_⟩
    intro i
    rw [AlgHom.comp_apply,hM]
    change φ ((Ideal.Quotient.mkₐ ℂ f.ker) (realLinearForm (M i)))=_
    rw [←AlgHom.comp_apply,hcomp]
    exact linearElimStep_form I c (hc 0) (M i)


end
end R163.Actual

end

/-! ## R163.ActualDimension -/

@[expose] public section

/-! Exact polynomial Krull dimension from the linear monic elimination.
The bundled pin only supplies the polynomial dimension lower bound.
The upper bound is proved by integral incomparability and real linear
elimination of a nonzero element of the second prime in each chain. -/
namespace R163.Actual
open Set MvPolynomial Ideal RingHom Order
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem integral_comap_strictMono {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.IsIntegral) :
    StrictMono (PrimeSpectrum.comap f) := by
  letI := f.toAlgebra
  letI : Algebra.IsIntegral R S := ⟨hf⟩
  intro P Q hpq
  have h : P.asIdeal<Q.asIdeal := hpq
  obtain ⟨x,hxQ,hxP⟩ := SetLike.lt_iff_le_and_exists.mp h |>.2
  letI : P.asIdeal.IsPrime := P.isPrime
  exact Ideal.comap_lt_comap_of_integral_mem_sdiff h.le ⟨hxQ,hxP⟩ (hf x)

theorem actual_ringKrullDim_le_of_integral {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.IsIntegral) :
    ringKrullDim S≤ringKrullDim R :=
  Order.krullDim_le_of_strictMono _ (integral_comap_strictMono f hf)

theorem actual_ringKrullDim_ge_of_integral_injective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.IsIntegral) (hi : Function.Injective f) : ringKrullDim R≤ringKrullDim S := by
  letI := f.toAlgebra
  letI : Algebra.IsIntegral R S := ⟨hf⟩
  have hlift : ∀ p : LTSeries (PrimeSpectrum R), ∃ q : LTSeries (PrimeSpectrum S),
      q.length=p.length∧PrimeSpectrum.comap f q.last=p.last := by
    intro p
    induction p using RelSeries.inductionOn' with
    | singleton P =>
      letI : P.asIdeal.IsPrime := P.isPrime
      have hker : Ideal.comap f (⊥ : Ideal S) ≤ P.asIdeal := by
        rw [←RingHom.ker_eq_comap_bot,(RingHom.injective_iff_ker_eq_bot f).1 hi]
        exact bot_le
      obtain ⟨Q,hQ,hQp,hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P.asIdeal (⊥ : Ideal S) hker
      refine ⟨RelSeries.singleton _ ⟨Q,hQp⟩,rfl,?_⟩
      exact PrimeSpectrum.ext_iff.mpr hQc
    | snoc p P hP ih =>
      obtain ⟨q,hq,hql⟩ := ih
      letI : P.asIdeal.IsPrime := P.isPrime
      letI : q.last.asIdeal.IsPrime := q.last.isPrime
      have he : Ideal.comap f q.last.asIdeal=p.last.asIdeal := congrArg PrimeSpectrum.asIdeal hql
      obtain ⟨Q,hQ,hQp,hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime
        P.asIdeal q.last.asIdeal (by change Ideal.comap f q.last.asIdeal≤P.asIdeal; rw [he]; exact hP.le)
      let Q' : PrimeSpectrum S := ⟨Q,hQp⟩
      have hlt : q.last<Q' := by
        apply lt_of_le_of_ne hQ
        intro h
        have h' := congrArg (Ideal.comap f) h
        rw [he,show Ideal.comap f Q=P.asIdeal from hQc] at h'
        exact hP.ne (PrimeSpectrum.ext_iff.mpr h')
      refine ⟨q.snoc Q' hlt,?_,?_⟩
      · simp [hq]
      · rw [RelSeries.last_snoc,RelSeries.last_snoc]
        exact PrimeSpectrum.ext_iff.mpr hQc
  unfold ringKrullDim Order.krullDim
  apply iSup_le
  intro p
  obtain ⟨q,hq,hql⟩ := hlift p
  rw [←hq]
  exact le_sSup ⟨q,rfl⟩

theorem actual_integral_injective_dimension {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.IsIntegral) (hi : Function.Injective f) :
    ringKrullDim S=ringKrullDim R :=
  le_antisymm (actual_ringKrullDim_le_of_integral f hf)
    (actual_ringKrullDim_ge_of_integral_injective f hf hi)

/-- Lift an increasing prime chain in the interval over an ideal to the
quotient spectrum, preserving its exact length. -/
theorem quotient_chain_lift {R : Type*} [CommRing R] (I : Ideal R)
    (p : LTSeries (PrimeSpectrum R)) (hp : I≤p.head.asIdeal) :
    ∃ q : LTSeries (PrimeSpectrum (R⧸I)),q.length=p.length := by
  let f := Ideal.Quotient.mk I
  have hall (i : Fin (p.length+1)) : I≤(p i).asIdeal := hp.trans (show p.head≤p i from p.monotone (Fin.zero_le i))
  let lift (i : Fin (p.length+1)) : PrimeSpectrum (R⧸I) :=
    letI := (p i).isPrime
    ⟨(p i).asIdeal.map f,Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hall i)⟩
  have hmap (i : Fin (p.length+1)) : Ideal.comap f (lift i).asIdeal=(p i).asIdeal := by
    change Ideal.comap f ((p i).asIdeal.map f)=(p i).asIdeal
    rw [Ideal.comap_map_of_surjective f Ideal.Quotient.mk_surjective,←RingHom.ker_eq_comap_bot]
    change (p i).asIdeal⊔RingHom.ker (Ideal.Quotient.mk I)=(p i).asIdeal
    rw [Ideal.mk_ker,sup_eq_left.mpr (hall i)]
  refine ⟨⟨p.length,lift,?_⟩,rfl⟩
  intro i
  change lift i.castSucc < lift i.succ
  apply lt_of_le_of_ne
  · exact Ideal.map_mono (show (p i.castSucc).asIdeal≤(p i.succ).asIdeal from (p.step i).le)
  · intro h
    have h' := congrArg (fun z : PrimeSpectrum (R⧸I)=>Ideal.comap f z.asIdeal) h
    change Ideal.comap f (lift i.castSucc).asIdeal=Ideal.comap f (lift i.succ).asIdeal at h'
    rw [hmap,hmap] at h'
    exact (p.step i).ne (PrimeSpectrum.ext_iff.mpr h')

theorem actual_polynomial_krullDim (n : ℕ) : ringKrullDim (CoordRing n)=(n:WithBot ℕ∞) := by
  induction n with
  | zero =>
    rw [ringKrullDim_mvPolynomial_of_isEmpty,ringKrullDim_eq_zero_of_field,Nat.cast_zero]
  | succ n ih =>
    apply le_antisymm
    · apply ENat.WithBot.lt_add_one_iff.mp
      rw [←Nat.cast_succ]
      rw [show ringKrullDim (CoordRing (n+1))=Order.krullDim (PrimeSpectrum (CoordRing (n+1))) from rfl,
        Order.krullDim_lt_coe_iff]
      intro p
      by_cases hzero : p.length=0
      · omega
      let t := p.tail hzero
      let P := t.head.asIdeal
      have hP : P≠⊥ := by
        have ht : p.head<t.head := by
          exact p.step ⟨0,Nat.pos_of_ne_zero hzero⟩
        intro hz
        exact not_lt_of_ge (show t.head≤p.head from by change P≤p.head.asIdeal; rw [hz]; exact bot_le) ht
      obtain ⟨a,ha,hane⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
      obtain ⟨c,hc,htop⟩ := exists_real_linear_direction hane
      have hdim := actual_ringKrullDim_le_of_integral (linearElimStep P c (hc 0)).toRingHom
        (linearElimStep_integral ha hc htop)
      rw [ih] at hdim
      obtain ⟨q,hq⟩ := quotient_chain_lift P t le_rfl
      have H := (q.length_le_krullDim.trans hdim)
      rw [hq] at H
      have H' : t.length≤n := by exact_mod_cast H
      change p.length-1≤n at H'
      omega
    · have H := ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial (R:=ℂ) (Fin (n+1))
      rw [ringKrullDim_eq_zero_of_field,Nat.card_eq_fintype_card,Fintype.card_fin,zero_add] at H
      exact H

end
end R163.Actual

end

/-! ## R163.ActualProjection -/

@[expose] public section

/-! The full real-compatible linear projection bridge for actual
irreducible algebraic sets. Integrality provides finite fibers and
lying-over gives surjectivity. Exact dimension is the proved Krull
dimension theorem, and the original affine degree budget controls
each finite fiber. -/
namespace R163.Actual
open Set MvPolynomial Polynomial Ideal RingHom
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def complexMatrixProjection {n s : ℕ} (M : Fin s→RealCoords n) :
    ComplexCoords n →ₗ[ℂ] ComplexCoords s where
  toFun x i := ∑ j : Fin n,(M i j:ℂ)*x j
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' r x := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj; ring

def realMatrixProjection {n s : ℕ} (M : Fin s→RealCoords n) :
    RealCoords n →ₗ[ℝ] RealCoords s where
  toFun x i := ∑ j : Fin n,M i j*x j
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' r x := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj; ring

theorem matrixProjection_real_compatible {n s : ℕ} (M : Fin s→RealCoords n) (x : RealCoords n) :
    complexMatrixProjection M (realEmbed x)=realEmbed (realMatrixProjection M x) := by
  funext i
  change (∑ j : Fin n,(M i j:ℂ)*(x j:ℂ))=((∑ j : Fin n,M i j*x j :ℝ):ℂ)
  push_cast
  rfl

def evaluationOnVariety {n : ℕ} (V : Set (ComplexCoords n)) (x : ComplexCoords n) (hx : x∈V) :
    (CoordRing n ⧸ MvPolynomial.vanishingIdeal ℂ V) →+* ℂ :=
  Ideal.Quotient.lift _ (MvPolynomial.eval x) (fun p hp=>hp x hx)

theorem evaluationOnVariety_mk {n : ℕ} {V : Set (ComplexCoords n)} {x : ComplexCoords n} (hx : x∈V) (p : CoordRing n) :
    evaluationOnVariety V x hx (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℂ V) p)=MvPolynomial.eval x p := rfl

theorem normalization_eval {n s : ℕ} {V : Set (ComplexCoords n)}
    (g : CoordRing s→ₐ[ℂ] (CoordRing n ⧸ MvPolynomial.vanishingIdeal ℂ V)) (M : Fin s→RealCoords n)
    (hg : ∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)))
    {x : ComplexCoords n} (hx : x∈V) :
    (evaluationOnVariety V x hx).comp g.toRingHom=MvPolynomial.eval (complexMatrixProjection M x) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change evaluationOnVariety V x hx (g (MvPolynomial.C a))=_
    rw [MvPolynomial.algHom_C]
    change evaluationOnVariety V x hx (Ideal.Quotient.mk _ (MvPolynomial.C a))=_
    rw [evaluationOnVariety_mk,MvPolynomial.eval_C,MvPolynomial.eval_C]
  · intro i
    change evaluationOnVariety V x hx (g (MvPolynomial.X i))=_
    rw [hg,evaluationOnVariety_mk,realLinearForm_eval,MvPolynomial.eval_X]
    rfl

theorem linearNormalization_finite_fibers {n s : ℕ} {V : Set (ComplexCoords n)}
    (g : CoordRing s→ₐ[ℂ] (CoordRing n ⧸ MvPolynomial.vanishingIdeal ℂ V)) (M : Fin s→RealCoords n)
    (hg : ∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)))
    (hi : g.IsIntegral) (z : ComplexCoords s) :
    (V∩(complexMatrixProjection M) ⁻¹' {z}).Finite := by
  classical
  choose p hpm hp using fun i : Fin n=>hi (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℂ V) (MvPolynomial.X i))
  let P : Fin n→Polynomial ℂ := fun i=>(p i).map (MvPolynomial.eval z)
  have hP : ∀ i,(P i).Monic := fun i=>(hpm i).map _
  have hfinite : (univ.pi (fun i=>{r : ℂ | Polynomial.IsRoot (P i) r})).Finite :=
    Set.Finite.pi fun i=>Polynomial.finite_setOf_isRoot (hP i).ne_zero
  apply hfinite.subset
  intro x hx
  apply Set.mem_pi.mpr
  intro i hi
  let e := evaluationOnVariety V x hx.1
  have he := normalization_eval g M hg hx.1
  have hxe : e (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℂ V) (MvPolynomial.X i))=x i := by
    rw [evaluationOnVariety_mk,MvPolynomial.eval_X]
  have h := congrArg e (hp i)
  rw [map_zero] at h
  have hcomp : e.comp g.toRingHom=MvPolynomial.eval z := by
    rw [he,show complexMatrixProjection M x=z from hx.2]
  change Polynomial.eval (x i) (P i)=0
  dsimp only [P]
  rw [Polynomial.eval_map,←hcomp,←hxe,←Polynomial.eval₂_map,Polynomial.eval₂_hom,Polynomial.eval_map]
  exact h

theorem linearNormalization_surjective {n s : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsAlgebraic V)
    (g : CoordRing s→ₐ[ℂ] (CoordRing n ⧸ MvPolynomial.vanishingIdeal ℂ V)) (M : Fin s→RealCoords n)
    (hg : ∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)))
    (hi : g.IsIntegral) (hj : Function.Injective g) :
    (complexMatrixProjection M) '' V=univ := by
  apply eq_univ_of_forall
  intro z
  let I := MvPolynomial.vanishingIdeal ℂ V
  let f := g.toRingHom
  letI := f.toAlgebra
  letI : Algebra.IsIntegral (CoordRing s) (CoordRing n ⧸ I) := ⟨hi⟩
  let m := MvPolynomial.vanishingIdeal ℂ ({z}:Set (ComplexCoords s))
  letI : m.IsMaximal := inferInstance
  have hk : RingHom.ker f ≤ m := by rw [(RingHom.injective_iff_ker_eq_bot f).1 hj]; exact bot_le
  obtain ⟨Q,hQ,hQc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m (show RingHom.ker (algebraMap (CoordRing s) (CoordRing n⧸I)) ≤ m from hk)
  letI : Q.IsMaximal := hQ
  let Q' := Ideal.comap (Ideal.Quotient.mk I) Q
  have hQ' : Q'.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨x,hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hQ'
  have hxV : x∈V := by
    rw [hV]
    intro p hp
    have hpQ : p∈Q' := by change Ideal.Quotient.mk I p∈Q; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]; exact Q.zero_mem
    rw [hx,mem_complex_point_ideal] at hpQ
    exact hpQ
  refine ⟨x,hxV,?_⟩
  funext i
  have hmem : MvPolynomial.X i-MvPolynomial.C (z i)∈m := by
    rw [mem_complex_point_ideal]
    simp
  have hmem' : f (MvPolynomial.X i-MvPolynomial.C (z i))∈Q := by
    change MvPolynomial.X i-MvPolynomial.C (z i)∈Ideal.comap f Q
    change Ideal.comap f Q=m at hQc
    rwa [hQc]
  have hconst : g (MvPolynomial.C (z i))=Ideal.Quotient.mk I (MvPolynomial.C (z i)) := by
    rw [MvPolynomial.algHom_C]
    rfl
  have hmem'' : realLinearForm (M i)-MvPolynomial.C (z i)∈Q' := by
    change Ideal.Quotient.mk I _∈Q
    change g (MvPolynomial.X i-MvPolynomial.C (z i))∈Q at hmem'
    rw [map_sub,hg,hconst,←map_sub] at hmem'
    exact hmem'
  rw [hx,mem_complex_point_ideal,map_sub,realLinearForm_eval,MvPolynomial.eval_C,sub_eq_zero] at hmem''
  exact hmem''

/-- Full geometry bridge used by R163. The exact dimension of the actual
complex coordinate quotient determines the target, and each fiber has
at most B complex points by the affine degree budget. -/
theorem actual_realProjectionBridge (n : ℕ) : RealProjectionBridge n := by
  intro k B V hV hp hl
  let I := MvPolynomial.vanishingIdeal ℂ V
  have hi : I≠⊤ := hV.1.2.ne_top
  obtain ⟨s,hs,g,M,hgi,hgint,hM⟩ := exists_real_linear_integral_inj I hi
  have hd := actual_integral_injective_dimension g.toRingHom hgint hgi
  rw [actual_polynomial_krullDim] at hd
  change complexDimension V=(s:WithBot ℕ∞) at hd
  have he : k=s := by
    rw [hV.2.1] at hd
    exact_mod_cast hd
  subst s
  let π := LinearMap.toContinuousLinearMap (realMatrixProjection M)
  let πC := complexMatrixProjection M
  refine ⟨π,πC,matrixProjection_real_compatible M,
    linearNormalization_surjective hV.1.1 g M hM hgint hgi,?_⟩
  intro z
  have hf := linearNormalization_finite_fibers g M hM hgint z
  exact ⟨hf,hV.2.2.2 πC z hf⟩

end
end R163.Actual

namespace R163.Actual
/-- Remaining geometry after the full projection has been discharged.
No projection assumption is retained by the new main wrappers. -/
structure RemainingGeometryBridges (n : ℕ) where
  C : ℝ
  C_pos : 0<C
  bezout : CurveBezout n
  partition : PolynomialPartitionBridge n C
  equations : LowDegreeEquationBridge n
  wall : WallDegreeBridge n
  components : ComponentCountBridge n C

noncomputable def RemainingGeometryBridges.completeProjection {n : ℕ} (G : RemainingGeometryBridges n) :
    GeometryBridges n :=
  ⟨G.C,G.C_pos,G.bezout,actual_realProjectionBridge n,G.partition,G.equations,G.wall,G.components⟩

end R163.Actual

end

/-! ## R163.ActualHypersurface -/

@[expose] public section

namespace R163.Actual
open Set MvPolynomial Ideal RingHom Polynomial
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- Any nonzero proper ideal in n+1 complex coordinates has quotient
dimension at most n, by actual linear monic elimination. -/
theorem quotient_nonzero_dimension_le {n : ℕ} {I : Ideal (CoordRing (n+1))} (hI : I≠⊥) :
    ringKrullDim (CoordRing (n+1)⧸I)≤(n:WithBot ℕ∞) := by
  obtain ⟨p,hp,hpn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨c,hc,htop⟩ := exists_real_linear_direction hpn
  have H := actual_ringKrullDim_le_of_integral (linearElimStep I c (hc 0)).toRingHom
    (linearElimStep_integral hp hc htop)
  rw [actual_polynomial_krullDim] at H
  exact H

/-- Strict quotient of a genuine prime ideal adds at least one to the
Krull dimension, without assumptions on heights or generic points. -/
theorem strict_prime_quotient_drop {n : ℕ} {I J : Ideal (CoordRing n)}
    (hI : I.IsPrime) (hIJ : I<J) :
    ringKrullDim (CoordRing n⧸J)+1≤ringKrullDim (CoordRing n⧸I) := by
  obtain ⟨p,hpJ,hpI⟩ := (SetLike.lt_iff_le_and_exists.mp hIJ).2
  letI : I.IsPrime := hI
  letI : IsDomain (CoordRing n⧸I) := Ideal.Quotient.isDomain I
  let q := Ideal.Quotient.factor hIJ.le
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk I a,rfl⟩
  have hpn : Ideal.Quotient.mk I p≠0 := fun h=>hpI (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hpq : q (Ideal.Quotient.mk I p)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hpJ
  exact ringKrullDim_succ_le_of_surjective q hq (mem_nonZeroDivisors_of_ne_zero hpn) hpq

/-- The actual affine codimension-one prime is principal with irreducible
generator. It follows without an unproved height/dimension formula. -/
theorem codim_one_prime_principal {n : ℕ} {I : Ideal (CoordRing (n+1))}
    (hI : I.IsPrime) (hd : ringKrullDim (CoordRing (n+1)⧸I)=(n:WithBot ℕ∞)) :
    ∃ p : CoordRing (n+1), Prime p ∧ I=Ideal.span {p} := by
  have hnez : I≠⊥ := by
    intro h
    have he := ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot (CoordRing (n+1)))
    rw [actual_polynomial_krullDim] at he
    rw [h,he] at hd
    have hbad : n+1=n := by exact_mod_cast hd
    omega
  obtain ⟨p,hp,hpp⟩ := hI.exists_mem_prime_of_ne_bot hnez
  let J : Ideal (CoordRing (n+1)) := Ideal.span {p}
  have hJ : J.IsPrime := (Ideal.span_singleton_prime hpp.ne_zero).2 hpp
  have hJI : J≤I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp)
  refine ⟨p,hpp,?_⟩
  change I=J
  by_contra hne
  have hnJ : J≠⊥ := by
    intro he
    have hp' : p∈J := Ideal.subset_span (mem_singleton p)
    rw [he,Ideal.mem_bot] at hp'
    exact hpp.ne_zero hp'
  have hdrop := strict_prime_quotient_drop hJ (lt_of_le_of_ne hJI (Ne.symm hne))
  have H := hdrop.trans (quotient_nonzero_dimension_le hnJ)
  rw [hd,←Nat.cast_succ] at H
  have H' : n+1≤n := by exact_mod_cast H
  omega
theorem integral_linear_image_eq_kernelZeroLocus {n s : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsAlgebraic V)
    (g : CoordRing s→ₐ[ℂ] (CoordRing n ⧸ MvPolynomial.vanishingIdeal ℂ V)) (M : Fin s→RealCoords n)
    (hg : ∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)))
    (hi : g.IsIntegral) :
    (complexMatrixProjection M) '' V=MvPolynomial.zeroLocus ℂ (RingHom.ker g.toRingHom) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩ p hp
    have h := normalization_eval g M hg hx
    change MvPolynomial.eval (complexMatrixProjection M x) p = 0
    rw [←h,RingHom.comp_apply]
    have hz : g p=0 := hp
    change evaluationOnVariety V x hx (g p)=0
    rw [hz,map_zero]
  intro z hz
  let I := MvPolynomial.vanishingIdeal ℂ V
  let f := g.toRingHom
  letI := f.toAlgebra
  letI : Algebra.IsIntegral (CoordRing s) (CoordRing n ⧸ I) := ⟨hi⟩
  let m := MvPolynomial.vanishingIdeal ℂ ({z}:Set (ComplexCoords s))
  letI : m.IsMaximal := inferInstance
  have hk : RingHom.ker f ≤ m := by
    intro p hp
    rw [mem_complex_point_ideal]
    exact hz p hp
  obtain ⟨Q,hQ,hQc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m (show RingHom.ker (algebraMap (CoordRing s) (CoordRing n⧸I)) ≤ m from hk)
  letI : Q.IsMaximal := hQ
  let Q' := Ideal.comap (Ideal.Quotient.mk I) Q
  have hQ' : Q'.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨x,hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hQ'
  have hxV : x∈V := by
    rw [hV]
    intro p hp
    have hpQ : p∈Q' := by change Ideal.Quotient.mk I p∈Q; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]; exact Q.zero_mem
    rw [hx,mem_complex_point_ideal] at hpQ
    exact hpQ
  refine ⟨x,hxV,?_⟩
  funext i
  have hmem : MvPolynomial.X i-MvPolynomial.C (z i)∈m := by
    rw [mem_complex_point_ideal]
    simp
  have hmem' : f (MvPolynomial.X i-MvPolynomial.C (z i))∈Q := by
    change MvPolynomial.X i-MvPolynomial.C (z i)∈Ideal.comap f Q
    change Ideal.comap f Q=m at hQc
    rwa [hQc]
  have hconst : g (MvPolynomial.C (z i))=Ideal.Quotient.mk I (MvPolynomial.C (z i)) := by
    rw [MvPolynomial.algHom_C]
    rfl
  have hmem'' : realLinearForm (M i)-MvPolynomial.C (z i)∈Q' := by
    change Ideal.Quotient.mk I _∈Q
    change g (MvPolynomial.X i-MvPolynomial.C (z i))∈Q at hmem'
    rw [map_sub,hg,hconst,←map_sub] at hmem'
    exact hmem'
  rw [hx,mem_complex_point_ideal,map_sub,realLinearForm_eval,MvPolynomial.eval_C,sub_eq_zero] at hmem''
  exact hmem''


/-- Extend the finite real-linear normalization by one real linear row.
Its image is an affine irreducible hypersurface (including the case of
a linear equation). Integrality of the original map is preserved. -/
theorem integral_extension_image_hypersurface {n k : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsIrreducibleAlgebraic V) (hd : complexDimension V=(k:WithBot ℕ∞))
    (g : CoordRing k→ₐ[ℂ] (CoordRing n⧸MvPolynomial.vanishingIdeal ℂ V)) (M : Fin k→RealCoords n)
    (hg : ∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)))
    (hi : g.IsIntegral) (a : RealCoords n) :
    ∃ p : CoordRing (k+1),Prime p∧(complexMatrixProjection (Fin.cons a M)) '' V={z | MvPolynomial.eval z p=0} := by
  let I := MvPolynomial.vanishingIdeal ℂ V
  letI : I.IsPrime := hV.2
  letI : IsDomain (CoordRing n⧸I) := Ideal.Quotient.isDomain I
  let W : Fin (k+1) → RealCoords n := Fin.cons a M
  let f : CoordRing (k+1)→ₐ[ℂ] (CoordRing n⧸I) := MvPolynomial.aeval (fun i=>Ideal.Quotient.mk I (realLinearForm (W i)))
  have hf (i : Fin (k+1)) : f (MvPolynomial.X i)=Ideal.Quotient.mk I (realLinearForm (W i)) := by simp [f]
  have hcomp : f.comp (MvPolynomial.rename (@Fin.succ k))=g := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,MvPolynomial.rename_X,hf,hg]
    rfl
  have hfi : f.IsIntegral := by
    have H : (f.comp (MvPolynomial.rename (@Fin.succ k))).IsIntegral := by rw [hcomp]; exact hi
    exact H.tower_top (MvPolynomial.rename (R:=ℂ) (@Fin.succ k)).toRingHom f.toRingHom
  let J := f.ker
  have hJ : J.IsPrime := by
    change (RingHom.ker f.toRingHom).IsPrime
    rw [RingHom.ker_eq_comap_bot]
    letI : (⊥ : Ideal (CoordRing n⧸I)).IsPrime := Ideal.isPrime_bot
    infer_instance
  let φ := Ideal.kerLiftAlg f
  have hφcomp : φ.comp (Ideal.Quotient.mkₐ ℂ J)=f := by
    apply AlgHom.ext
    intro x
    rfl
  have hφint : φ.IsIntegral := by
    have H : (φ.comp (Ideal.Quotient.mkₐ ℂ J)).IsIntegral := by rw [hφcomp]; exact hfi
    exact H.tower_top (Ideal.Quotient.mkₐ ℂ J).toRingHom φ.toRingHom
  have hd' := (actual_integral_injective_dimension φ.toRingHom hφint (Ideal.kerLiftAlg_injective f)).symm.trans hd
  obtain ⟨p,hp,hpJ⟩ := codim_one_prime_principal hJ hd'
  refine ⟨p,hp,?_⟩
  rw [integral_linear_image_eq_kernelZeroLocus hV.1 f W hf hfi,show RingHom.ker f.toRingHom=J from rfl,hpJ]
  ext x
  change x∈MvPolynomial.zeroLocus ℂ (Ideal.span {p})↔MvPolynomial.eval x p=0
  rw [complex_zeroLocus_span]
  simp


end
end R163.Actual

end
