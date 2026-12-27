module

public import Mathlib
public import Gilbert.Network

/-! # Branching degrees in the Gilbert–Steiner problem
Equivalence of the geometric and indexed graph models. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Classical Topology RealInnerProductSpace

namespace PalomarGilbertSteiner

/-- The ambient Euclidean space. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A finite directed network on geometric points, with a mass assigned to each edge.
Only values of the mass function on the edge set are used. -/
structure Flow (d : ℕ) where
  /-- Oriented edges, with the tail first. -/
  edges : Finset (Space d × Space d)
  /-- Flow carried by an oriented edge. -/
  mass : Space d × Space d → ℝ

variable {d n : ℕ}

/-- Positive masses on a simple graph without loops or opposite orientations. -/
def Valid (G : Flow d) : Prop :=
  ∀ e ∈ G.edges, e.1 ≠ e.2 ∧ (e.2, e.1) ∉ G.edges ∧ 0 < G.mass e

/-- The coefficient of the signed boundary measure at a given point. -/
def boundary (G : Flow d) (x : Space d) : ℝ :=
  ∑ e ∈ G.edges, ((if e.2 = x then G.mass e else 0) - (if e.1 = x then G.mass e else 0))

/-- The Gilbert cost at exponent p. -/
def cost (p : ℝ) (G : Flow d) : ℝ :=
  ∑ e ∈ G.edges, G.mass e ^ p * ‖e.1 - e.2‖

/-- Global minimality among all finite networks with the same signed boundary. -/
def Optimal (p : ℝ) (G : Flow d) : Prop :=
  Valid G ∧ ∀ F : Flow d, Valid F → boundary F = boundary G → cost p G ≤ cost p F

/-- The degree counts every incident edge once. -/
def degree (G : Flow d) (x : Space d) : ℕ :=
  (G.edges.filter fun e => e.1 = x ∨ e.2 = x).card

/-- The outgoing edges at a vertex. -/
def outgoing (G : Flow d) (x : Space d) : Finset (Space d × Space d) :=
  G.edges.filter fun e => e.1 = x

/-- A bound on the number of different outgoing masses and their largest ratio.
The value none removes the corresponding restriction. -/
def Restricted (H : Option ℕ) (R : Option ℝ) (G : Flow d) (x : Space d) : Prop :=
  let A := (outgoing G x).image G.mass
  (∀ h, H = some h → A.card ≤ h) ∧
  (∀ r, R = some r → ∀ a ∈ A, ∀ b ∈ A, a ≤ r * b)

/-- Allowed finite or unrestricted scale parameters. -/
def Allowed (H : Option ℕ) (R : Option ℝ) : Prop :=
  (∀ h, H = some h → 1 ≤ h) ∧ (∀ r, R = some r → 1 ≤ r)

/-- The possible degrees at a nonterminal branching vertex in any optimal flow. -/
def branchingDegrees (d : ℕ) (p : ℝ) : Set ℕ :=
  {k | 3 ≤ k ∧ ∃ (G : Flow d) (x : Space d), Optimal p G ∧
    boundary G x = 0 ∧ degree G x = k}

/-- A free star center has exactly one incoming edge and all other edges leave it. -/
def Center (G : Flow d) (x : Space d) : Prop :=
  3 ≤ degree G x ∧ boundary G x = 0 ∧
  ∃ s, (s, x) ∈ G.edges ∧ ∀ e ∈ G.edges, e = (s, x) ∨ e.1 = x

/-- Possible optimal star degrees with the source edge omitted, i.e. sink counts. -/
def sinkCounts (d : ℕ) (p : ℝ) (H : Option ℕ) (R : Option ℝ) : Set ℕ :=
  {k | ∃ (G : Flow d) (x : Space d), Optimal p G ∧ Center G x ∧
    Restricted H R G x ∧ degree G x = k + 1}

/-- Possible source degrees in any optimal network having only one negative atom. -/
def sourceDegrees (d : ℕ) (p : ℝ) (H : Option ℕ) (R : Option ℝ) : Set ℕ :=
  {k | ∃ (G : Flow d) (x : Space d), Optimal p G ∧ boundary G x < 0 ∧
    (∀ y, boundary G y < 0 → y = x) ∧ Restricted H R G x ∧ degree G x = k}

/-- An attained maximum in the interval from c times the scale to C times the scale. -/
def OrderBounds (c C scale : ℝ) (A : Set ℕ) : Prop :=
  ∃ k, IsGreatest A k ∧ c * scale ≤ (k : ℝ) ∧ (k : ℝ) ≤ C * scale

/-- The dimension factor d raised to the reciprocal of 2(1−p). -/
def D (d : ℕ) (p : ℝ) : ℝ := (d : ℝ) ^ (1 / (2 * (1 - p)))

/-- The effective number of mass scales in the asymptotic estimate. -/
def scaleCount (d : ℕ) (H : Option ℕ) (R : Option ℝ) : ℝ :=
  let z := Real.log d
  min z (min (H.elim z fun h => (h : ℝ)) (R.elim z fun r => 1 + Real.log r))

/-- Endpoints in tail-first order. -/
def endpoints (A : GS.Network d) (i : Fin A.n) : Space d × Space d :=
  (A.tail i, A.head i)

/-- Enumeration of the graph preserving every edge mass. -/
structure Encodes (G : Flow d) (A : GS.Network d) : Prop where
  /-- The enumerated edges form the entire graph. -/
  cover : G.edges = Finset.univ.image (endpoints A)
  /-- Each edge carries its assigned mass. -/
  mass : ∀ i, G.mass (endpoints A i) = A.mass i

/-- Simplicity forces injectivity of the enumeration. -/
lemma endpoints_injective (A : GS.Network d) : Function.Injective (endpoints A) := by
  intro i j h
  exact A.simple i j (Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)

/-- Forget the numbering of an indexed network. -/
lemma realizes_flow (A : GS.Network d) : ∃ G : Flow d, Encodes G A := by
  refine ⟨⟨Finset.univ.image (endpoints A),
    fun e => ∑ i, if endpoints A i = e then A.mass i else 0⟩,rfl,?_⟩
  intro i
  change (∑ j, if endpoints A j = endpoints A i then A.mass j else 0) = A.mass i
  simp [(endpoints_injective A).eq_iff]

/-- Number all edges of the finite graph without changing their orientation. -/
lemma realizes_network (G : Flow d) (hG : Valid G) : ∃ A : GS.Network d, Encodes G A := by
  let e := (Fintype.equivFin G.edges).symm
  let A : GS.Network d :=
    { n := Fintype.card G.edges
      tail := fun i => (e i).val.1
      head := fun i => (e i).val.2
      mass := fun i => G.mass (e i).val
      positive := fun i => (hG _ (e i).property).2.2
      loopless := fun i => (hG _ (e i).property).1
      simple := by
        intro i j h
        rcases h with ⟨ht,hh⟩ | ⟨ht,hh⟩
        · exact e.injective (Subtype.ext (Prod.ext ht hh))
        · have eq : ((e i).val.2,(e i).val.1) = (e j).val := Prod.ext hh ht
          apply False.elim
          apply (hG _ (e i).property).2.1
          rw [eq]
          exact (e j).property }
  refine ⟨A,?_,fun _ => rfl⟩
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := e.surjective ⟨z,hz⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩
  · intro hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact (e i).property

namespace Encodes
variable {G : Flow d} {A : GS.Network d} (h : Encodes G A)
include h

/-- An edge is present exactly when it has an index. -/
lemma mem (z : Space d × Space d) : z ∈ G.edges ↔ ∃ i, endpoints A i = z := by
  simp [h.cover]

/-- The oriented edge set of an indexed network is valid. -/
lemma valid : Valid G := by
  intro z hz
  obtain ⟨i,rfl⟩ := (h.mem z).mp hz
  refine ⟨A.loopless i,?_,by rw [h.mass]; exact A.positive i⟩
  intro hr
  obtain ⟨j,hj⟩ := (h.mem _).mp hr
  have h₁ : A.tail j = A.head i := congrArg Prod.fst hj
  have h₂ : A.head j = A.tail i := congrArg Prod.snd hj
  have eq := A.simple j i (Or.inr ⟨h₁,h₂⟩)
  subst j
  exact A.loopless i h₁

/-- Boundary coefficients agree at all points. -/
lemma boundary_eq (x : Space d) : boundary G x = A.boundary x := by
  unfold boundary GS.Network.boundary
  rw [h.cover, Finset.sum_image (endpoints_injective A).injOn]
  simp only [Finsupp.finsetSum_apply, Finsupp.sub_apply, Finsupp.single_apply, h.mass]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [endpoints]
  have hh : A.head i = x ↔ x = A.head i := eq_comm
  have ht : A.tail i = x ↔ x = A.tail i := eq_comm
  simp only [hh,ht]

/-- The cost does not depend on edge numbering. -/
lemma cost_eq (p : ℝ) : cost p G = A.cost p := by
  unfold cost GS.Network.cost
  rw [h.cover, Finset.sum_image (endpoints_injective A).injOn]
  apply Finset.sum_congr rfl
  intro i _
  rw [h.mass]
  exact congrArg (fun r => A.mass i ^ p * r) (norm_sub_rev (A.tail i) (A.head i))

/-- Global minimality against all competitors passes in both directions. -/
lemma optimal_iff (p : ℝ) : Optimal p G ↔ A.IsOptimal p := by
  constructor
  · intro hg B hB
    obtain ⟨F,hf⟩ := realizes_flow B
    rw [← h.cost_eq, ← hf.cost_eq]
    apply hg.2 F hf.valid
    funext x
    rw [hf.boundary_eq,h.boundary_eq,hB]
  · intro ha
    refine ⟨h.valid,?_⟩
    intro F hv hF
    obtain ⟨B,hb⟩ := realizes_network F hv
    rw [h.cost_eq,hb.cost_eq]
    apply ha B
    ext x
    rw [← hb.boundary_eq,← h.boundary_eq,hF]

/-- Incidence filters select exactly the same number of edges. -/
lemma degree_eq (x : Space d) : degree G x = A.degree x := by
  unfold degree GS.Network.degree
  rw [h.cover, Finset.filter_image, Finset.card_image_of_injective _ (endpoints_injective A)] <;> rfl

/-- The outgoing edge count is preserved. -/
lemma outgoing_eq (x : Space d) :
    (outgoing G x).card = (Finset.univ.filter fun j => A.tail j = x).card := by
  unfold outgoing
  rw [h.cover, Finset.filter_image, Finset.card_image_of_injective _ (endpoints_injective A)] <;> rfl

/-- Distinct outgoing mass values agree exactly. -/
lemma masses_eq (x : Space d) : (outgoing G x).image G.mass = A.outgoingMasses x := by
  unfold outgoing GS.Network.outgoingMasses
  rw [h.cover, Finset.filter_image, Finset.image_image]
  have hm : G.mass ∘ endpoints A = A.mass := funext h.mass
  rw [hm] <;> rfl

/-- Both optional mass constraints are preserved. -/
lemma restricted_iff (x : Space d) (H : Option ℕ) (R : Option ℝ) :
    Restricted H R G x ↔ A.restricted x H R := by
  unfold Restricted GS.Network.restricted
  rw [h.masses_eq] <;> rfl

/-- The source is the unique negative boundary atom. -/
lemma source_iff (x : Space d) : (boundary G x < 0 ∧
    ∀ y, boundary G y < 0 → y = x) ↔ A.IsOnlySource x := by
  simp only [h.boundary_eq, GS.Network.IsOnlySource]
  exact and_congr_right fun _ =>
    ⟨fun hh y hy => le_of_not_gt (fun ht => hy (hh y ht)),
     fun hh y hy => Classical.byContradiction fun ht => (hh y ht).not_gt hy⟩

/-- At a balanced center all edges except one leave the vertex. The missing
orientation is the unique source edge, since the reverse edge is forbidden. -/
lemma center_iff (x : Space d) :
    Center G x ↔ ∃ z, A.IsSingleSourceStar z x := by
  constructor
  · rintro ⟨hd,hb,s,hs,all⟩
    obtain ⟨i,hi⟩ := (h.mem _).mp hs
    have ht : A.tail i = s := congrArg Prod.fst hi
    have hh : A.head i = x := congrArg Prod.snd hi
    have hsx : s ≠ x := fun he => A.loopless i (ht.trans (he.trans hh.symm))
    have cases' (j : Fin A.n) :
        (A.tail j = s ∧ A.head j = x) ∨ (A.tail j = x ∧ A.head j ≠ s) := by
      rcases all _ ((h.mem _).mpr ⟨j,rfl⟩) with eq | eq
      · exact Or.inl ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
      · refine Or.inr ⟨eq,?_⟩
        intro hjs
        apply (h.valid _ hs).2.1
        exact (h.mem _).mpr ⟨j,Prod.ext eq hjs⟩
    rw [h.boundary_eq] at hb
    rw [h.degree_eq] at hd
    refine ⟨s,⟨?_,?_⟩,⟨hb,hd⟩,hsx,⟨i,ht,hh⟩,cases'⟩
    · have head_ne (j : Fin A.n) : A.head j ≠ s := by
        rcases cases' j with hj | hj
        · exact fun he => hsx (he.symm.trans hj.2)
        · exact hj.2
      have head_ne' (j : Fin A.n) : s ≠ A.head j := (head_ne j).symm
      simp only [GS.Network.boundary,Finsupp.finsetSum_apply,Finsupp.sub_apply,
        Finsupp.single_apply,head_ne,head_ne',if_false,zero_sub,Finset.sum_neg_distrib,neg_lt_zero]
      refine Finset.sum_pos' (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
      · split_ifs <;> first | exact (A.positive _).le | exact le_rfl
      · rw [if_pos ht.symm]
        exact A.positive i
    · intro y hy
      by_cases he : y = x
      · rw [he,hb]
      have tail_ne (j : Fin A.n) : A.tail j ≠ y := by
        rcases cases' j with hj | hj
        · exact fun ha => hy (ha.symm.trans hj.1)
        · exact fun ha => he (ha.symm.trans hj.1)
      have tail_ne' (j : Fin A.n) : y ≠ A.tail j := (tail_ne j).symm
      simp only [GS.Network.boundary,Finsupp.finsetSum_apply,Finsupp.sub_apply,
        Finsupp.single_apply,tail_ne,tail_ne',if_false,sub_zero]
      exact Finset.sum_nonneg fun j _ => by split_ifs <;> first | exact (A.positive _).le | exact le_rfl
  · rintro ⟨s,_,⟨hb,hd⟩,_,⟨i,ht,hh⟩,all⟩
    refine ⟨by rwa [h.degree_eq],by rwa [h.boundary_eq],s,
      (h.mem _).mpr ⟨i,Prod.ext ht hh⟩,?_⟩
    intro z hz
    obtain ⟨j,rfl⟩ := (h.mem _).mp hz
    rcases all j with hj | hj
    · exact Or.inl (Prod.ext hj.1 hj.2)
    · exact Or.inr hj.1

end Encodes
end PalomarGilbertSteiner
