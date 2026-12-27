module

public import Solution.NetworkTransfer
public import Gilbert.LocalFamily


@[expose] public section
noncomputable section
open scoped Classical RealInnerProductSpace

namespace PalomarGilbertSteiner
variable {d n : ℕ}

/-- Unit directions and positive lengths and masses with distinct sink locations. -/
def SinkData (e : Fin n → Space d) (r m : Fin n → ℝ) : Prop :=
  (∀ i, ‖e i‖ = 1 ∧ 0 < r i ∧ 0 < m i) ∧ Function.Injective (fun i => r i • e i)

/-- The star with center at zero and a source situated at zero or at another point s.
A zero-flow connection contributes no edge. -/
def star (s : Space d) (e : Fin n → Space d) (r m : Fin n → ℝ) : Flow d :=
  let A := Finset.univ.image (fun i => ((0 : Space d), r i • e i))
  { edges := if s = 0 ∨ ∑ i, m i = 0 then A else insert (s, 0) A
    mass := fun z => if z.2 = 0 then ∑ i, m i
      else ∑ i, if z.2 = r i • e i then m i else 0 }

/-- The subset inequalities for the weighted sums of outgoing directions. -/
def SubsetTests (p : ℝ) (e : Fin n → Space d) (m : Fin n → ℝ) : Prop :=
  ∀ I : Finset (Fin n), ‖∑ i ∈ I, (m i ^ p) • e i‖ ≤ (∑ i ∈ I, m i) ^ p

section

variable {e : Fin n → Space d} {r m : Fin n → ℝ}

/-- A positive distance along a unit ray has the prescribed norm. -/
lemma ray_norm (h : SinkData e r m) (i : Fin n) : ‖r i • e i‖ = r i := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (h.1 i).2.1,(h.1 i).1,mul_one]

/-- Sinks are separated from the center by their positive radial distances. -/
lemma ray_ne (h : SinkData e r m) (i : Fin n) : r i • e i ≠ 0 :=
  norm_ne_zero_iff.mp ((ray_norm h i).trans_ne (h.1 i).2.1.ne')

/-- The star graph assigns precisely the intended mass to each distinct sink. -/
lemma ray_mass (h : SinkData e r m) (s : Space d) (i : Fin n) :
    (star s e r m).mass (0,r i • e i) = m i := by
  have eq (j : Fin n) : r i • e i = r j • e j ↔ i = j := h.2.eq_iff
  simp [star,ray_ne h i,eq]

/-- Indexed radial spokes at the actual prescribed lengths. -/
def spokes (h : SinkData e r m) : GS.Network d where
  n := n
  tail _ := 0
  head i := r i • e i
  mass := m
  positive i := (h.1 i).2.2
  loopless i := (ray_ne h i).symm
  simple i j hj := by
    rcases hj with ht | ht
    · exact h.2 ht.2
    · exact (ray_ne h i ht.2).elim

/-- Incidence formula for a star with source at its center. -/
lemma spokes_boundary (h : SinkData e r m) :
    (spokes h).boundary = GS.Network.sinkBoundary 0 (fun i => r i • e i) m := by
  simp only [spokes,GS.Network.boundary,GS.Network.sinkBoundary,smul_sub,
    Finsupp.smul_single,smul_eq_mul,mul_one] <;> rfl

/-- Exact sum of edge costs of the rays. -/
lemma spokes_cost (h : SinkData e r m) (p : ℝ) :
    (spokes h).cost p = ∑ i, m i ^ p * r i := by
  simp only [spokes,GS.Network.cost,sub_zero,ray_norm h] <;> rfl

/-- The local direction along a positive ray is its unit vector. -/
lemma spoke_direction (h : SinkData e r m) (A : GS.Network d) (j : Fin A.n)
    (i : Fin n) (ht : A.tail j = 0) (hh : A.head j = r i • e i) :
    A.outward 0 j = e i := by
  rw [GS.Network.outward,if_pos ht,ht,hh,sub_zero,ray_norm h,smul_smul,
    inv_mul_cancel₀ (h.1 i).2.1.ne',one_smul]

/-- Splitting any subset of outgoing indices gives the geometric subset tests. -/
lemma spoke_tests (h : SinkData e r m) {p : ℝ} (hp : 0 < p) (A : GS.Network d)
    (opt : A.IsOptimal p) (ι : Fin n ↪ Fin A.n)
    (ht : ∀ i, A.tail (ι i) = 0) (hh : ∀ i, A.head (ι i) = r i • e i)
    (hm : ∀ i, A.mass (ι i) = m i) : SubsetTests p e m := by
  intro I
  have t := A.split_unsigned p hp.le opt 0 (I.map ι)
  rw [Finset.sum_map,Finset.sum_map] at t
  have ho (i) := spoke_direction h A (ι i) i (ht i) (hh i)
  simpa only [ho,hm] using t

/-- The no-sink convention suppresses the zero-mass source edge. -/
lemma empty_optimal (p : ℝ) (s : Space d) (e : Fin 0 → Space d) (r m : Fin 0 → ℝ) :
    Optimal p (star s e r m) := by
  refine ⟨by simp [Valid,star],?_⟩
  intro F hf _
  obtain ⟨A,h⟩ := realizes_network F hf
  rw [h.cost_eq]
  simpa [cost,star] using A.cost_nonneg p

/-- At a positive number of sinks the radial star has no incoming edge
precisely when the source is the center. -/
lemma source_criterion (h : SinkData e r m) (hn : 0 < n) {p : ℝ} (hp : 0 < p)
    (hp' : p < 1) : Optimal p (star 0 e r m) ↔ SubsetTests p e m := by
  have he : Encodes (star 0 e r m) (spokes h) := by
    refine ⟨?_,fun i => ray_mass h 0 i⟩
    simp [star,spokes,endpoints] <;> rfl
  rw [he.optimal_iff]
  constructor
  · intro opt
    exact spoke_tests h hp (spokes h) opt (Function.Embedding.refl _)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · intro test B eq
    rw [spokes_boundary] at eq
    rw [spokes_cost]
    have hv (i : Fin n) : ⟪e i, r i • e i - 0⟫ = r i := by
      rw [sub_zero,real_inner_smul_right,real_inner_self_eq_norm_sq,(h.1 i).1,one_pow,mul_one]
    simpa only [hv] using GS.global_calibration B 0 (fun i => r i • e i) e m hn
      (fun i => (h.1 i).2.2) (ray_ne h) hp hp' eq test

/-- The central criterion at a nonempty collection of sinks. The incoming
edge has the full transported mass. Its length is arbitrary. -/
lemma central_criterion (h : SinkData e r m) (hn : 0 < n) {p : ℝ} (hp : 0 < p)
    (hp' : p < 1) (u : Space d) (t : ℝ) (hu : ‖u‖ = 1) (ht : 0 < t)
    (sep : ∀ i, (-t) • u ≠ r i • e i) :
    Optimal p (star ((-t) • u) e r m) ↔
      (∑ i, (m i ^ p) • e i) = ((∑ i, m i) ^ p) • u ∧ SubsetTests p e m := by
  let s := (-t) • u
  have snorm : ‖s‖ = t := by
    rw [show s = (-t) • u from rfl,norm_smul,Real.norm_eq_abs,abs_neg,
      abs_of_pos ht,hu,mul_one]
  have sn : s ≠ 0 := norm_ne_zero_iff.mp (snorm.trans_ne ht.ne')
  have mass : 0 < ∑ i, m i := Finset.sum_pos (fun i _ => (h.1 i).2.2)
    ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  have fresh : (spokes h).noEdge s 0 := by
    intro i hi
    rcases hi with hi | hi
    · exact sn hi.1.symm
    · exact sep i hi.2.symm
  let A := (spokes h).append s 0 (∑ i, m i) sn mass fresh
  letI : NeZero A.n := ⟨by change n+1≠0; omega⟩
  have he : Encodes (star s e r m) A := by
    constructor
    · ext z
      simp only [star]
      rw [if_neg (not_or.mpr ⟨sn,mass.ne'⟩),Finset.mem_insert]
      constructor
      · rintro (rfl|hz)
        · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
        · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
          exact Finset.mem_image.mpr ⟨i.succ,Finset.mem_univ _,rfl⟩
      · intro hz
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
        revert i
        exact Fin.cases (fun _ _=>Or.inl rfl) (fun j _ _=>Or.inr
          (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
    · intro j
      refine Fin.cases ?_ (fun i => ray_mass h s i) j
      change (star s e r m).mass (s,0) = ∑ i,m i
      simp [star]
  have bd : A.boundary = GS.Network.sinkBoundary s (fun i => r i • e i) m := by
    unfold A
    rw [GS.Network.append_boundary,spokes_boundary]
    exact GS.sink_move_boundary _ _ _
  rw [he.optimal_iff]
  constructor
  · intro opt
    have h0 : A.boundary 0 = 0 := by
      rw [bd,GS.sinkBoundary_eval]
      simp [ray_ne h,sn]
    have bal := A.balance_vector hp opt h0
    have hdir (i : Fin n) : A.outward 0 i.succ = e i :=
      spoke_direction h A i.succ i rfl rfl
    have hfirst : A.outward 0 0 = -u := by
      have hf : A.tail 0 = s := rfl
      have hg : A.head 0 = 0 := rfl
      rw [GS.Network.outward,hf,hg,if_neg sn,if_pos rfl,zero_sub,norm_neg,snorm]
      simp only [s,neg_smul,neg_neg,smul_smul,neg_mul,inv_mul_cancel₀ ht.ne',one_smul]
    have hm (i : Fin n) : A.mass i.succ = m i := rfl
    have hm0 : A.mass 0 = ∑ i,m i := rfl
    change (∑ j : Fin (n+1), A.mass j ^ p • A.outward 0 j) = 0 at bal
    rw [Fin.sum_univ_succ] at bal
    change A.mass (0:Fin A.n) ^ p • A.outward 0 (0:Fin A.n) + (∑ i : Fin n,A.mass i.succ ^ p • A.outward 0 i.succ) = 0 at bal
    rw [hfirst,hm0,smul_neg] at bal
    simp only [hdir,hm] at bal
    refine ⟨?_,spoke_tests h hp A opt ⟨Fin.succ,Fin.succ_injective _⟩
      (fun _ => rfl) (fun _ => rfl) hm⟩
    apply sub_eq_zero.mp
    rw [sub_eq_add_neg,add_comm]
    exact bal
  · rintro ⟨bal,test⟩ B eq
    rw [bd] at eq
    have cal := GS.global_calibration B s (fun i => r i • e i) e m hn
      (fun i => (h.1 i).2.2) (fun i => (sep i).symm) hp hp' eq test
    have coord (i : Fin n) :
        m i ^ p * ⟪e i, r i • e i - s⟫ =
        m i ^ p * r i + t * ⟪m i ^ p • e i,u⟫ := by
      simp only [s,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
        (h.1 i).1,one_pow,real_inner_smul_left]
      ring
    simp only [coord,Finset.sum_add_distrib] at cal
    rw [← Finset.mul_sum,← sum_inner,bal,real_inner_smul_left,
      real_inner_self_eq_norm_sq,hu,one_pow,mul_one] at cal
    unfold A
    rw [GS.Network.append_cost,spokes_cost,zero_sub,norm_neg,snorm,mul_comm _ t]
    exact cal

end

/-- Lemma 2.1. A free center requires balance and every subset inequality.
A center which is itself the source requires just the subset inequalities. -/
theorem star_criterion (p : ℝ) (hp : 1 / 2 < p) (hp' : p < 1) (e : Fin n → Space d)
    (r m : Fin n → ℝ) (h : SinkData e r m) :
    (∀ (u : Space d) (t : ℝ), ‖u‖ = 1 → 0 < t → (∀ i, (-t) • u ≠ r i • e i) →
      (Optimal p (star ((-t) • u) e r m) ↔
        (∑ i, (m i ^ p) • e i) = ((∑ i, m i) ^ p) • u ∧ SubsetTests p e m)) ∧
    (Optimal p (star 0 e r m) ↔ SubsetTests p e m) := by
  have hp0 : 0 < p := by linarith
  cases n with
  | zero =>
    have tests : SubsetTests p e m := by
      intro I
      have hI : I = ∅ := by ext i; exact Fin.elim0 i
      simp [hI,Real.zero_rpow hp0.ne']
    refine ⟨?_,iff_of_true (empty_optimal p 0 e r m) tests⟩
    intro u t _ _ _
    exact iff_of_true (empty_optimal p _ e r m)
      ⟨by simp [Real.zero_rpow hp0.ne'],tests⟩
  | succ n =>
    exact ⟨central_criterion h (Nat.succ_pos _) hp0 hp',
      source_criterion h (Nat.succ_pos _) hp0 hp'⟩

end PalomarGilbertSteiner
