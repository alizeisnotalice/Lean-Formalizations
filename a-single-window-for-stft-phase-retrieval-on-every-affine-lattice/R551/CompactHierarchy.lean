module

public import R551.GramHierarchy
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Push

@[expose] public section

/-!
The compactness step in the converse of Theorem `gramtheorem`.

For the intended application `X` is the weakly compact closed unit ball of a
Hilbert space, the `observation`s are weakly continuous scalar pairings, and
`gap` is a continuous finite-coordinate phase-separation functional.  The
theorem proves the exact finite-observation consequence of global
injectivity.  It deliberately uses compactness, rather than a sequential
subsequence principle, so it applies to non-metrizable weak compact balls.
-/

namespace R551

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y]

/-- The equal-data condition for the first `N` observations. -/
def SameFirst (observation : Nat → C(X, Y)) (N : Nat) : Set (X × X) :=
  ⋂ j : Nat, ⋂ (_ : j < N), {p | observation j p.1 = observation j p.2}

/-- Equality of all countably many observations. -/
def SameAll (observation : Nat → C(X, Y)) : Set (X × X) :=
  ⋂ j : Nat, {p | observation j p.1 = observation j p.2}

theorem isClosed_sameFirst (observation : Nat → C(X, Y)) (N : Nat) :
    IsClosed (SameFirst observation N) := by
  unfold SameFirst
  refine isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  exact isClosed_eq ((observation j).continuous.comp continuous_fst)
    ((observation j).continuous.comp continuous_snd)

theorem isClosed_sameAll (observation : Nat → C(X, Y)) :
    IsClosed (SameAll observation) := by
  unfold SameAll
  refine isClosed_iInter fun j => ?_
  exact isClosed_eq ((observation j).continuous.comp continuous_fst)
    ((observation j).continuous.comp continuous_snd)

theorem sameFirst_succ_subset (observation : Nat → C(X, Y)) (N : Nat) :
    SameFirst observation (N + 1) ⊆ SameFirst observation N := by
  intro p hp
  simp only [SameFirst, Set.mem_iInter] at hp ⊢
  intro j hj
  exact hp j (Nat.lt_succ_of_lt hj)

theorem mem_sameAll_of_mem_all_sameFirst {observation : Nat → C(X, Y)}
    {p : X × X} (h : ∀ N : Nat, p ∈ SameFirst observation N) :
    p ∈ SameAll observation := by
  simp only [SameAll, Set.mem_iInter]
  intro j
  have hj := h (j + 1)
  simp only [SameFirst, Set.mem_iInter] at hj
  exact hj j (Nat.lt_succ_self j)

/-- Pairs which are still indistinguishable after `N` observations while
having phase-separation at least `ε`. -/
def BadPairs (observation : Nat → C(X, Y)) (gap : C(X × X, ℝ))
    (ε : ℝ) (N : Nat) : Set (X × X) :=
  SameFirst observation N ∩ {p | ε ≤ gap p}

theorem isClosed_badPairs (observation : Nat → C(X, Y)) (gap : C(X × X, ℝ))
    (ε : ℝ) (N : Nat) : IsClosed (BadPairs observation gap ε N) := by
  unfold BadPairs
  exact (isClosed_sameFirst observation N).inter
    (isClosed_le continuous_const gap.continuous)

theorem badPairs_succ_subset (observation : Nat → C(X, Y)) (gap : C(X × X, ℝ))
    (ε : ℝ) (N : Nat) :
    BadPairs observation gap ε (N + 1) ⊆ BadPairs observation gap ε N := by
  intro p hp
  exact ⟨sameFirst_succ_subset observation N hp.1, hp.2⟩

/--
Compact finite detection.  If every same-data pair has phase gap below `ε`,
then a finite initial observation set already enforces this bound.
-/
theorem compact_finite_detection
    (observation : Nat → C(X, Y)) (gap : C(X × X, ℝ)) (ε : ℝ)
    (hinjective : ∀ p ∈ SameAll observation, gap p < ε) :
    ∃ N : Nat, ∀ p, p ∈ SameFirst observation N → gap p < ε := by
  by_contra h
  push_neg at h
  have hnonempty : ∀ N : Nat, (BadPairs observation gap ε N).Nonempty := by
    intro N
    obtain ⟨p, hp, hgap⟩ := h N
    exact ⟨p, hp, hgap⟩
  have hclosed : ∀ N : Nat, IsClosed (BadPairs observation gap ε N) :=
    fun N => isClosed_badPairs observation gap ε N
  obtain ⟨p, hp⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (BadPairs observation gap ε)
      (badPairs_succ_subset observation gap ε) hnonempty ((hclosed 0).isCompact) hclosed
  have hall : p ∈ SameAll observation :=
    mem_sameAll_of_mem_all_sameFirst (fun N => (Set.mem_iInter.mp hp N).1)
  have hgap : ε ≤ gap p := (Set.mem_iInter.mp hp 0).2
  exact (not_le_of_gt (hinjective p hall)) hgap

section Tolerance

open Filter Topology

private noncomputable def reciprocalTolerance (N : Nat) : ℝ := 1 / ((max 1 N : Nat) : ℝ)

private theorem reciprocalTolerance_antitone : Antitone reciprocalTolerance := by
  intro M N h
  apply one_div_le_one_div_of_le
  · exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 M))
  · exact_mod_cast max_le_max_left 1 h

private theorem tendsto_reciprocalTolerance : Tendsto reciprocalTolerance atTop (𝓝 0) := by
  apply tendsto_one_div_atTop_nhds_zero_nat.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp [reciprocalTolerance, max_eq_right hN]

/-- Compact finite detection with shrinking reciprocal tolerances. -/
theorem compact_reciprocal_detection
    (observation : Nat → C(X, ℝ)) (gap : C(X × X, ℝ)) (ε : ℝ)
    (hinjective : ∀ p ∈ SameAll observation, gap p < ε) :
    ∀ᶠ N : Nat in atTop, ∀ p : X × X,
      (∀ j < N, ‖observation j p.1 - observation j p.2‖ ≤ 1 / (N : ℝ)) → gap p < ε := by
  let bad (N : Nat) : Set (X × X) :=
    {p | ε ≤ gap p} ∩ ⋂ j : Nat, ⋂ (_ : j < N),
      {p | ‖observation j p.1 - observation j p.2‖ ≤ reciprocalTolerance N}
  have hclosed (N : Nat) : IsClosed (bad N) := by
    apply (isClosed_le continuous_const gap.continuous).inter
    refine isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_le (((observation j).continuous.comp continuous_fst).sub
      ((observation j).continuous.comp continuous_snd)).norm continuous_const
  have hantitone : Antitone bad := by
    intro M N hMN p hp
    simp only [bad, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter] at hp ⊢
    exact ⟨hp.1, fun j hj => (hp.2 j (hj.trans_le hMN)).trans
      (reciprocalTolerance_antitone hMN)⟩
  suffices hex : ∃ N, bad N = ∅ by
    obtain ⟨M, hM⟩ := hex
    filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 1] with N hMN hN p hp
    by_contra hgap
    have hb : p ∈ bad N := by
      simp only [bad, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter]
      exact ⟨le_of_not_gt hgap, by simpa [reciprocalTolerance, max_eq_right hN] using hp⟩
    simpa [hM] using hantitone hMN hb
  by_contra hex
  push_neg at hex
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    bad (fun N => hantitone (Nat.le_succ N)) hex
    (hclosed 0).isCompact hclosed
  have hp' (N : Nat) := Set.mem_iInter.mp hp N
  simp only [bad, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter] at hp'
  have hall : p ∈ SameAll observation := by
    simp only [SameAll, Set.mem_iInter, Set.mem_setOf_eq]
    intro j
    have hz : ‖observation j p.1 - observation j p.2‖ ≤ 0 := by
      apply ge_of_tendsto tendsto_reciprocalTolerance
      filter_upwards [eventually_gt_atTop j] with N hN using (hp' N).2 j hN
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)
  exact (not_le_of_gt (hinjective p hall)) (hp' 0).1

end Tolerance

end R551
