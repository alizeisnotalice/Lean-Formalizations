module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

/-!
Strong unconditional convergence under uniform finite phase bounds, as in the
countable theorem. The Hilbert-space proof takes a near-maximal finite sum
and uses the parallelogram identity to control sums over disjoint tails.
The first section also records an absolute-summability comparison in the
general normed-space setting.
-/

namespace R450

open Filter
open scoped Topology

variable {𝕜 E F : Type*}
variable [NormedField 𝕜]
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A scalar sequence whose norms have one finite common bound. -/
def BoundedPhase (z : ℕ → 𝕜) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ‖z i‖ ≤ B

/-- Absolute summability of vector terms survives every bounded phase choice. -/
theorem boundedPhase_summable
    [CompleteSpace E] (a : ℕ → E) (z : ℕ → 𝕜) (ha : Summable fun i => ‖a i‖)
    (hz : BoundedPhase z) : Summable fun i => z i • a i := by
  obtain ⟨B, hB, hzB⟩ := hz
  refine Summable.of_norm_bounded (Summable.mul_left B ha) ?_
  intro i
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hzB i) (norm_nonneg _)

/-- A countable atomic family is an indexed family of bounded linear maps. -/
abbrev AtomicFamily := ℕ → E →L[𝕜] F

/-- Given pointwise absolute summability, every bounded phase multiplier has a
well-defined strong sum.  This is the unconditional-convergence conclusion of
the countable argument under its explicitly stated summability interface. -/
theorem atomic_phase_summable
    [CompleteSpace F] (T : AtomicFamily (𝕜 := 𝕜) (E := E) (F := F))
    (z : ℕ → 𝕜) (x : E)
    (habs : Summable fun i => ‖T i x‖) (hz : BoundedPhase z) :
    Summable fun i => z i • T i x :=
  boundedPhase_summable (fun i => T i x) z habs hz

/-- Finite subfamily sums converge along the directed set of all finite
subsets.  Thus the conclusion is independent of the chosen finite
exhaustion, which is the relevant unconditional convergence statement. -/
theorem atomic_phase_tendsto_sum
    [CompleteSpace F] (T : AtomicFamily (𝕜 := 𝕜) (E := E) (F := F))
    (z : ℕ → 𝕜) (x : E)
    (habs : Summable fun i => ‖T i x‖) (hz : BoundedPhase z) :
    Tendsto (fun s : Finset ℕ => ∑ i ∈ s, z i • T i x) atTop
      (𝓝 (∑' i, z i • T i x)) :=
  (atomic_phase_summable T z x habs hz).hasSum

/-- The unmodulated series is included as the phase sequence constantly one. -/
theorem atomic_summable_of_pointwise_absolute
    [CompleteSpace F] (T : AtomicFamily (𝕜 := 𝕜) (E := E) (F := F)) (x : E)
    (habs : Summable fun i => ‖T i x‖) : Summable fun i => T i x := by
  simpa using atomic_phase_summable T (fun _ => (1 : 𝕜)) x habs
    ⟨1, zero_le_one, fun _ => by simp⟩

/-- Changing all coefficients by one common scalar commutes with the countable
sum whenever the series exists. -/
theorem phase_tsum_smul
    (a : ℕ → E) (c : 𝕜) (ha : Summable a) :
    (∑' i, c • a i) = c • ∑' i, a i := by
  exact ha.tsum_const_smul c

end R450

namespace R450

open Filter
open scoped Topology InnerProductSpace BigOperators

section Hilbert

variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- On a finite subfamily a uniform bound for unit phases also bounds all
coefficients in the closed scalar unit disk. -/
private theorem disk_sum_norm_le
    {ι : Type*} (a : ι → F) (s : Finset ι) (z : ι → 𝕜) (M : ℝ)
    (hz : ∀ i, ‖z i‖ ≤ 1)
    (hphase : ∀ w : ι → 𝕜, (∀ i, ‖w i‖ = 1) → ‖∑ i ∈ s, w i • a i‖ ≤ M) :
    ‖∑ i ∈ s, z i • a i‖ ≤ M := by
  classical
  let v : F := ∑ i ∈ s, z i • a i
  let c : ι → 𝕜 := fun i => ⟪v, a i⟫_𝕜
  let w : ι → 𝕜 := fun i => if c i = 0 then 1 else (‖c i‖ : 𝕜) / c i
  have hw : ∀ i, ‖w i‖ = 1 := by
    intro i
    by_cases hi : c i = 0
    · simp [w, hi]
    · simp [w, hi, norm_div]
  have hcw (i : ι) : w i * c i = (‖c i‖ : 𝕜) := by
    by_cases hi : c i = 0
    · simp [hi]
    · simp [w, hi]
  have hcoeff : ‖v‖ ^ 2 ≤ ∑ i ∈ s, ‖c i‖ := by
    calc
      ‖v‖ ^ 2 = ‖⟪v, v⟫_𝕜‖ := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg v)]
      _ = ‖∑ i ∈ s, z i * c i‖ := by
        calc
          ‖⟪v, v⟫_𝕜‖ = ‖⟪v, ∑ i ∈ s, z i • a i⟫_𝕜‖ := rfl
          _ = _ := by simp only [inner_sum, inner_smul_right, c]
      _ ≤ ∑ i ∈ s, ‖z i * c i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s, ‖c i‖ := by
        exact Finset.sum_le_sum fun i _ => by
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hz i)
  let u : F := ∑ i ∈ s, w i • a i
  have hinner : ⟪v, u⟫_𝕜 = (↑(∑ i ∈ s, ‖c i‖) : 𝕜) := by
    rw [show u = ∑ i ∈ s, w i • a i from rfl, inner_sum, RCLike.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_smul_right]
    exact hcw i
  have hupper : (∑ i ∈ s, ‖c i‖) ≤ ‖v‖ * M := by
    calc
      (∑ i ∈ s, ‖c i‖) = ‖⟪v, u⟫_𝕜‖ := by
        rw [hinner, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
      _ ≤ ‖v‖ * ‖u‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * M := mul_le_mul_of_nonneg_left (hphase w hw) (norm_nonneg _)
  change ‖v‖ ≤ M
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    exact (norm_nonneg _).trans (hphase w hw)
  · exact le_of_mul_le_mul_left (by simpa only [pow_two] using hcoeff.trans hupper)
      (norm_pos_iff.mpr hv)

/-- A vector family with uniformly bounded finite unit-phase sums in a
complete inner product space is unconditionally summable after every bounded
scalar modulation. -/
theorem hilbert_phase_summable
    {ι : Type*} [CompleteSpace F] (a : ι → F) (z : ι → 𝕜)
    (M B : ℝ) (hB : 0 < B) (hz : ∀ i, ‖z i‖ ≤ B)
    (hphase : ∀ (s : Finset ι) (w : ι → 𝕜), (∀ i, ‖w i‖ = 1) →
      ‖∑ i ∈ s, w i • a i‖ ≤ M) :
    Summable (fun i => z i • a i) := by
  classical
  have hM : 0 ≤ M := by
    simpa using hphase ∅ (fun _ => 1) (fun _ => norm_one)
  let S : Set ℝ := {r | ∃ (s : Finset ι) (w : ι → 𝕜),
    (∀ i, ‖w i‖ ≤ 1) ∧ r = ‖∑ i ∈ s, w i • a i‖ ^ 2}
  have hSb : BddAbove S := by
    refine ⟨M ^ 2, ?_⟩
    rintro r ⟨s, w, hw, rfl⟩
    have h := disk_sum_norm_le a s w M hw (hphase s)
    nlinarith [norm_nonneg (∑ i ∈ s, w i • a i)]
  have hSne : S.Nonempty := ⟨0, ∅, fun _ => 0, by simp⟩
  refine summable_iff_vanishing_norm.mpr ?_
  intro ε hε
  have hεB : 0 < ε / B := div_pos hε hB
  have hr : sSup S - (ε / B) ^ 2 < sSup S := by
    nlinarith
  obtain ⟨r, ⟨s, w, hw, rfl⟩, hnear⟩ := (lt_csSup_iff hSb hSne).mp hr
  refine ⟨s, fun t hts => ?_⟩
  let q : ι → 𝕜 := fun i => (↑B : 𝕜)⁻¹ * z i
  have hq (i : ι) : ‖q i‖ ≤ 1 := by
    simp only [q, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hB]
    rw [inv_mul_eq_div]
    exact (div_le_one hB).2 (hz i)
  let u : F := ∑ i ∈ s, w i • a i
  let v : F := ∑ i ∈ t, q i • a i
  have hsum (p : ι → 𝕜) (hp : ∀ i, ‖p i‖ ≤ 1) :
      ‖u + ∑ i ∈ t, p i • a i‖ ^ 2 ≤ sSup S := by
    let combined : ι → 𝕜 := fun i => if i ∈ s then w i else p i
    have hcombined (i : ι) : ‖combined i‖ ≤ 1 := by
      by_cases hi : i ∈ s <;> simp [combined, hi, hw i, hp i]
    refine le_csSup hSb ⟨s ∪ t, combined, hcombined, ?_⟩
    have hfirst : (∑ i ∈ s, combined i • a i) = u := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [combined, hi]
    have hsecond : (∑ i ∈ t, combined i • a i) = ∑ i ∈ t, p i • a i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [combined, Finset.disjoint_left.mp hts hi]
    rw [Finset.sum_union hts.symm, hfirst, hsecond]
  have hadd : ‖u + v‖ ^ 2 ≤ sSup S := hsum q hq
  have hsub : ‖u - v‖ ^ 2 ≤ sSup S := by
    simpa only [neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg] using
      hsum (fun i => -q i) (fun i => by rw [norm_neg]; exact hq i)
  have hnear' : sSup S - (ε / B) ^ 2 < ‖u‖ ^ 2 := hnear
  have hv : ‖v‖ < ε / B := by
    have hpar := parallelogram_law_with_norm 𝕜 u v
    have hsq : ‖v‖ ^ 2 < (ε / B) ^ 2 := by
      linarith
    nlinarith [norm_nonneg v]
  have hscale : (∑ i ∈ t, z i • a i) = (↑B : 𝕜) • v := by
    rw [show v = ∑ i ∈ t, q i • a i from rfl, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hB' : (↑B : 𝕜) ≠ 0 := by simpa using hB.ne'
    simp [q, smul_smul, hB']
  rw [hscale, norm_smul, RCLike.norm_ofReal, abs_of_pos hB]
  rw [mul_comm]
  exact (lt_div_iff₀ hB).mp hv

/-- The strong-convergence conclusion of the countable theorem. Boundedness
of the finite unit-phase sums is the only hypothesis on the operators. -/
theorem atomic_phase_summable_of_uniform_bound
    [CompleteSpace F] (T : ℕ → E →L[𝕜] F) (z : ℕ → 𝕜) (x : E) (C : ℝ)
    (hC : ∀ (s : Finset ℕ) (w : ℕ → 𝕜), (∀ i, ‖w i‖ = 1) →
      ‖∑ i ∈ s, w i • T i‖ ≤ C)
    (hz : BoundedPhase z) :
    Summable (fun i => z i • T i x) := by
  obtain ⟨B, hB, hz⟩ := hz
  apply hilbert_phase_summable (fun i => T i x) z (C * ‖x‖) (B + 1) (by linarith)
    (fun i => (hz i).trans (by linarith))
  intro s w hw
  have hs : (∑ i ∈ s, w i • T i x) = (∑ i ∈ s, w i • T i) x := by
    simp
  rw [hs]
  exact ((∑ i ∈ s, w i • T i).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (hC s w hw) (norm_nonneg x))

/-- The sum is a strong limit along the directed set of all finite subfamilies. -/
theorem atomic_phase_tendsto_of_uniform_bound
    [CompleteSpace F] (T : ℕ → E →L[𝕜] F) (z : ℕ → 𝕜) (x : E) (C : ℝ)
    (hC : ∀ (s : Finset ℕ) (w : ℕ → 𝕜), (∀ i, ‖w i‖ = 1) →
      ‖∑ i ∈ s, w i • T i‖ ≤ C)
    (hz : BoundedPhase z) :
    Tendsto (fun s : Finset ℕ => ∑ i ∈ s, z i • T i x) atTop
      (𝓝 (∑' i, z i • T i x)) :=
  (atomic_phase_summable_of_uniform_bound T z x C hC hz).hasSum

end Hilbert

end R450
