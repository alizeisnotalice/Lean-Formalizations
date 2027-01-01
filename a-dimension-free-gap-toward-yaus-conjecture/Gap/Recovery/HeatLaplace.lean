module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set
open scoped BigOperators

/-- The actual time blocks for bounding the shifted resolvent by the
finite-time positive heat integral. -/
def heatBlock (l : ℝ) (k : ℕ) : Set ℝ :=
  Ioc ((k : ℝ) * l) (((k : ℝ) + 1) * l)

theorem iUnion_heatBlock {l : ℝ} (hl : 0 < l) :
    (⋃ k : ℕ, heatBlock l k) = Ioi 0 := by
  ext r
  simp only [mem_iUnion, heatBlock, mem_Ioc, mem_Ioi]
  constructor
  · rintro ⟨k, hk, -⟩
    exact (mul_nonneg (Nat.cast_nonneg _) hl.le).trans_lt hk
  · intro hr
    have hrDiv : 0 < r / l := div_pos hr hl
    have hCeil : 0 < ⌈r / l⌉₊ :=
      (Nat.lt_ceil (n := 0)).mpr (by simpa using hrDiv)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hCeil.ne'
    refine ⟨k, (lt_div_iff₀ hl).mp ?_, (div_le_iff₀ hl).mp ?_⟩
    · apply Nat.lt_ceil.mp
      rw [hk]
      exact Nat.lt_succ_self _
    · simpa [hk] using Nat.le_ceil (r / l)

theorem pairwise_disjoint_heatBlock {l : ℝ} (hl : 0 < l) :
    Pairwise (fun i j => Disjoint (heatBlock l i) (heatBlock l j)) := by
  have ordered (i j : ℕ) (hij : i < j) : Disjoint (heatBlock l i) (heatBlock l j) := by
    refine Set.disjoint_left.2 fun r hi hj => ?_
    have hCast : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_iff.mpr hij
    exact (not_lt_of_ge (hi.2.trans (mul_le_mul_of_nonneg_right hCast hl.le))) hj.1
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact ordered i j h
  · exact (ordered j i h).symm

/-- Exponentially damped heat integral controlled by bounds on undamped
time blocks of length l. For the heat semigroup a sup bound on the first
block gives all later bounds by the semigroup identity and positivity. -/
theorem heatLaplace_le_of_blocks (l B : ℝ) (hl : 0 < l) (g : ℝ → ℝ)
    (hPos : ∀ r > 0, 0 ≤ g r)
    (hInt : ∀ k, IntegrableOn g (heatBlock l k))
    (hDamped : IntegrableOn (fun r => Real.exp (-r / l) * g r) (Ioi 0))
    (hBlock : ∀ k, (∫ r in heatBlock l k, g r) ≤ B) :
    (∫ r in Ioi (0 : ℝ), Real.exp (-r / l) * g r) ≤ B / (1 - Real.exp (-1)) := by
  let f := fun r => Real.exp (-r / l) * g r
  have hCover := iUnion_heatBlock hl
  have hDamped' : IntegrableOn f (⋃ k : ℕ, heatBlock l k) := hCover.symm ▸ hDamped
  have hsum : HasSum (fun k => ∫ r in heatBlock l k, f r)
      (∫ r in ⋃ k, heatBlock l k, f r) :=
    hasSum_integral_iUnion (fun _ => measurableSet_Ioc)
    (pairwise_disjoint_heatBlock hl) hDamped'
  have hExp : ‖Real.exp (-1)‖ < 1 := by simp [Real.exp_lt_one_iff]
  have hGeom := (summable_geometric_of_norm_lt_one hExp).mul_right B
  have hTerm : ∀ k : ℕ, (∫ r in heatBlock l k, f r) ≤ Real.exp (-1) ^ k * B := by
    intro k
    have hLin : (∫ r in heatBlock l k, f r) ≤
        ∫ r in heatBlock l k, Real.exp (-(k : ℝ)) * g r := by
      refine setIntegral_mono_on (hDamped.mono_set ?_) ((hInt k).const_mul _) measurableSet_Ioc ?_
      · intro r hr
        exact (mul_nonneg (Nat.cast_nonneg k) hl.le).trans_lt hr.1
      · intro r hr
        have hrPos : 0 < r := (mul_nonneg (Nat.cast_nonneg k) hl.le).trans_lt hr.1
        have hFrac : (k : ℝ) ≤ r / l := (le_div_iff₀ hl).2 hr.1.le
        apply mul_le_mul_of_nonneg_right _ (hPos r hrPos)
        apply Real.exp_le_exp.mpr
        rw [neg_div]
        linarith
    rw [integral_const_mul] at hLin
    calc
      _ ≤ Real.exp (-(k : ℝ)) * B :=
        hLin.trans (mul_le_mul_of_nonneg_left (hBlock k) (Real.exp_nonneg _))
      _ = Real.exp (-1) ^ k * B := by
        rw [← Real.exp_natCast_mul]
        congr 2
        ring
  change (∫ r in Ioi (0 : ℝ), f r) ≤ _
  rw [← hCover, ← hsum.tsum_eq]
  refine (hsum.summable.tsum_le_tsum hTerm hGeom).trans_eq ?_
  rw [(summable_geometric_of_norm_lt_one hExp).tsum_mul_right,
    (hasSum_geom_series_inverse _ hExp).tsum_eq, Ring.inverse_eq_inv, div_eq_mul_inv, mul_comm]

end YauGap.Recovery
