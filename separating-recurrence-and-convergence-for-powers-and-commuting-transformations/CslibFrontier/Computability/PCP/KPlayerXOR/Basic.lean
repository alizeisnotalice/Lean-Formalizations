/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- Selected actual GeneralizedXORGame core; original full file preserved in immutable external source lock.
-- Omitted later unrelated binary two-prover compatibility layer.

public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Algebra.Group.AddChar
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.ToReal

/-!
# `k`-Player XOR Games over `ZMod p`, Generalized XOR Games, and Fourier Expansion

This module establishes the core definitions for `k`-player XOR games over `ZMod p`
(`[NeZero p]`; in particular over a prime field `𝔽_p` as in
[Braverman and Minzer][BravermanMinzer2026], `arXiv:2610.30455`):

1. **Generalized XOR games** (`Cslib.PCP.GeneralizedXORGame`): arbitrary finite player index type
   `P` with a joint distribution over question tuples and targets in `ZMod p`, supporting repeated
   parallel play (`powWinProb`, `powValue`) and complex `1`-bounded tensor expectations
   (`tensorBias`).
2. **Canonical `k`-player XOR games** (`Cslib.PCP.KPlayerXORGame`): a distribution `questions` on
   `∀ i : Fin k, Q i` and a target map `target : (∀ i : Fin k, Q i) → ZMod p`, together with its
   embedding into `GeneralizedXORGame` (`toGeneralized`) preserving classical value and `n`-fold
   parallel repetition value.
3. **Fourier expansion and coordinate restriction**
   (`GeneralizedXORGame.powWinProb_eq_sum_tensorBias`,
   `GeneralizedXORGame.norm_tensorBias_le_of_support`): expressing the `n`-fold winning
   probability as an average over characters `a : Fin n → ZMod p` and reducing each term to its
   nonzero support.
4. **Compatibility bridge to `TwoProverGame.xorGame`**
   (`Cslib.PCP.KPlayerXORGame.ofTwoProverXORGame`): when `k = 2` and `p = 2`, exact equality of
   classical values and `n`-fold parallel repetition values with
   `Cslib.PCP.TwoProverGame.xorGame` and `TwoProverGame.pow`.

## Scope

This module supplies the foundational game definitions, Fourier expansion, coordinate support
reduction, and binary two-prover compatibility bridge for [BravermanMinzer2026]. The top-level
parallel-repetition decay theorem for `KPlayerXORGame` is assembled in
`CslibFrontier/Computability/PCP/KPlayerXOR/ParallelRepetition.lean`.

## Main definitions

* `Cslib.PCP.GeneralizedXORGame`: generalized multi-player XOR game over `ZMod p`.
* `Cslib.PCP.KPlayerXORGame`: canonical `k`-player XOR game over `ZMod p`.
* `Cslib.PCP.KPlayerXORGame.ofTwoProverXORGame`: compatibility embedding from binary two-prover
  XOR games (`TwoProverGame.xorGame`).

## Main results

* `Cslib.PCP.GeneralizedXORGame.powWinProb_eq_sum_tensorBias`: Fourier expansion of the `n`-fold
  parallel repetition winning probability.
* `Cslib.PCP.GeneralizedXORGame.norm_tensorBias_le_of_support`: conditioning out zero-character
  coordinates reduces `tensorBias` to its nonzero character support.
* `Cslib.PCP.KPlayerXORGame.value_ofTwoProverXORGame` and
  `Cslib.PCP.KPlayerXORGame.powValue_ofTwoProverXORGame`: exact compatibility with
  `TwoProverGame.xorGame` and `TwoProverGame.pow`.

## References

* [M. Braverman, D. Minzer, *Parallel Repetition for k-Player XOR Games*][BravermanMinzer2026]
-/

public section

namespace Cslib.PCP

open Finset Real
open Cslib.Probability.PMF (pi pi_apply)

/-! ### Generalized multi-player XOR games -/

/-- A **generalized multi-player XOR game** over `ZMod p` with player set `P` and
question alphabets `Q` ([Braverman and Minzer, §2][BravermanMinzer2026]): the verifier draws a
challenge tuple together with its target value from `dist`, allowing the same question tuple to
occur with different targets (as arises under gluing). -/
structure GeneralizedXORGame (p : ℕ) (P : Type*) (Q : P → Type*) where
  /-- Joint distribution of challenges and target values in `ZMod p`. -/
  dist : PMF ((∀ i : P, Q i) × ZMod p)

namespace GeneralizedXORGame

variable {p : ℕ} {P : Type*} {Q : P → Type*}

/-- Classical winning probability of a deterministic strategy `f` in `Φ`. -/
noncomputable def winProb [Fintype P] (Φ : GeneralizedXORGame p P Q)
    (f : ∀ i : P, Q i → ZMod p) : ℝ :=
  (Φ.dist.toOuterMeasure {q | ∑ i : P, f i (q.fst i) = q.snd}).toReal

theorem winProb_eq [Fintype P] (Φ : GeneralizedXORGame p P Q)
    (f : ∀ i : P, Q i → ZMod p) :
    Φ.winProb f = (Φ.dist.toOuterMeasure {q | ∑ i : P, f i (q.fst i) = q.snd}).toReal := by
  rw [winProb]

/-- Classical value of a generalized XOR game: the supremum over deterministic strategies. -/
noncomputable def value [Fintype P] (Φ : GeneralizedXORGame p P Q) : ℝ :=
  ⨆ f : (∀ i : P, Q i → ZMod p), Φ.winProb f

theorem value_eq [Fintype P] (Φ : GeneralizedXORGame p P Q) :
    Φ.value = ⨆ f : (∀ i : P, Q i → ZMod p), Φ.winProb f := by
  rw [value]

theorem winProb_nonneg [Fintype P] (Φ : GeneralizedXORGame p P Q)
    (f : ∀ i : P, Q i → ZMod p) : 0 ≤ Φ.winProb f :=
  ENNReal.toReal_nonneg

theorem winProb_le_one [Fintype P] (Φ : GeneralizedXORGame p P Q)
    (f : ∀ i : P, Q i → ZMod p) : Φ.winProb f ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _

theorem winProb_eq_one_iff [Fintype P] (Φ : GeneralizedXORGame p P Q)
    (f : ∀ i : P, Q i → ZMod p) :
    Φ.winProb f = 1 ↔ ∀ q ∈ Φ.dist.support, ∑ i : P, f i (q.fst i) = q.snd := by
  rw [winProb, ENNReal.toReal_eq_one_iff, PMF.toOuterMeasure_apply_eq_one_iff]
  rfl

theorem winProb_le_value [Fintype P]
    (Φ : GeneralizedXORGame p P Q) (f : ∀ i : P, Q i → ZMod p) :
    Φ.winProb f ≤ Φ.value :=
  le_ciSup ⟨1, Set.forall_mem_range.mpr Φ.winProb_le_one⟩ f

private theorem winProb_le_one_sub_of_ne [Fintype P] (Φ : GeneralizedXORGame p P Q)
    (f : ∀ i : P, Q i → ZMod p) {q : (∀ i : P, Q i) × ZMod p}
    (hne : ∑ i : P, f i (q.fst i) ≠ q.snd) :
    Φ.winProb f ≤ 1 - (Φ.dist q).toReal := by
  have hq : (Φ.dist q).toReal ≤
      (Φ.dist.toOuterMeasure {r | ∑ i : P, f i (r.fst i) = r.snd}ᶜ).toReal := by
    rw [← PMF.toOuterMeasure_apply_singleton Φ.dist q]
    exact Cslib.Probability.PMF.toOuterMeasure_toReal_mono Φ.dist
      (Set.singleton_subset_iff.mpr hne)
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_compl] at hq
  rw [winProb]; linarith

theorem value_nonneg [Fintype P]
    (Φ : GeneralizedXORGame p P Q) : 0 ≤ Φ.value :=
  (Φ.winProb_nonneg fun _ _ => 0).trans (Φ.winProb_le_value fun _ _ => 0)

theorem value_le_one [Fintype P]
    (Φ : GeneralizedXORGame p P Q) : Φ.value ≤ 1 :=
  have : Nonempty (∀ i : P, Q i → ZMod p) := ⟨fun _ _ => 0⟩
  ciSup_le Φ.winProb_le_one

theorem value_lt_one_iff [Fintype P] [∀ i, Finite (Q i)]
    (Φ : GeneralizedXORGame p P Q) :
    Φ.value < 1 ↔ ∀ f : (∀ i : P, Q i → ZMod p),
      ∃ q ∈ Φ.dist.support, ∑ i : P, f i (q.fst i) ≠ q.snd := by
  constructor
  · intro hlt f
    by_contra hall
    push Not at hall
    have h1 : Φ.winProb f = 1 := (Φ.winProb_eq_one_iff f).mpr hall
    linarith [Φ.winProb_le_value f]
  · intro hno
    have hne : Nonempty (∀ i : P, Q i → ZMod p) := ⟨fun _ _ => 0⟩
    have hpos : ∀ q ∈ Φ.dist.support, 0 < (Φ.dist q).toReal := fun q hq =>
      ENNReal.toReal_pos (Function.mem_support.mp hq) (PMF.apply_ne_top Φ.dist q)
    by_cases hconf : ∃ q₁ ∈ Φ.dist.support, ∃ q₂ ∈ Φ.dist.support,
        q₁.fst = q₂.fst ∧ q₁.snd ≠ q₂.snd
    · obtain ⟨q₁, hq₁, q₂, hq₂, hfst, hsnd⟩ := hconf
      set m : ℝ := min (Φ.dist q₁).toReal (Φ.dist q₂).toReal
      have hm : 0 < m := lt_min (hpos q₁ hq₁) (hpos q₂ hq₂)
      have hle : Φ.value ≤ 1 - m := by
        refine ciSup_le fun f => ?_
        by_cases h1 : ∑ i : P, f i (q₁.fst i) = q₁.snd
        · have h2 : ∑ i : P, f i (q₂.fst i) ≠ q₂.snd := by rw [← hfst, h1]; exact hsnd
          exact (Φ.winProb_le_one_sub_of_ne f h2).trans
            (by linarith [min_le_right (Φ.dist q₁).toReal (Φ.dist q₂).toReal])
        · exact (Φ.winProb_le_one_sub_of_ne f h1).trans
            (by linarith [min_le_left (Φ.dist q₁).toReal (Φ.dist q₂).toReal])
      linarith
    · push Not at hconf
      have hinj : Set.InjOn Prod.fst Φ.dist.support := fun q₁ hq₁ q₂ hq₂ hfst =>
        Prod.ext hfst (hconf q₁ hq₁ q₂ hq₂ hfst)
      have hfin : Φ.dist.support.Finite :=
        Set.Finite.of_finite_image (Set.toFinite _) hinj
      let S : Finset ((∀ i : P, Q i) × ZMod p) := hfin.toFinset
      have hSne : S.Nonempty := by
        obtain ⟨q, hq⟩ := Φ.dist.support_nonempty
        exact ⟨q, hfin.mem_toFinset.mpr hq⟩
      set m : ℝ := S.inf' hSne fun q => (Φ.dist q).toReal
      have hm : 0 < m := (Finset.lt_inf'_iff hSne).mpr fun q hq =>
        hpos q (hfin.mem_toFinset.mp hq)
      have hle : Φ.value ≤ 1 - m := by
        refine ciSup_le fun f => ?_
        obtain ⟨q, hq, hqne⟩ := hno f
        have hmq : m ≤ (Φ.dist q).toReal := Finset.inf'_le _ (hfin.mem_toFinset.mpr hq)
        exact (Φ.winProb_le_one_sub_of_ne f hqne).trans (by linarith)
      linarith

/-! ### `n`-fold parallel repetition and complex tensor bias -/

/-- Winning probability of a deterministic strategy `f` in the `n`-fold conjunctive parallel
repetition `Φ^{⊗n}`: all `n` coordinates must simultaneously satisfy the XOR equation. -/
noncomputable def powWinProb [Fintype P] [∀ i, Finite (Q i)] [NeZero p]
    (Φ : GeneralizedXORGame p P Q) (n : ℕ)
    (f : ∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)) : ℝ :=
  ((pi fun _ : Fin n => Φ.dist).toOuterMeasure
    {q | ∀ r : Fin n, ∑ i : P, f i (fun s => (q s).fst i) r = (q r).snd}).toReal

theorem powWinProb_eq [Fintype P] [∀ i, Finite (Q i)] [NeZero p]
    (Φ : GeneralizedXORGame p P Q) (n : ℕ)
    (f : ∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)) :
    Φ.powWinProb n f = ((pi fun _ : Fin n => Φ.dist).toOuterMeasure
      {q | ∀ r : Fin n, ∑ i : P, f i (fun s => (q s).fst i) r = (q r).snd}).toReal := by
  rw [powWinProb]

/-- Value of the `n`-fold conjunctive parallel repetition `Φ^{⊗n}`. -/
noncomputable def powValue [Fintype P] [∀ i, Finite (Q i)] [NeZero p]
    (Φ : GeneralizedXORGame p P Q) (n : ℕ) : ℝ :=
  ⨆ f : (∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)), Φ.powWinProb n f

theorem powValue_eq [Fintype P] [∀ i, Finite (Q i)] [NeZero p]
    (Φ : GeneralizedXORGame p P Q) (n : ℕ) :
    Φ.powValue n = ⨆ f : (∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)), Φ.powWinProb n f := by
  rw [powValue]

theorem powWinProb_nonneg [Fintype P] [∀ i, Finite (Q i)] [NeZero p]
    (Φ : GeneralizedXORGame p P Q) (n : ℕ)
    (f : ∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)) : 0 ≤ Φ.powWinProb n f :=
  ENNReal.toReal_nonneg

theorem powWinProb_le_one [Fintype P] [∀ i, Finite (Q i)] [NeZero p]
    (Φ : GeneralizedXORGame p P Q) (n : ℕ)
    (f : ∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)) : Φ.powWinProb n f ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _

theorem powWinProb_le_powValue [Fintype P] [∀ i, Finite (Q i)] [NeZero p]
    (Φ : GeneralizedXORGame p P Q) (n : ℕ)
    (f : ∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)) :
    Φ.powWinProb n f ≤ Φ.powValue n := by
  have : Finite (∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)) := inferInstance
  exact le_ciSup (Set.finite_range _).bddAbove f

/-- The `n`-fold parallel repetition value of a generalized XOR game is nonnegative. -/
theorem powValue_nonneg [Fintype P] [∀ i, Finite (Q i)] [NeZero p]
    (Φ : GeneralizedXORGame p P Q) (n : ℕ) : 0 ≤ Φ.powValue n :=
  (Φ.powWinProb_nonneg n fun _ _ _ => 0).trans (Φ.powWinProb_le_powValue n fun _ _ _ => 0)

/-- The complex **tensor bias** of `Φ` across finite coordinate index set `α` with character
weights `a : α → ZMod p` and `1`-bounded complex player strategies `F`. -/
@[expose] noncomputable def tensorBias [Fintype P] [DecidableEq P] [∀ i, Fintype (Q i)]
    [NeZero p] (Φ : GeneralizedXORGame p P Q) {α : Type*} [Fintype α] [DecidableEq α]
    (a : α → ZMod p) (F : ∀ i : P, (α → Q i) → ℂ) : ℂ :=
  ∑ q : α → (∀ i : P, Q i) × ZMod p,
    ((∏ r : α, (Φ.dist (q r)).toReal : ℝ) : ℂ) *
      (∏ r : α, ZMod.stdAddChar (-(a r * (q r).snd))) *
      (∏ i : P, F i (fun r => (q r).fst i))

private theorem stdAddChar_indicator {p : ℕ} [NeZero p] (x : ZMod p) :
    (if x = 0 then (1 : ℂ) else 0) = ((p : ℂ))⁻¹ * ∑ a : ZMod p, ZMod.stdAddChar (a * x) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar p), ZMod.card, Nat.cast_ite,
    Nat.cast_zero]
  split_ifs
  · exact (inv_mul_cancel₀ hp).symm
  · simp only [mul_zero]

theorem powWinProb_eq_sum_tensorBias [Fintype P] [DecidableEq P] [∀ i, Fintype (Q i)]
    [NeZero p] (Φ : GeneralizedXORGame p P Q) (n : ℕ)
    (f : ∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)) :
    (Φ.powWinProb n f : ℂ) =
      (((p : ℂ) ^ n)⁻¹) * ∑ a : Fin n → ZMod p,
        Φ.tensorBias a (fun i x => ∏ r : Fin n, ZMod.stdAddChar (a r * f i x r)) := by
  have hreal : Φ.powWinProb n f =
      ∑ q : Fin n → (∀ i : P, Q i) × ZMod p,
        if ∀ r : Fin n, ∑ i : P, f i (fun s => (q s).fst i) r = (q r).snd then
          ∏ r : Fin n, (Φ.dist (q r)).toReal
        else 0 := by
    rw [powWinProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Set.mem_ofPred_eq, pi_apply, ENNReal.toReal_prod]
  rw [hreal, Complex.ofReal_sum, Finset.mul_sum]
  simp only [tensorBias, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hind : (if ∀ r : Fin n, ∑ i : P, f i (fun s => (q s).fst i) r = (q r).snd then (1 : ℂ)
        else 0) =
      ∏ r : Fin n, (((p : ℂ))⁻¹ * ∑ c : ZMod p,
        ZMod.stdAddChar (c * ((∑ i : P, f i (fun s => (q s).fst i) r) - (q r).snd))) := by
    have hprod_ite : (∏ r : Fin n, if (∑ i : P, f i (fun s => (q s).fst i) r) - (q r).snd = 0
        then (1 : ℂ) else 0) =
        if ∀ r : Fin n, ∑ i : P, f i (fun s => (q s).fst i) r = (q r).snd then 1 else 0 := by
      by_cases hall : ∀ r : Fin n, ∑ i : P, f i (fun s => (q s).fst i) r = (q r).snd
      · rw [ite_eq_left hall]
        refine Finset.prod_eq_one fun r _ => ?_
        rw [ite_eq_left (sub_eq_zero.mpr (hall r))]
      · rw [ite_eq_right hall]
        push Not at hall
        obtain ⟨r, hr⟩ := hall
        refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
        rw [ite_eq_right (sub_ne_zero.mpr hr)]
    rw [← hprod_ite]
    refine Finset.prod_congr rfl fun r _ => stdAddChar_indicator _
  have hweight : ((if ∀ r : Fin n, ∑ i : P, f i (fun s => (q s).fst i) r = (q r).snd then
      ∏ r : Fin n, (Φ.dist (q r)).toReal else 0 : ℝ) : ℂ) =
      ((∏ r : Fin n, (Φ.dist (q r)).toReal : ℝ) : ℂ) *
        (if ∀ r : Fin n, ∑ i : P, f i (fun s => (q s).fst i) r = (q r).snd then 1 else 0) := by
    split_ifs <;> simp
  rw [hweight, hind, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, inv_pow, Fintype.prod_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hchar : (∏ r : Fin n, ZMod.stdAddChar
      (a r * ((∑ i : P, f i (fun s => (q s).fst i) r) - (q r).snd))) =
      (∏ r : Fin n, ZMod.stdAddChar (-(a r * (q r).snd))) *
        (∏ i : P, ∏ r : Fin n, ZMod.stdAddChar (a r * f i (fun s => (q s).fst i) r)) := by
    rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, Finset.mul_sum,
      Cslib.ForMathlib.AddChar.map_sum_eq_prod, mul_comm]
  rw [hchar]
  ring

/-- Restricting `tensorBias` from `Fin n` to the nonzero support `S = {r | a r ≠ 0}` by averaging
out the zero-character coordinates `Sᶜ`. -/
theorem norm_tensorBias_le_of_support [Fintype P] [DecidableEq P] [∀ i, Fintype (Q i)]
    [NeZero p] (Φ : GeneralizedXORGame p P Q) {n : ℕ} (a : Fin n → ZMod p)
    (F : ∀ i : P, (Fin n → Q i) → ℂ) (hF : ∀ i x, ‖F i x‖ ≤ 1)
    {B : ℝ}
    (hsub : ∀ (G : ∀ i : P, ({r : Fin n // a r ≠ 0} → Q i) → ℂ),
      (∀ i x, ‖G i x‖ ≤ 1) →
      ‖Φ.tensorBias (fun r : {r : Fin n // a r ≠ 0} => a r.val) G‖ ≤ B) :
    ‖Φ.tensorBias a F‖ ≤ B := by
  let S := {r : Fin n // a r ≠ 0}
  let T := {r : Fin n // ¬ a r ≠ 0}
  let R := (∀ i : P, Q i) × ZMod p
  let combine : (S → R) × (T → R) ≃ (Fin n → R) :=
    (Equiv.piEquivPiSubtypeProd (fun r : Fin n => a r ≠ 0) (fun _ => R)).symm
  let G (qT : T → R) : ∀ i : P, (S → Q i) → ℂ :=
    fun i xS => F i fun r => if h : a r ≠ 0 then xS ⟨r, h⟩ else (qT ⟨r, h⟩).fst i
  have hcombine_apply (qS : S → R) (qT : T → R) (r : Fin n) :
      combine (qS, qT) r = if h : a r ≠ 0 then qS ⟨r, h⟩ else qT ⟨r, h⟩ := rfl
  have hsum_eq : Φ.tensorBias a F =
      ∑ qT : T → R,
        ((∏ r : T, (Φ.dist (qT r)).toReal : ℝ) : ℂ) *
          Φ.tensorBias (fun r : S => a r.val) (G qT) := by
    unfold tensorBias
    rw [← Fintype.sum_equiv combine _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun qT _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun qS _ => ?_
    have hprod_dist : (∏ r : Fin n, (Φ.dist (combine (qS, qT) r)).toReal) =
        (∏ r : T, (Φ.dist (qT r)).toReal) * (∏ r : S, (Φ.dist (qS r)).toReal) := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun r : Fin n => a r ≠ 0), mul_comm]
      exact congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun r _ => by rw [hcombine_apply, dite_eq_right r.property])
        (Finset.prod_congr rfl fun r _ => by rw [hcombine_apply, dite_eq_left r.property])
    have hprod_char : (∏ r : Fin n, ZMod.stdAddChar (-(a r * (combine (qS, qT) r).snd))) =
        ∏ r : S, ZMod.stdAddChar (-(a r.val * (qS r).snd)) := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun r : Fin n => a r ≠ 0)]
      have hT1 : (∏ r : T, ZMod.stdAddChar (-(a r.val * (combine (qS, qT) r.val).snd))) = 1 :=
        Finset.prod_eq_one fun r _ => by
          rw [not_ne_iff.mp r.property, zero_mul, neg_zero, AddChar.map_zero_eq_one]
      rw [hT1, mul_one]
      exact Finset.prod_congr rfl fun r _ => by rw [hcombine_apply, dite_eq_left r.property]
    have hprod_F : (∏ i : P, F i fun r => (combine (qS, qT) r).fst i) =
        ∏ i : P, G qT i fun r => (qS r).fst i :=
      Finset.prod_congr rfl fun i _ => congrArg (F i) (funext fun r => by
        rw [hcombine_apply]; split_ifs <;> rfl)
    rw [hprod_dist, hprod_char, hprod_F, Complex.ofReal_mul]
    ring
  rw [hsum_eq]
  have hsum_w : (∑ qT : T → R, ∏ r : T, (Φ.dist (qT r)).toReal) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : T) (x : R) => (Φ.dist x).toReal)]
    exact Finset.prod_eq_one fun _ _ => Cslib.Probability.PMF.sum_toReal Φ.dist
  calc ‖∑ qT : T → R, ((∏ r : T, (Φ.dist (qT r)).toReal : ℝ) : ℂ) *
          Φ.tensorBias (fun r : S => a r.val) (G qT)‖
      ≤ ∑ qT : T → R, ‖((∏ r : T, (Φ.dist (qT r)).toReal : ℝ) : ℂ) *
          Φ.tensorBias (fun r : S => a r.val) (G qT)‖ := norm_sum_le _ _
    _ ≤ ∑ qT : T → R, (∏ r : T, (Φ.dist (qT r)).toReal) * B := by
        refine Finset.sum_le_sum fun qT _ => ?_
        have hw_nn : 0 ≤ ∏ r : T, (Φ.dist (qT r)).toReal :=
          Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn]
        exact mul_le_mul_of_nonneg_left (hsub (G qT) fun i xS => hF i _) hw_nn
    _ = (∑ qT : T → R, ∏ r : T, (Φ.dist (qT r)).toReal) * B := (Finset.sum_mul _ _ _).symm
    _ = B := by rw [hsum_w, one_mul]

end GeneralizedXORGame

end Cslib.PCP
