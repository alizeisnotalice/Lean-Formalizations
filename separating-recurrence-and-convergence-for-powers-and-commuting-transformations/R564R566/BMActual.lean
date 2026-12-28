/- 
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger.
Selected exact original Lemma 3.5 receiver from ParallelRepetition.lean at
bdf043a145ea030aae3e4a2908dd2466e9087d64.
-/
module
public import CslibFrontier.Computability.PCP.KPlayerXOR.Gluing
public section
namespace Cslib.PCP.GeneralizedXORGame
open Finset
/-- Tensorized Cauchy–Schwarz decay with explicit support-size threshold `d`
([Braverman and Minzer, §3.3 Lemma 3.5][BravermanMinzer2026]): if `Φ` has an ordered contradiction
of length `N` on a nonempty player set `P`, then there exists `ε ∈ (0, 1]` such that
`‖Φ.tensorBias a F‖ ≤ (1 - ε) ^ d` whenever `a : Fin n → ZMod p` has at least `d` nonzero
coordinates and `F` is `1`-bounded. -/
theorem exists_tensorBias_le_pow_of_orderedContradiction {p : ℕ} [Fact p.Prime] {N : ℕ}
    {P : Type*} [Fintype P] [DecidableEq P] [Nonempty P] {Q : P → Type*} [∀ i, Fintype (Q i)]
    (Φ : GeneralizedXORGame p P Q) (R : OrderedContradiction Φ N) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ (n d : ℕ) (a : Fin n → ZMod p),
        d ≤ (Finset.univ.filter fun r : Fin n => a r ≠ 0).card →
        ∀ (F : ∀ i : P, (Fin n → Q i) → ℂ), (∀ i x, ‖F i x‖ ≤ 1) →
          ‖Φ.tensorBias a F‖ ≤ (1 - ε) ^ d := by
  obtain ⟨ρ, hρ_nn, hρ_lt, hdecay⟩ := exists_tensorBias_decay_of_orderedContradiction Φ R
  refine ⟨1 - ρ, sub_pos.mpr hρ_lt, sub_le_self 1 hρ_nn, fun n d a hd F hF => ?_⟩
  rw [sub_sub_cancel]
  refine (Φ.norm_tensorBias_le_of_support a F hF fun G hG => ?_).trans
    (pow_le_pow_of_le_one hρ_nn hρ_lt.le hd)
  have hcard : Fintype.card {r : Fin n // a r ≠ 0} =
      (Finset.univ.filter fun r : Fin n => a r ≠ 0).card := Fintype.card_subtype _
  rw [← hcard]
  exact hdecay {r : Fin n // a r ≠ 0} (fun r => a r.val) (fun r => r.property) G hG

end Cslib.PCP.GeneralizedXORGame
