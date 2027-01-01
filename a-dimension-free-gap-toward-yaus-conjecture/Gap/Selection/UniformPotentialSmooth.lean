module

public import Gap.Selection.UniformPotentialResolvent

@[expose] public noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace YauGap.Selection

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- Smooth dependence on both a positive potential and the forcing on a fixed
rotated sphere. The constant comparison shift stays fixed in this statement. -/
theorem contDiffAt_uniformPotentialResolvent
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {σ g : P → UnitValues n} {p : P} (hσ : ContDiffAt ℝ ∞ σ p)
    (hg : ContDiffAt ℝ ∞ g p) (hpos : ∀ q, 0 < σ p q ∧ σ p q ≤ a) :
    ContDiffAt ℝ ∞ (fun z => uniformPotentialResolvent a b (σ z) (g z)) p := by
  letI : NormedSpace ℝ (UnitValues n →L[ℝ] UnitValues n) := ContinuousLinearMap.toNormedSpace
  let K := uniformRoundResolvent n a b
  let W (z : P) : UnitValues n →L[ℝ] UnitValues n := 1 - uniformPotentialPerturbation a b (σ z)
  have hW : ContDiffAt ℝ ∞ W p := by
    unfold W uniformPotentialPerturbation
    let L : UnitValues n →L[ℝ] (UnitValues n →L[ℝ] UnitValues n) :=
      ContinuousLinearMap.mul ℝ (UnitValues n)
    have hL : ContDiff ℝ ∞ L :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := UnitValues n)
        (F := UnitValues n →L[ℝ] UnitValues n) (n := ∞) L
    have hB : ContDiffAt ℝ ∞ (fun z => L (a • 1 - σ z)) p :=
      hL.contDiffAt.comp p (contDiffAt_const.sub hσ)
    have hKB : ContDiffAt ℝ ∞ (fun z => K.comp (L (a • 1 - σ z))) p :=
      (show ContDiffAt ℝ ∞ (fun _ : P => K) p from contDiffAt_const).clm_comp hB
    exact contDiffAt_const.sub hKB
  obtain ⟨U, hU⟩ := isUnit_one_sub_uniformPotentialPerturbation ha hb (σ p) hpos
  have hi : ContDiffAt ℝ ∞ (Ring.inverse ∘ W) p := by
    apply ContDiffAt.comp p _ hW
    rw [show W p = U.val from hU.symm]
    exact contDiffAt_ringInverse (R := UnitValues n →L[ℝ] UnitValues n) ℝ U
  exact hi.clm_apply (K.contDiff.contDiffAt.comp p hg)

end YauGap.Selection
