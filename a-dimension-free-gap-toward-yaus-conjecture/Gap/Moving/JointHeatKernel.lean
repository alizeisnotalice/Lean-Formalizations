module

public import Gap.Core.Heat
public import Mathlib.Analysis.Calculus.FDeriv.Partial

@[expose] public noncomputable section

open Set Filter ContinuousLinearMap
open scoped Topology ContDiff

namespace YauGap.Moving

open YauGap.Heat

def positivePlane := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)

private theorem positivePlane_open : IsOpen positivePlane := isOpen_Ioi.prod isOpen_univ

/-- Joint positive-time derivatives of the Jacobi heat series. -/
theorem series_joint_hasFDerivAt {n : ℕ} (hn : 0 < n) (a b : ℕ) {z : ℝ × ℝ} (hz : 0 < z.1) :
    HasFDerivAt (fun p : ℝ × ℝ => series n a b p.1 p.2)
      (series n (a+1) b z.1 z.2 • fst ℝ ℝ ℝ + series n a (b+1) z.1 z.2 • snd ℝ ℝ ℝ) z := by
  let F₁ := fun l r => series n (a+1) b l r • ContinuousLinearMap.id ℝ ℝ
  let F₂ := fun l r => series n a (b+1) l r • ContinuousLinearMap.id ℝ ℝ
  have hf₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 z, HasFDerivAt
      (fun l => series n a b l p.2) (F₁ p.1 p.2) p.1 := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hz)] with p hp
    have hd := (series_deriv_t hn a b hp p.2).hasFDerivAt
    convert hd using 1
    ext y
    simp [F₁,mul_comm]
  have hf₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 z, HasFDerivAt
      (series n a b p.1) (F₂ p.1 p.2) p.2 := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hz)] with p hp
    have hd := (series_deriv_r hn a b hp p.2).hasFDerivAt
    convert hd using 1
    ext y
    simp [F₂,mul_comm]
  have hf₁c : ContinuousAt (Function.uncurry F₁) z :=
    (series_continuousAt hn (a+1) b hz z.2).smul continuousAt_const
  have hf₂c : ContinuousAt (Function.uncurry F₂) z :=
    (series_continuousAt hn a (b+1) hz z.2).smul continuousAt_const
  have h := (hasStrictFDerivAt_uncurry_coprod (f := series n a b) (f₁ := F₁) (f₂ := F₂) hf₁ hf₂ hf₁c hf₂c).hasFDerivAt
  let D := series n (a+1) b z.1 z.2 • fst ℝ ℝ ℝ + series n a (b+1) z.1 z.2 • snd ℝ ℝ ℝ
  have hEq : (F₁ z.1 z.2).coprod (F₂ z.1 z.2) = D := by
    apply ContinuousLinearMap.ext
    intro y
    rfl
  change HasFDerivAt (fun p : ℝ × ℝ => series n a b p.1 p.2)
    ((F₁ z.1 z.2).coprod (F₂ z.1 z.2)) z at h
  rwa [hEq] at h

theorem series_joint_smooth {n : ℕ} (hn : 0 < n) (a b : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => series n a b z.1 z.2) positivePlane := by
  apply contDiffOn_infty.mpr
  intro k
  induction k generalizing a b with
  | zero =>
    exact contDiffOn_zero.mpr (fun z hz => (series_continuousAt hn a b hz.1 z.2).continuousWithinAt)
  | succ k ih =>
    rw [Nat.cast_succ]
    have D (z : ℝ × ℝ) (hz : z ∈ positivePlane) := series_joint_hasFDerivAt hn a b hz.1
    apply contDiffOn_succ_of_fderivWithin
      (fun z hz => (D z hz).differentiableAt.differentiableWithinAt) (by simp)
    have hc₁ : ContDiffOn ℝ (k : ℕ) (fun _ : ℝ × ℝ => fst ℝ ℝ ℝ) positivePlane := contDiffOn_const
    have hc₂ : ContDiffOn ℝ (k : ℕ) (fun _ : ℝ × ℝ => snd ℝ ℝ ℝ) positivePlane := contDiffOn_const
    refine ((ih (a+1) b).smul hc₁ |>.add ((ih a (b+1)).smul hc₂)).congr ?_
    intro z hz
    exact (D z hz).hasFDerivWithinAt.fderivWithin (positivePlane_open.uniqueDiffOn z hz)

theorem kernel_joint_smooth {n : ℕ} (hn : 0 < n) :
    ContDiffOn ℝ ∞ (fun p : (ℝ × Amb n) × Amb n => kernel n p.1.1 p.1.2 p.2)
      (((Ioi (0 : ℝ)) ×ˢ univ) ×ˢ univ) := by
  have hc : ContDiff ℝ ∞ (fun p : (ℝ × Amb n) × Amb n => (p.1.1,coord p.1.2 p.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk
      ((coord_pair_smooth n).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  exact (series_joint_smooth hn 0 0).comp hc.contDiffOn (fun z hz => ⟨hz.1.1,mem_univ _⟩)

end YauGap.Moving
