module
public import Gap.Core.Rough.Band
public import Gap.Core.Components.Scale

/-! # Approximation in volume gives convergence in the short-time negative norm -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Rough
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Components
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open YauGap.Moving YauGap.Endpoint YauGap.Recovery
variable {B T r t : ℝ} {V : MovingHeatLevel n}

def lTwo (F : Amb n → ℝ) := Real.sqrt (∫ x, F x^2 ∂round n)

theorem lTwo_sq (f : Amb n → ℝ) : lTwo f^2 = ∫ x,f x^2 ∂round n :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem dual_lTwo (ht : t ∈ Ioc 0 1) (hf : MemLp f 2 (round n)) :
    DualBound t f (lTwo f) := by
  intro Y hY
  have hY₂ := memLp_roundSupport (round_support n) hY.continuous
  have hYb : (∫ x, Y x^2 ∂round n) ≤ scalarFirstEnergy t Y := by
    apply integral_mono hY₂.integrable_sq (energy_integrable hY t)
    intro x
    have hi : 1 ≤ t⁻¹ := by simpa only [one_div] using (one_le_div ht.1).mpr ht.2
    exact (le_mul_of_one_le_left (sq_nonneg (Y x)) hi).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  apply abs_integral_le_integral_abs.trans
  simp_rw [abs_mul]
  exact (integral_abs_mul_le_sqrt_mul_sqrt hf hY₂).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hYb) (Real.sqrt_nonneg _))

theorem dual_approx (ht : t ∈ Ioc 0 1) (hf : MemLp f 2 (round n)) (hg : MemLp g 2 (round n))
    {N : ℝ} (h : DualBound t f N) : DualBound t g (N+lTwo (g-f)) := by
  intro Y hY
  have hY₂ := memLp_roundSupport (round_support n) hY.continuous
  have hsum : (∫ x, g x*Y x ∂round n) =
      (∫ x, f x*Y x ∂round n) + ∫ x, (g-f) x*Y x ∂round n := by
    rw [← integral_add (f := fun x => f x*Y x) (g := fun x => (g-f) x*Y x) (hf.integrable_mul hY₂) ((hg.sub hf).integrable_mul hY₂)]
    apply integral_congr_ae
    filter_upwards with x
    rw [Pi.sub_apply]
    ring
  rw [hsum,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h _ hY) (dual_lTwo ht (hg.sub hf) _ hY))

end YauGap.Rough
