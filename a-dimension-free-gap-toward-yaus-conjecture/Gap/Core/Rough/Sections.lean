module
public import Gap.Core.Rough.Band

/-! # Volume costs of measurable time slices and the true product norm -/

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

def slice (F : Path n) (a : ℝ) (x : Amb n) := F (a,x)

theorem slices {F : Path n} (hf : MemLp F 2 (law T n)) :
    ∀ᵐ a ∂ticks T, MemLp (slice F a) 2 (round n) := by
  filter_upwards [hf.integrable_sq.prod_right_ae, hf.aestronglyMeasurable.prodMk_left] with a hi hm
  exact (memLp_two_iff_integrable_sq hm).mpr hi

theorem slice_integrable {F : Path n} (hf : MemLp F 2 (law T n)) :
    Integrable (fun a => ∫ x, slice F a x^2 ∂round n) (ticks T) :=
  hf.integrable_sq.integral_prod_left

theorem slice_integral {F : Path n} (hf : MemLp F 2 (law T n)) :
    (∫ a, ∫ x, slice F a x^2 ∂round n ∂ticks T) = ∫ q, F q^2 ∂law T n :=
  (integral_prod _ hf.integrable_sq).symm

theorem slice_mem {F : Path n} (hF : Regular V B T F) (a : ℝ) :
    MemLp (slice F a) 2 (round n) := memLp_roundSupport (round_support n) (hF.smooth a).continuous

end YauGap.Rough
