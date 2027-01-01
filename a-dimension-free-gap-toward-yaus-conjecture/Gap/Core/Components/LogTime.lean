module
public import Gap.Core.Components.Trace
public import Gap.Core.Comparison.LogTime

/-! # The actual dt/t measure and central support in logarithmic coordinates -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Components
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open YauGap.Moving YauGap.Recovery YauGap.Endpoint YauGap.Comparison
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  {c C T D t l r : ℝ} {S : CommonPhysicalSources hn p h s ι}
  (B : Transport.Range S c C T)

theorem time_map (hT : 0 < T) :
    logTime T = (volume.restrict {r | Real.exp r ≤ T}).map Real.exp := by
  rw [Comparison.logTime_map hT,show Iic (Real.log T) = {r | Real.exp r ≤ T} from
    Set.ext fun _ => Real.le_log_iff_exp_le hT]

theorem time_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hT : 0 < T) (f : ℝ → E) :
    (∫ t, f t ∂logTime T) = ∫ r in {r | Real.exp r ≤ T}, f (Real.exp r) := by
  rw [time_map hT,Real.isOpenEmbedding_exp.measurableEmbedding.integral_map]

theorem time_integrable {E : Type*} [NormedAddCommGroup E] (hT : 0 < T) (f : ℝ → E) :
    Integrable f (logTime T) ↔
    Integrable (fun r => f (Real.exp r)) (volume.restrict {r | Real.exp r ≤ T}) := by
  rw [time_map hT,Real.isOpenEmbedding_exp.measurableEmbedding.integrable_map_iff]
  rfl

def radius (c C : ℝ) := max |Real.log c| |Real.log C|

theorem radius_nonneg (c C : ℝ) : 0 ≤ radius c C :=
  (abs_nonneg _).trans (le_max_left _ _)

include B in
theorem support_radius {x : Amb n} (hx : x ∈ centralBand c C s S.scale t) :
    |(commonMovingHeatLevel S B.hs).level t x| ≤ radius c C := by
  have hc := B.hc
  have hC := hc.trans_le B.hcc
  have hs := B.hs
  have hp := (mul_pos hc hs).trans_le hx.1
  have hl := Real.log_le_log (mul_pos hc hs) hx.1
  have hu := Real.log_le_log hp hx.2
  rw [Real.log_mul hc.ne' hs.ne'] at hl
  rw [Real.log_mul hC.ne' hs.ne'] at hu
  change |Real.log (S.scale t x)-Real.log s| ≤ max |Real.log c| |Real.log C|
  exact abs_le.mpr ⟨(neg_le.mpr ((neg_le_abs _).trans (le_max_left _ _))).trans
    (by linarith only [hl]), (sub_le_iff_le_add.mpr hu).trans ((le_abs_self _).trans
      (le_max_right _ _))⟩

end YauGap.Components
