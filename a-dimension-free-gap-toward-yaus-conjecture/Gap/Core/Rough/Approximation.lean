module
public import Gap.Core.Rough.Floor
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! # Smooth approximation on a locally finite logarithmic product -/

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

instance ticks_sigma (T : ℝ) : SigmaFinite (ticks T) := by unfold ticks; infer_instance
instance ticks_compact (T : ℝ) : IsFiniteMeasureOnCompacts (ticks T) := by unfold ticks; infer_instance

abbrev law (T : ℝ) (n : ℕ) := (ticks T).prod (round n)
abbrev Path (n : ℕ) := ℝ × Amb n → ℝ

theorem smooth_L2 {F : Path n} (hf : MemLp F 2 (law T n)) :
    ∃ P : ℕ → Path n, (∀ j, ContDiff ℝ ∞ (P j)) ∧ (∀ j, MemLp (P j) 2 (law T n)) ∧
      Tendsto (fun j => ∫ q, (P j q-F q)^2 ∂law T n) atTop (𝓝 0) := by
  obtain ⟨A,hA,hLim⟩ := mem_closure_iff_seq_limit.mp
    ((Lp.dense_hasCompactSupport_contDiff (p := 2) (by norm_num)) (hf.toLp F))
  choose P he hK hP using hA
  refine ⟨P,hP,fun j => (memLp_congr_ae (he j)).mp (Lp.memLp (A j)),?_⟩
  have ht : Tendsto (fun j => ‖A j-hf.toLp F‖^2) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hLim).pow 2
  apply ht.congr
  intro j
  have he' : ⇑(A j-hf.toLp F) =ᵐ[law T n] (fun q => P j q-F q) := by
    filter_upwards [Lp.coeFn_sub (A j) (hf.toLp F),he j,hf.coeFn_toLp] with q hq ha hb
    rw [hq,Pi.sub_apply,ha,hb]
  simpa only [Real.norm_eq_abs,sq_abs] using lp_norm_sq_eq_of_ae _ _ he'

end YauGap.Rough
