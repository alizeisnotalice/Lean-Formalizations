module
public import Gap.Core.Rough.Approximation
public import Gap.Core.Rough.Mask

/-! # A common enlarged support with global L² convergence -/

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

def Near (V : MovingHeatLevel n) (B T : ℝ) (F : Path n) : Prop :=
  ∀ᵐ q ∂law T n, B < |V.level (Real.exp q.1) q.2| → F q = 0

structure Regular (V : MovingHeatLevel n) (B T : ℝ) (F : Path n) : Prop where
  meas : Measurable F
  smooth : ∀ a, ContDiff ℝ ∞ (fun x => F (a,x))
  square : MemLp F 2 (law T n)
  support : ∀ a, Real.exp a ≤ T → ∀ x, ‖x‖ = Real.sqrt n →
    B < |V.level (Real.exp a) x| → F (a,x) = 0

theorem Regular.sub {F G : Path n} (hF : Regular V B T F) (hG : Regular V B T G) :
    Regular V B T (F-G) := by
  refine ⟨hF.meas.sub hG.meas,fun a => (hF.smooth a).sub (hG.smooth a),
    hF.square.sub hG.square,?_⟩
  intro a ha x hx hb
  rw [Pi.sub_apply,hF.support a ha x hx hb,hG.support a ha x hx hb,sub_zero]

theorem near_approx (hT : 2*T ≤ V.limit) (hB : 0 ≤ B) {F : Path n}
    (hf : MemLp F 2 (law T n)) (hs : Near V B T F) :
    ∃ G : ℕ → Path n, (∀ k, Regular V (B+195) T (G k)) ∧
      Tendsto (fun k => ∫ q, (G k q-F q)^2 ∂law T n) atTop (𝓝 0) := by
  obtain ⟨χ,hχ⟩ := mask_exists V hT hB
  obtain ⟨P,hP,hP₂,hPL⟩ := smooth_L2 hf
  let G (k : ℕ) (q : ℝ × Amb n) := χ q.1 q.2*P k q
  have hm (k : ℕ) : Measurable (G k) := hχ.meas.mul (hP k).continuous.measurable
  have hL (a : ℝ) (x : Amb n) : ‖χ a x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hχ.range a x).1]
    exact (hχ.range a x).2
  have hG (k : ℕ) : MemLp (G k) 2 (law T n) := by
    refine (hP₂ k).mono (hm k).aestronglyMeasurable ?_
    filter_upwards with q
    unfold G; rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hL _ _)
  refine ⟨G,fun k => ⟨hm k,fun a => (hχ.smooth a).mul
    ((hP k).comp (contDiff_const.prodMk contDiff_id)),hG k,?_⟩,?_⟩
  · intro a ha x hx hb
    simp only [G,hχ.zero a ha x hx hb,zero_mul]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hPL
    (fun _ => integral_nonneg fun _ => sq_nonneg _)
  intro k
  apply integral_mono_ae (((hG k).sub hf).integrable_sq) (((hP₂ k).sub hf).integrable_sq)
  filter_upwards [hs,Measure.quasiMeasurePreserving_fst.ae (ticks_ae T),
    Measure.quasiMeasurePreserving_snd.ae (round_support n)] with q hq ha hx
  change (χ q.1 q.2*P k q-F q)^2 ≤ (P k q-F q)^2
  rcases lt_or_ge B |V.level (Real.exp q.1) q.2| with hb|hb
  · rw [hq hb,sub_zero,sub_zero,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hχ.range _ _).1 (hχ.range _ _).2)
  · rw [hχ.one q.1 ha q.2 hx hb,one_mul]

end YauGap.Rough
