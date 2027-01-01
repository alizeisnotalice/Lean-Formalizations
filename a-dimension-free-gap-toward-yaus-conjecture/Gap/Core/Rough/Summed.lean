module
public import Gap.Core.Rough.ValueLimit

/-! # The summed part of M.15 for measurable L² sources on moving levels -/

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
variable {B T r t D : ℝ} {V : MovingHeatLevel n}
  {hn : 0 < n} {F G : Path n} {N : ℝ → ℝ} {J K : JetLp n}

theorem M15_sum (hB : 0 ≤ B) :
    ∃ D, 0 < D ∧ ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n)
    {T r : ℝ}, Window V T r → ∀ F : Path n, Measurable F → MemLp F 2 (law T n) →
    Near V B T F → ∀ N : ℝ → ℝ, Integrable (fun a => N a^2) (ticks T) →
    (∀ᵐ a ∂ticks T, fits r F N a) →
    ∃ K : JetLp n, K ∈ graph n ∧ value K =ᵐ[round n] potential T r F ∧
      ‖K‖^2 ≤ D*(∫ a,N a^2 ∂ticks T) := by
  have hb : 0 ≤ B+195 := by positivity
  obtain ⟨D,hD,h⟩ := uniform hb
  refine ⟨2*D,by positivity,?_⟩
  intro n hn V T r H F hm hF hs N hi hN
  obtain ⟨G,hG,he⟩ := near_approx H.limit₂ hB hF hs
  choose J hJ hint using fun k => output_exists hn hb H (hG k)
  obtain ⟨K,hK,hLim,hbnd⟩ := h.limit hD H hF hG hJ he hi hN
  have heq (k : ℕ) : value (J k) =ᵐ[round n] potential T r (G k) :=
    (hJ k).value_eq H (hG k) (hint k)
  exact ⟨K,hK,value_limit hn H hm hF hG heq he hLim,hbnd⟩

end YauGap.Rough
