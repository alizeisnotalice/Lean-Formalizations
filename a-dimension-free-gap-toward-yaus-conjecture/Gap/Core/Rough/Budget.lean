module
public import Gap.Core.Rough.Dual
public import Gap.Core.Rough.Sections

/-! # Extending a dual estimate across a time null set -/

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

structure Window (V : MovingHeatLevel n) (T r : ℝ) : Prop where
  pos : 0 < T
  short : T ≤ 1
  fraction : r ∈ Ioc 0 1
  limit : 2*(1+r)*T ≤ V.limit

theorem Window.limit₂ (H : Window V T r) : 2*T ≤ V.limit := by
  nlinarith only [H.limit,mul_nonneg H.fraction.1.le H.pos.le]

theorem Window.size (H : Window V T r) {a : ℝ} (ha : Real.exp a ≤ T) :
    r*Real.exp a ∈ Ioc 0 1 :=
  ⟨mul_pos H.fraction.1 (Real.exp_pos _),
    (mul_le_of_le_one_left (Real.exp_pos _).le H.fraction.2).trans (ha.trans H.short)⟩

def fits (r : ℝ) (F : Path n) (N : ℝ → ℝ) (a : ℝ) :=
  0 ≤ N a ∧ DualBound (r*Real.exp a) (slice F a) (N a)

theorem Window.basic (H : Window V T r) (hF : Regular V B T F) {a : ℝ}
    (ha : Real.exp a ≤ T) :
    fits r F (fun b => lTwo (slice F b)) a :=
  ⟨Real.sqrt_nonneg _, dual_lTwo (H.size ha) (slice_mem hF a)⟩

theorem lTwo_integrable (hf : MemLp F 2 (law T n)) :
    Integrable (fun a => lTwo (slice F a)^2) (ticks T) := by
  simp_rw [lTwo_sq]
  exact slice_integrable hf

theorem lTwo_eq (hf : MemLp F 2 (law T n)) :
    (∫ a, lTwo (slice F a)^2 ∂ticks T) = ∫ q,F q^2 ∂law T n := by
  simp_rw [lTwo_sq]
  exact slice_integral hf

theorem extend (H : Window V T r) (hF : Regular V B T F)
    (h : ∀ᵐ a ∂ticks T, fits r F N a) :
    ∃ M : ℝ → ℝ, M =ᵐ[ticks T] N ∧ ∀ a, Real.exp a ≤ T → fits r F M a := by
  classical
  refine ⟨fun a => if fits r F N a then N a else lTwo (slice F a),?_,?_⟩
  · filter_upwards [h] with a ha
    simp [ha]
  · intro a ha
    by_cases h₁ : fits r F N a
    · have h₂ := h₁
      unfold fits at h₁ ⊢
      simp only [if_pos h₁]; exact h₁
    · have h₂ := H.basic hF ha
      unfold fits at h₁ h₂ ⊢
      simp only [if_neg h₁]; exact h₂

end YauGap.Rough
