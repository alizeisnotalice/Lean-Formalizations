module
public import Gap.Core.Rough.Existence

/-! # A uniform constant for the closed time pairing on arbitrary regular differences -/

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

def Contract (B D : ℝ) : Prop :=
  ∀ {n : ℕ} {hn : 0 < n} {V : MovingHeatLevel n} {T r : ℝ} {F : Path n} {J : JetLp n}
    {N : ℝ → ℝ}, Window V T r → Regular V B T F → Output hn r T F J →
    Integrable (fun a => (N a)^2) (ticks T) →
    (∀ᵐ a ∂ticks T, fits r F N a) →
    ‖J‖^2 ≤ D*(∫ a,(N a)^2 ∂ticks T)

theorem uniform (hB : 0 ≤ B) : ∃ D, 0 < D ∧ Contract B D := by
  obtain ⟨C,hC,hV⟩ := M15_scalar hB
  refine ⟨C^2,by positivity,?_⟩
  intro n hn V T r F J N H hF hJ hi h
  obtain ⟨M,hM,hM'⟩ := extend H hF h
  have he : (fun a => M a^2) =ᵐ[ticks T] (fun a => N a^2) :=
    hM.mono fun a ha => congrArg (fun x : ℝ => x^2) ha
  obtain ⟨_,_,K,hK,hb,hk⟩ := hV n hn V T H.pos H.short r H.fraction.1 H.fraction.2 H.limit
    (slice F) hF.smooth hF.meas hF.support M (hi.congr he.symm) hM'
  have hEq : J = K := hJ.unique ⟨hK,hJ.int,hk⟩
  rw [hEq,← integral_congr_ae he]
  have hb' := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rwa [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hb'

theorem Contract.basic (h : Contract B D) (H : Window V T r) (hF : Regular V B T F)
    (hJ : Output hn r T F J) : ‖J‖^2 ≤ D*(∫ q,F q^2 ∂law T n) := by
  rw [← lTwo_eq hF.square]
  exact h H hF hJ (lTwo_integrable hF.square) ((ticks_ae T).mono fun _ => H.basic hF)

theorem Contract.difference (h : Contract B D) (H : Window V T r) (hF : Regular V B T F)
    (hG : Regular V B T G) (hJ : Output hn r T F J) (hK : Output hn r T G K) :
    ‖J-K‖^2 ≤ D*(∫ q,(F q-G q)^2 ∂law T n) :=
  h.basic H (hF.sub hG) (hJ.sub H.fraction.1 hF hG hK)

end YauGap.Rough
