module
public import Gap.Core.Rough.Bound

/-! # Approximation with squared costs, including a nonmeasurable choice of sign -/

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

theorem dual_mono {N M : ℝ} (h : DualBound t f N) (hm : N ≤ M) : DualBound t f M :=
  fun Y hY => (h Y hY).trans (mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg _))

def error (T : ℝ) (F G : Path n) : ℝ := ∫ q, (F q-G q)^2 ∂law T n

theorem error_bound {P : Path n} (hF : MemLp F 2 (law T n)) (hG : MemLp G 2 (law T n))
    (hp : MemLp P 2 (law T n)) :
    error T F G ≤ 2*(error T F P + error T G P) := by
  have hi : Integrable (fun q => (F q-P q)^2) (law T n) := (hF.sub hp).integrable_sq
  have hj : Integrable (fun q => (G q-P q)^2) (law T n) := (hG.sub hp).integrable_sq
  unfold error
  rw [← integral_add hi hj,← integral_const_mul]
  apply integral_mono ((hF.sub hG).integrable_sq) ((hi.add hj).const_mul 2)
  intro q
  change (F q-G q)^2 ≤ 2*((F q-P q)^2+(G q-P q)^2)
  linarith only [sq_nonneg (F q+G q-2*P q)]

theorem Contract.approx (h : Contract B D) (H : Window V T r) (hG : Regular V B T G)
    (hJ : Output hn r T G J) (hF : MemLp F 2 (law T n))
    (hi : Integrable (fun a => (N a)^2) (ticks T)) (hN : ∀ᵐ a ∂ticks T, fits r F N a) :
    ‖J‖^2 ≤ D*(2*((∫ a,N a^2 ∂ticks T)+error T G F)) := by
  let E (a : ℝ) := lTwo (slice (G-F) a)
  let M (a : ℝ) := Real.sqrt (2*(N a^2+E a^2))
  have he : (fun a => M a^2) = (fun a => 2*(N a^2+E a^2)) :=
    funext fun _ => Real.sq_sqrt (by positivity)
  have hg : Integrable (fun a => E a^2) (ticks T) := lTwo_integrable (hG.square.sub hF)
  have hm : Integrable (fun a => M a^2) (ticks T) := by rw [he]; exact (hi.add hg).const_mul 2
  have hM : ∀ᵐ a ∂ticks T, fits r G M a := by
    filter_upwards [hN,slices hF,ticks_ae T] with a ha hf hT
    refine ⟨Real.sqrt_nonneg _,dual_mono (dual_approx (H.size hT) hf (slice_mem hG a) ha.2) ?_⟩
    change N a+E a ≤ Real.sqrt _
    apply Real.le_sqrt_of_sq_le
    linarith only [sq_nonneg (N a-E a)]
  apply (h H hG hJ hm hM).trans_eq
  rw [he,integral_const_mul,integral_add hi hg]
  rw [show (∫ a,E a^2 ∂ticks T) = error T G F from lTwo_eq (hG.square.sub hF)]

end YauGap.Rough
