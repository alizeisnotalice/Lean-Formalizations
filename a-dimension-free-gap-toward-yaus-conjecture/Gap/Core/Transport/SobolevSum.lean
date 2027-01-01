module
public import Gap.Core.Transport.Add

/-! # The actual first-order graph of the common quartic and its cutoff -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transport
open scoped ENNReal
open YauGap.Comparison YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  {c C T D t l r : ℝ} {Z : ℝ → Amb n → ℝ}
  {S : CommonPhysicalSources hn p h s ι}
variable (B : Range S c C T)

variable {ψ : ℝ → Amb n → ℝ} {dψ : ℝ → Amb n → Amb n}
open scoped TensorProduct

theorem hOne_zero (n : ℕ) : VolumeHOne (0 : Amb n → ℝ) 0 := by
  refine ⟨MemLp.zero, MemLp.zero, fun _ _ => 0, fun _ => contDiff_const, ?_, ?_⟩
  · simp
  · simp [gradS,gradient]

theorem hOne_smul {df : Amb n → Amb n} (hf : VolumeHOne f df) (a : ℝ) :
    VolumeHOne (a • f) (a • df) := by
  have ht := volumeHOne_mul_smooth hf (η := fun _ => a) contDiff_const
  apply volumeHOne_congr_ae ht
  · filter_upwards with x
    exact mul_comm _ _
  · filter_upwards with x
    simp [gradS,gradient]

theorem hOne_sum {J : Type*} (I : Finset J) (v : J → Amb n → ℝ)
    (dv : J → Amb n → Amb n) (g : J → ℝ) (hv : ∀ i, VolumeHOne (v i) (dv i)) :
    VolumeHOne (∑ i ∈ I, g i • v i) (∑ i ∈ I, g i • dv i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using hOne_zero n
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact hOne_add (hOne_smul (hv i) _) ih

theorem common_hOne (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s) :
    VolumeHOne S.weight (commonGradient S) := by
  let W (i : ι) := (S.component i).weight
  let dW (i : ι) := obstacleWeightedGrad (S.component i).b p (S.component i).u
  have hi (i : ι) : VolumeHOne (W i) (dW i) := by
    let O := S.component i
    apply obstacle_volumeHOne_actual p O.u O.b O.M
    filter_upwards [obstacle_solution_below hn p h hs.le O.ε_pos.le O.obstacle_eq,
      O.source_bound] with y hy hz
    exact hy.trans ((le_abs_self _).trans hz)
  apply volumeHOne_congr_ae (hOne_sum S.indices W dW S.c hi)
  · filter_upwards with x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  · filter_upwards with x
    simp only [Finset.sum_apply,Pi.smul_apply]
    rfl

theorem product_hOne (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    (hψ : ContDiff ℝ ∞ (ψ t)) :
    VolumeHOne (S.weight * ψ t) (cutDerivative S ψ (fun a => gradS (ψ a)) t) :=
  volumeHOne_mul_smooth (common_hOne S hs) hψ

end YauGap.Transport
