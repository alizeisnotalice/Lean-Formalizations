module

public import Gap.Recovery.WeakPositiveTraceFields
public import Gap.Selection.RankThreeJet

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {n : ℕ}

abbrev TensorCovariantJet (n : ℕ) := PiLp 2 (fun _ : Fin (n+2) => TensorCoordinates n)

def tensorCovariantJet (Y : Amb n → End n) (x : Amb n) : TensorCovariantJet n :=
  WithLp.toLp 2 (fun i : Fin (n+2) => roundTensorCovD Y x (coordinateVector i))

theorem tensorCovariantJet_continuous {Y : Amb n → End n} (hY : ContDiff ℝ ∞ Y) :
    Continuous (tensorCovariantJet Y) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+2) => TensorCoordinates n)).symm.continuous.comp
  apply continuous_pi
  intro i
  exact (continuous_roundTensorCovD hY).clm_apply (continuous_const (y := coordinateVector i))

/-- The completed physical tensor test retains the full square norm
over coordinate base directions of the covariant derivative. -/
def VolumeSymmetricTensorHOne (Y : Amb n → TensorCoordinates n) (g : Amb n → TensorCovariantJet n) : Prop :=
  MemLp Y 2 (round n) ∧ MemLp g 2 (round n) ∧
  ∃ U : ℕ → Amb n → End n,
    (∀ j,IsRoundSymmetricTensor (U j)) ∧
    Tendsto (fun j => ∫ x,‖Geometry.tensorCoordinates (U j x)-Y x‖^2 ∂round n) atTop (𝓝 0) ∧
    Tendsto (fun j => ∫ x,‖tensorCovariantJet (U j) x-g x‖^2 ∂round n) atTop (𝓝 0)

theorem round_positive_trace_weak_symmetricTensor (hn : 0 < n)
    {F : Amb n → ℝ} (hF : Integrable F (round n)) (hF₀ : 0 ≤ᵐ[round n] F)
    {Y : Amb n → TensorCoordinates n} {g : Amb n → TensorCovariantJet n} (h : VolumeSymmetricTensorHOne Y g)
    {l B : ℝ} (hl : 0 < l) (hB : 0 ≤ B)
    (hHeat : ∀ᵐ x ∂round n, positiveHeatPrimitive n l F x ≤ ENNReal.ofReal B) :
    Integrable (fun x => F x*‖Y x‖^2) (round n) ∧
      (∫ x,F x*‖Y x‖^2 ∂round n) ≤
        B/(1-Real.exp (-1))*(∫ x,l⁻¹*‖Y x‖^2+‖g x‖^2 ∂round n) := by
  obtain ⟨hY,hg,U,hU,hMass,hGrad⟩ := h
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  let V := fun j x => J (U j x)
  let D := fun j => tensorCovariantJet (U j)
  have hV (j : ℕ) : ContDiff ℝ ∞ (V j) := J.contDiff.comp (hU j).smooth
  have hDc (j : ℕ) : Continuous (D j) := tensorCovariantJet_continuous (hU j).smooth
  refine round_positive_trace_closed_section hF hF₀ hY hg
    (fun j => memLp_roundSupport (round_support n) (hV j).continuous)
    (fun j => memLp_roundSupport (round_support n) (hDc j)) hMass hGrad hl hB ?_
  intro j
  apply round_positive_trace_integrable_field hn hF hF₀ (hV j) (fun x => ‖D j x‖^2)
    ((hDc j).norm.pow 2) _ hl hB hHeat
  intro ε hε x hx
  have hG := regularizedLength_gradS_bound hε (hV j) (roundTensorCovD (U j) x)
    (roundTensorCovD_metric (hU j) hx)
  refine (pow_le_pow_left₀ (norm_nonneg _) hG 2).trans ?_
  change ‖roundTensorCovD (U j) x‖^2 ≤ ‖tensorCovariantJet (U j) x‖^2
  rw [PiLp.norm_sq_eq_of_L2]
  exact round_opNorm_sq_le_sum_basis (roundTensorCovD (U j) x)

/-- Third-rank tests in the completion for the true normalized Lie
derivatives used in the physical heat dual. -/
def VolumeRankThreeHOne (Y : Amb n → RankThree n) (g : Amb n → RankThreeLieJetSpace n) : Prop :=
  MemLp Y 2 (round n) ∧ MemLp g 2 (round n) ∧
  ∃ U : ℕ → Amb n → RankThree n,
    (∀ j,ContDiff ℝ ∞ (U j)) ∧
    Tendsto (fun j => ∫ x,‖U j x-Y x‖^2 ∂round n) atTop (𝓝 0) ∧
    Tendsto (fun j => ∫ x,‖rankThreeJet (U j) x-g x‖^2 ∂round n) atTop (𝓝 0)

theorem round_positive_trace_weak_rankThree (hn : 0 < n)
    {F : Amb n → ℝ} (hF : Integrable F (round n)) (hF₀ : 0 ≤ᵐ[round n] F)
    {Y : Amb n → RankThree n} {g : Amb n → RankThreeLieJetSpace n} (h : VolumeRankThreeHOne Y g)
    {l B : ℝ} (hl : 0 < l) (hB : 0 ≤ B)
    (hHeat : ∀ᵐ x ∂round n, positiveHeatPrimitive n l F x ≤ ENNReal.ofReal B) :
    Integrable (fun x => F x*‖Y x‖^2) (round n) ∧
      (∫ x,F x*‖Y x‖^2 ∂round n) ≤
        B/(1-Real.exp (-1))*(∫ x,l⁻¹*‖Y x‖^2+‖g x‖^2 ∂round n) := by
  obtain ⟨hY,hg,U,hU,hMass,hGrad⟩ := h
  let D := fun j => rankThreeJet (U j)
  have hDc (j : ℕ) : Continuous (D j) := rankThreeJet_continuous (hU j)
  refine round_positive_trace_closed_section hF hF₀ hY hg
    (fun j => memLp_roundSupport (round_support n) (hU j).continuous)
    (fun j => memLp_roundSupport (round_support n) (hDc j)) hMass hGrad hl hB ?_
  intro j
  apply round_positive_trace_integrable_field hn hF hF₀ (hU j) (fun x => ‖D j x‖^2)
    ((hDc j).norm.pow 2) _ hl hB hHeat
  intro ε hε x hx
  change ‖gradS (regularizedLength ε (U j)) x‖^2 ≤ ‖rankThreeJet (U j) x‖^2
  rw [rankThreeJet_normSq]
  exact round_rankThree_length_gradSq_le hn (hU j) hε hx

end YauGap.Recovery
