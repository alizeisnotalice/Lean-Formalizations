module

public import Gap.Endpoint.CenterNormalMoment

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory Set Geometry InnerProductSpace
open scoped Topology InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Symmetric ambient extension of the physical complementary stress.
Every rotation in a center average uses the values on the carrying sphere. -/
def symmetricComplement (A : Amb n → End n) (x : Amb n) : End n :=
  proj x - (1 / 2 : ℝ) • (A x + ContinuousLinearMap.adjoint (A x))

theorem symmetricComplement_continuous (hA : Continuous A) :
    Continuous (symmetricComplement A) := by
  have hAdj : Continuous (fun x => ContinuousLinearMap.adjoint (A x)) :=
    ContinuousLinearMap.adjoint.continuous.comp hA
  exact continuous_proj.sub ((hA.add hAdj).const_smul (1/2 : ℝ))

theorem symmetricComplement_adjoint (x u v : Amb n) :
    ⟪symmetricComplement A x u, v⟫_ℝ = ⟪u, symmetricComplement A x v⟫_ℝ := by
  change ⟪proj x u - (1/2 : ℝ) • (A x u + ContinuousLinearMap.adjoint (A x) u), v⟫_ℝ =
    ⟪u, proj x v - (1/2 : ℝ) • (A x v + ContinuousLinearMap.adjoint (A x) v)⟫_ℝ
  rw [inner_sub_left, inner_sub_right, proj_inner_swap, real_inner_smul_left,
    real_inner_smul_right, inner_add_left, inner_add_right, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right, add_comm ⟪A x u,v⟫_ℝ]

theorem symmetricComplement_eq_complement {x : Amb n} (hA : Admissible x (A x)) :
    symmetricComplement A x = complement A x := by
  have hEq : ContinuousLinearMap.adjoint (A x) = A x :=
    ((ContinuousLinearMap.eq_adjoint_iff (A x) (A x)).2 hA.2.1).symm
  unfold symmetricComplement complement
  rw [hEq]
  module

/-- The exceptional-center estimate instantiated with the actual
complementary stress and the stationary probability density. The right
side is the same double-time normal angle on the actual sphere. -/
theorem stress_exceptional_projection_center_volume_bounded (hn : 0 < n) (h : SmoothPair ρ A)
    {t a : ℝ} (ht : 0 < t) (ha : 0 < a) {W : Amb n → ℝ} (hW : Measurable W)
    {M : ℝ} (hWb : ∀ x, ‖x‖ = Real.sqrt n → |W x| ≤ M)
    (hW₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ W x) :
    let w := ρ * W
    let p := centerNormalMass hn t w
    let N := centerNormalMoment hn t w (complement A)
    let D := {x | a < p x - ‖N x‖ ^ 2 / p x}
    (round n).real D ≤ (∫ x, ∫ g : RoundRotationGroup n, w x * w ((g : End n) x) *
      (1 - ⟪Geometry.tensorCoordinates (complement A x),
        Geometry.tensorCoordinates (rotateTensor g (complement A) x)⟫_ℝ)
      ∂(roundRotationHeatLaw n hn).law (2*t) ∂round n) / a^2 := by
  let w := ρ * W
  let p := centerNormalMass hn t w
  let B := symmetricComplement A
  let N := centerNormalMoment hn t w B
  let N₀ := centerNormalMoment hn t w (complement A)
  let D := {x | a < p x - ‖N x‖ ^ 2 / p x}
  let D₀ := {x | a < p x - ‖N₀ x‖ ^ 2 / p x}
  have hB := symmetricComplement_continuous h.2.1.continuous
  have hw : Measurable w := h.1.continuous.measurable.mul hW
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    h.1.continuous.continuousOn
  have hwb (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |w x| ≤ C * M := by
    have hρ : |ρ x| ≤ C := by
      rw [← Real.norm_eq_abs]
      exact hC x (by simpa [Metric.mem_sphere] using hx)
    change |ρ x * W x| ≤ C * M
    rw [abs_mul]
    exact mul_le_mul hρ (hWb x hx) (abs_nonneg _) ((abs_nonneg _).trans hρ)
  have h₀ (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : B x = complement A x :=
    symmetricComplement_eq_complement (h.2.2.2 x hx).2.1
  have hB₁ (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ‖Geometry.tensorCoordinates (B x)‖ ≤ 1 := by
    have hHS := complement_hsSq_le_one hn hx (h.2.2.2 x hx).2.1
    rw [h₀ x hx]
    apply (sq_le_sq₀ (norm_nonneg _) (show (0 : ℝ) ≤ 1 by norm_num)).mp
    simpa only [hsSq, one_pow] using hHS
  have hW' (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ w x :=
    mul_nonneg (h.2.2.2 x hx).1.le (hW₀ x hx)
  have hbound := actual_exceptional_projection_center_volume_bounded hn ht ha hw hB hwb
    (symmetricComplement_adjoint (A := A)) hW' hB₁
  have hrot (g : RoundRotationGroup n) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      rotateTensor g B x = rotateTensor g (complement A) x := by
    rw [rotateTensor, rotateTensor, h₀ ((g : End n) x) (by rwa [Unitary.norm_map])]
  have hN (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : N x = N₀ x := by
    unfold N N₀ centerNormalMoment
    apply integral_congr_ae
    exact Eventually.of_forall fun g => by
      change w ((g : End n) x) • Geometry.tensorCoordinates (rotateTensor g B x) =
        w ((g : End n) x) • Geometry.tensorCoordinates (rotateTensor g (complement A) x)
      rw [hrot g x hx]
  have hD : D =ᵐ[round n] D₀ := by
    filter_upwards [round_support n] with x hx
    change (a < p x - ‖N x‖^2/p x) ↔ (a < p x - ‖N₀ x‖^2/p x)
    rw [hN x hx]
  have hDMeasure : (round n).real D = (round n).real D₀ := by
    rw [Measure.real, Measure.real, measure_congr hD]
  have hIntegral :
      (∫ x, ∫ g : RoundRotationGroup n, w x * w ((g : End n) x) *
        (1 - ⟪Geometry.tensorCoordinates (B x), Geometry.tensorCoordinates (rotateTensor g B x)⟫_ℝ)
        ∂(roundRotationHeatLaw n hn).law (2*t) ∂round n) =
      ∫ x, ∫ g : RoundRotationGroup n, w x * w ((g : End n) x) *
        (1 - ⟪Geometry.tensorCoordinates (complement A x),
          Geometry.tensorCoordinates (rotateTensor g (complement A) x)⟫_ℝ)
        ∂(roundRotationHeatLaw n hn).law (2*t) ∂round n := by
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    apply integral_congr_ae
    exact Eventually.of_forall fun g => by
      change w x * w ((g : End n) x) * (1 - ⟪Geometry.tensorCoordinates (B x),
        Geometry.tensorCoordinates (rotateTensor g B x)⟫_ℝ) =
          w x * w ((g : End n) x) * (1 - ⟪Geometry.tensorCoordinates (complement A x),
            Geometry.tensorCoordinates (rotateTensor g (complement A) x)⟫_ℝ)
      rw [hrot g x hx, h₀ x hx]
  change (round n).real D₀ ≤ _
  rwa [← hDMeasure, ← hIntegral]

theorem stress_exceptional_projection_center_volume (hn : 0 < n) (h : SmoothPair ρ A)
    {t a : ℝ} (ht : 0 < t) (ha : 0 < a) {W : Amb n → ℝ} (hW : Continuous W)
    (hW₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ W x) :
    let w := ρ * W
    let p := centerNormalMass hn t w
    let N := centerNormalMoment hn t w (complement A)
    let D := {x | a < p x - ‖N x‖ ^ 2 / p x}
    (round n).real D ≤ (∫ x, ∫ g : RoundRotationGroup n, w x * w ((g : End n) x) *
      (1 - ⟪Geometry.tensorCoordinates (complement A x),
        Geometry.tensorCoordinates (rotateTensor g (complement A) x)⟫_ℝ)
      ∂(roundRotationHeatLaw n hn).law (2*t) ∂round n) / a^2 := by
  obtain ⟨M,hM⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    hW.continuousOn
  exact stress_exceptional_projection_center_volume_bounded hn h ht ha hW.measurable
    (fun x hx => by rw [← Real.norm_eq_abs]; exact hM x (by simpa [Metric.mem_sphere] using hx)) hW₀

end YauGap.Endpoint
