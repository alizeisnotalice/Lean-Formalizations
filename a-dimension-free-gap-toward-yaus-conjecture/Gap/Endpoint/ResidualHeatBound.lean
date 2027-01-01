module

public import Gap.Endpoint.RoundResidual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public noncomputable section

namespace YauGap.Endpoint

open scoped ContDiff ContinuousMap

/-- Continuous representatives restricted to the physical round sphere. -/
abbrev RoundSupport (n : ℕ) := {x : Amb n // ‖x‖ = Real.sqrt (n : ℝ)}

def restrictRound {n : ℕ} (f : Amb n → ℝ) (hf : Continuous f) : C(RoundSupport n, ℝ) :=
  ⟨fun x => f x.1, hf.comp continuous_subtypeVal⟩

/-- Identify the finite-time primitive of the round Laplacian on a smooth
test once its heat evolution satisfies the scalar heat equation. The
derivative and the integral are evaluated at the same sphere point. -/
theorem round_heat_primitive_laplacian
    {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (P : ℝ → C(RoundSupport n, ℝ) →ₗ[ℝ] C(RoundSupport n, ℝ))
    (J : C(RoundSupport n, ℝ) →ₗ[ℝ] C(RoundSupport n, ℝ))
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hInitial : P 0 (restrictRound f hf.continuous) = restrictRound f hf.continuous)
    (hContinuity : ∀ x, ContinuousOn (fun r => P r (restrictRound f hf.continuous) x)
      (Set.Icc 0 t))
    (hEquation : ∀ x, ∀ r ∈ Set.Ioo 0 t,
      HasDerivAt (fun u => P u (restrictRound f hf.continuous) x)
        (P r (restrictRound (lapS f) (Geometry.contDiff_lapS hf).continuous) x) r)
    (hIntegrable : ∀ x, IntervalIntegrable
      (fun u => P u (restrictRound (lapS f) (Geometry.contDiff_lapS hf).continuous) x)
      MeasureTheory.volume 0 t)
    (hPrimitive : ∀ x,
      J (restrictRound (lapS f) (Geometry.contDiff_lapS hf).continuous) x =
        ∫ r in 0..t, P r (restrictRound (lapS f) (Geometry.contDiff_lapS hf).continuous) x) :
    J (restrictRound (lapS f) (Geometry.contDiff_lapS hf).continuous) =
      P t (restrictRound f hf.continuous) - restrictRound f hf.continuous := by
  ext x
  rw [hPrimitive x, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (hContinuity x) (hEquation x) (hIntegrable x)]
  rw [hInitial]
  rfl

/-- The pointwise heat-primitive estimate in (P:19), using the actual smooth
round-sphere residual and its Laplacian identity. The heat inputs are the
Markov operator at the given time, the positive heat primitive, and the
finite-time generator identity on the displayed smooth square. -/
theorem round_residual_heat_primitive_bound
    {n : ℕ} (hn : 0 < n) {ρ F w : Amb n → ℝ}
    (hρ : Continuous ρ) (hF : ContDiff ℝ ∞ F) (hw : ContDiff ℝ ∞ w)
    {δ s C : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (hEquation : ∀ x : RoundSupport n, ρ x.1 * (F x.1 - w x.1) = δ * s * lapS F x.1)
    (hρNonneg : ∀ x : RoundSupport n, 0 ≤ ρ x.1)
    (hSmall : ∀ x : RoundSupport n, |F x.1 - w x.1| ≤ 1)
    (P J : C(RoundSupport n, ℝ) →ₗ[ℝ] C(RoundSupport n, ℝ))
    (hP : Monotone P) (hJ : Monotone J)
    (hPconst : P (ContinuousMap.const _ (1 / 2 : ℝ)) = ContinuousMap.const _ (1 / 2 : ℝ))
    (hFTC :
      let e := F - w
      let hφ : ContDiff ℝ ∞ (fun y => e y ^ 2 / 2) := ((hF.sub hw).pow 2).div_const 2
      let φ := restrictRound (fun y => e y ^ 2 / 2) hφ.continuous
      let Δφ := restrictRound (lapS (fun y => e y ^ 2 / 2))
        (Geometry.contDiff_lapS hφ).continuous
      J Δφ = P φ - φ)
    (hLaplacian :
      J (restrictRound (fun y => |lapS w y|)
        (Geometry.contDiff_lapS hw).continuous.abs) ≤ ContinuousMap.const _ C) :
    let e := F - w
    let source := restrictRound (fun y => ρ y * e y ^ 2)
      (hρ.mul ((hF.sub hw).continuous.pow 2))
    let edgrad := restrictRound (fun y => ‖gradS e y‖ ^ 2)
      ((Geometry.contDiff_gradS (hF.sub hw)).continuous.norm.pow 2)
    (∀ x, J source x ≤ δ * s * (1 / 2 + C)) ∧
      ∀ x, J edgrad x ≤ 1 / 2 + C := by
  let e := F - w
  have he : ContDiff ℝ ∞ e := hF.sub hw
  have hφ : ContDiff ℝ ∞ (fun y => e y ^ 2 / 2) := (he.pow 2).div_const 2
  let φ := restrictRound (fun y => e y ^ 2 / 2) hφ.continuous
  let Δφ := restrictRound (lapS (fun y => e y ^ 2 / 2)) (Geometry.contDiff_lapS hφ).continuous
  let source := restrictRound (fun y => ρ y * e y ^ 2) (hρ.mul (he.continuous.pow 2))
  let edgrad := restrictRound (fun y => ‖gradS e y‖ ^ 2)
    ((Geometry.contDiff_gradS he).continuous.norm.pow 2)
  let residual := restrictRound (fun y => e y * lapS w y)
    (he.continuous.mul (Geometry.contDiff_lapS hw).continuous)
  let absLap := restrictRound (fun y => |lapS w y|) (Geometry.contDiff_lapS hw).continuous.abs
  change (∀ x, J source x ≤ δ * s * (1 / 2 + C)) ∧ ∀ x, J edgrad x ≤ 1 / 2 + C
  have hsource : source = (δ * s) • (Δφ - edgrad + residual) := by
    ext x
    exact round_resolvent_residual_identity hn hF hw x.property (hEquation x)
  have hheat := congrArg J hsource
  change J Δφ = P φ - φ at hFTC
  rw [map_smul, map_add, map_sub, hFTC] at hheat
  have hφbound : φ ≤ ContinuousMap.const _ (1 / 2 : ℝ) := by
    intro x
    have hx : |e x.1| ≤ 1 := hSmall x
    change e x.1 ^ 2 / 2 ≤ 1 / 2
    nlinarith [abs_nonneg (e x.1), sq_abs (e x.1)]
  have hPbound := hP hφbound
  rw [hPconst] at hPbound
  have hresidual : residual ≤ absLap := by
    intro x
    change e x.1 * lapS w x.1 ≤ |lapS w x.1|
    calc
      e x.1 * lapS w x.1 ≤ |e x.1 * lapS w x.1| := le_abs_self _
      _ = |e x.1| * |lapS w x.1| := abs_mul _ _
      _ ≤ |lapS w x.1| := mul_le_of_le_one_left (abs_nonneg _) (hSmall x)
  have hresidual' := (hJ hresidual).trans hLaplacian
  have hsource0 : 0 ≤ source := fun x => mul_nonneg (hρNonneg x) (sq_nonneg _)
  have hedgrad0 : 0 ≤ edgrad := fun _ => sq_nonneg _
  have hsourceJ := hJ hsource0
  have hedgradJ := hJ hedgrad0
  rw [map_zero] at hsourceJ hedgradJ
  have hφ0 (x : RoundSupport n) : 0 ≤ φ x := by
    change 0 ≤ e x.1 ^ 2 / 2
    positivity
  have hheat' (x : RoundSupport n) : J source x =
      (δ * s) * (P φ x - φ x - J edgrad x + J residual x) :=
    DFunLike.congr_fun hheat x
  constructor
  · intro x
    rw [hheat' x]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hδ.le hs.le)
    have hp : P φ x ≤ 1 / 2 := hPbound x
    have hr : J residual x ≤ C := hresidual' x
    have hgrad : 0 ≤ J edgrad x := hedgradJ x
    linarith [hφ0 x]
  · intro x
    have hj : 0 ≤ J source x := hsourceJ x
    rw [hheat' x] at hj
    have hj' := nonneg_of_mul_nonneg_right hj (mul_pos hδ hs)
    have hp : P φ x ≤ 1 / 2 := hPbound x
    have hr : J residual x ≤ C := hresidual' x
    linarith [hφ0 x]

end YauGap.Endpoint
