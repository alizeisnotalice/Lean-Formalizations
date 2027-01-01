module

public import Gap.Angular.WeakChargeEnergy

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Endpoint YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem centeredRoundPoisson_smooth (hn : 0 < n)
    {F : RoundL2 n} {f u : Amb n → ℝ} (hF : F =ᵐ[round n] f) (hu : ContDiff ℝ ∞ u)
    (hm : (∫ x, u x ∂round n) = 0)
    (hD : ∀ x, ‖x‖ = Real.sqrt n → -lapS u x = f x - ∫ y, f y ∂round n) :
    (centeredRoundPoisson hn F).val = smoothRoundH2 (round n) (round_support n) u hu := by
  let U := smoothRoundH2 (round n) (round_support n) u hu
  have hU : U ∈ CenteredRoundDomain n := by
    change lpMean (round n) (roundH2Value U) = 0
    have hU : roundH2Value U =ᵐ[round n] u :=
      (memLp_roundSupport (round_support n) hu.continuous).coeFn_toLp
    rw [lpMean_ae_eq _ _ hU,hm]
  let V : CenteredRoundDomain n := ⟨U,hU⟩
  have hEq : centeredRoundD n V = centerRoundLoad n F := by
    apply Lp.ext
    change roundH2D n U =ᵐ[round n] centerRoundLoad n F
    exact ((roundH2D_smooth_ae hu).trans ((round_support n).mono hD)).trans
      (centerRoundLoad_ae F hF).symm
  have hMatch : centeredRoundPoisson hn F = V := (centered_round_poisson_existsUnique hn F).unique
    (centeredRoundPoisson_D hn F) hEq
  exact congrArg Subtype.val hMatch

theorem weakChargeCorrected_smooth (hn : 0 < n) (h : SmoothPair ρ A)
    {G : RoundL2 n} {g u : Amb n → ℝ} (hG : G =ᵐ[round n] g)
    (hu : ContDiff ℝ ∞ u) (hm : (∫ x, u x ∂round n) = 0)
    (hD : ∀ x, ‖x‖ = Real.sqrt n → -lapS u x = ρ x*g x - ∫ y, g y ∂weighted ρ) :
    weakChargeCorrected hn h G =ᵐ[round n]
      fun x ↦ tensorCoordinates (hessS u x + normalChargeTensor ρ A g x) := by
  obtain ⟨hF,hT⟩ := weakCharge_representatives h hG
  have hD' (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      -lapS u x = (ρ*g) x - ∫ y, (ρ*g) y ∂round n := by
    rw [weighted_integral_eq_mul h] at hD
    exact hD x hx
  rw [weakChargeCorrected,centeredRoundPoisson_smooth hn hF hu hm hD']
  let U := smoothRoundH2 (round n) (round_support n) u hu
  filter_upwards [Lp.coeFn_add (roundHessTensorLp U) (weakChargeTensor h G),
    roundHessTensorLp_ae U,roundH2Hess_smooth_ae (τ := round n) (hτ := round_support n) hu,hT]
    with x hx hj hu₀ ht
  rw [hx,Pi.add_apply,hj,hu₀,ht,map_add]

theorem weakChargePrimitive_smooth (hn : 0 < n) (h : SmoothPair ρ A)
    {G : RoundL2 n} {g j : Amb n → ℝ} (hG : G =ᵐ[round n] g)
    (hg : Continuous g) {t : ℝ} (ht : 0 ≤ t) (hj : ContDiff ℝ ∞ j)
    (hJ : ∀ x, ‖x‖ = Real.sqrt n → j x = roundHeatPrimitive n t (ρ*g) x) :
    roundPrimitiveGraphMap hn ht (weakChargeLoad h G) =
      smoothRoundH2 (round n) (round_support n) j hj := by
  have hF := h.1.continuous.mul hg
  have hLoad : weakChargeLoad h G = (memLp_roundSupport (round_support n) hF).toLp (ρ*g) := by
    apply Lp.ext
    exact ((weakCharge_representatives h hG).1).trans (MemLp.coeFn_toLp _).symm
  rw [hLoad]
  simpa only [inv_one,one_smul,one_mul] using
    (roundPrimitiveGraphMap_smooth_rep hn (s := 1) ht hF hj (by simpa using hJ))

theorem weakChargePrimitive_pair_smooth (hn : 0 < n) (h : SmoothPair ρ A)
    {G : RoundL2 n} {g j : Amb n → ℝ} (hG : G =ᵐ[round n] g)
    (hg : Continuous g) {t : ℝ} (ht : 0 ≤ t) (hj : ContDiff ℝ ∞ j)
    (hJ : ∀ x, ‖x‖ = Real.sqrt n → j x = roundHeatPrimitive n t (ρ*g) x) :
    ⟪weakChargeLoad h G, roundHeatL2Primitive hn ht (weakChargeLoad h G)⟫_ℝ =
      ∫ x, g x*roundHeatPrimitive n t (ρ*g) x ∂weighted ρ := by
  rw [← (roundPrimitiveGraphMap_spec hn ht (weakChargeLoad h G)).1,
    weakChargePrimitive_smooth hn h hG hg ht hj hJ,weighted_integral_eq_mul h,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(weakCharge_representatives h hG).1,
    (memLp_roundSupport (round_support n) hj.continuous).coeFn_toLp,round_support n]
    with x hx hy hs
  change ⟪weakChargeLoad h G x,roundH2Value (smoothRoundH2 (round n) (round_support n) j hj) x⟫_ℝ =
    ρ x*(g x*roundHeatPrimitive n t (ρ*g) x)
  rw [hx,show roundH2Value (smoothRoundH2 (round n) (round_support n) j hj) x = j x from hy,hJ x hs]
  change roundHeatPrimitive n t (ρ*g) x*(ρ x*g x) = ρ x*(g x*roundHeatPrimitive n t (ρ*g) x)
  ring

end YauGap.Geometry
