module

public import Gap.Recovery.AnnulusKernelRegularity
public import Gap.Recovery.AnnulusWeakDual
public import Gap.Moving.SobolevOperators

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

theorem scaledChargeAnnulus_smul (hn : 0 < n) {l s : ℝ} (hl : 0 < l)
    {ρ p : Amb n → ℝ} (hp : Integrable (ρ*p) (round n)) (c : ℝ) :
    scaledChargeAnnulus n l s ρ (c • p) = c • scaledChargeAnnulus n l s ρ p := by
  have hMul : ρ*(c • p) = c • (ρ*p) := by
    funext x
    change ρ x*(c*p x) = c*(ρ x*p x)
    ring
  have hg : Integrable (ρ*(c • p)) (round n) := hMul.symm ▸ hp.const_mul c
  funext x
  change s⁻¹*weightedAnnulusHeat n (l/2) l (fun _ => 1) (ρ*(c • p)) x =
    c*(s⁻¹*weightedAnnulusHeat n (l/2) l (fun _ => 1) (ρ*p) x)
  rw [chargeAnnulus_integral_eq hn hl hg,chargeAnnulus_integral_eq hn hl hp]
  have he : (fun y => (ρ*(c • p)) y • chargeAnnulusKernel n l x y) =
      fun y => c • ((ρ*p) y • chargeAnnulusKernel n l x y) := by
    funext y
    rw [hMul]
    change (c*((ρ*p) y))*chargeAnnulusKernel n l x y = c*(((ρ*p) y)*chargeAnnulusKernel n l x y)
    ring
  rw [he,integral_smul,smul_eq_mul]
  ring

theorem scaledChargeAnnulus_gradient_smul (hn : 0 < n) {l s : ℝ} (hl : 0 < l)
    {ρ p : Amb n → ℝ} (hp : Integrable (ρ*p) (round n)) (c : ℝ) :
    gradS (scaledChargeAnnulus n l s ρ (c • p)) = c • gradS (scaledChargeAnnulus n l s ρ p) := by
  have hL : ContDiff ℝ ∞ (scaledChargeAnnulus n l s ρ p) :=
    contDiff_const.mul (chargeAnnulus_smooth_integrable hn hl hp).1
  rw [scaledChargeAnnulus_smul hn hl hp c,gradS_smul c hL]

theorem weakChargeCurrent_smul (ρ : Amb n → ℝ) (A : Amb n → End n)
    (p : Amb n → Amb n) (c : ℝ) :
    weakChargeCurrent ρ A (c • p) = c • weakChargeCurrent ρ A p := by
  funext x
  change ρ x • A x (c • p x) = c • (ρ x • A x (p x))
  rw [map_smul]
  exact smul_comm _ _ _

theorem roundVectorPair_smul_left (c : ℝ) (U Y : Amb n → Amb n) :
    roundVectorPair n (c • U) Y = c*roundVectorPair n U Y := by
  unfold roundVectorPair
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change ⟪c • U x,Y x⟫_ℝ = c*⟪U x,Y x⟫_ℝ
    exact real_inner_smul_left _ _ _

theorem weakStressEnergy_smul {ρ : Amb n → ℝ} {A : Amb n → End n}
    (p : Amb n → Amb n) (c : ℝ) :
    (∫ x,⟪A x ((c • p) x),(c • p) x⟫_ℝ ∂weighted ρ) =
      c^2*(∫ x,⟪A x (p x),p x⟫_ℝ ∂weighted ρ) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [Pi.smul_apply,map_smul,real_inner_smul_left,real_inner_smul_right]
    ring

end YauGap.Recovery
