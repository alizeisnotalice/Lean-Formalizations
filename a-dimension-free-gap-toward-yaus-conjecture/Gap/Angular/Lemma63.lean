module

public import Gap.Angular.ChargePotential

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

@[expose] public section

namespace YauGap.Geometry

open YauGap.Endpoint YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem mixedEnergy_symm_smoothPair (h : SmoothPair ρ A) (u v : Amb n → ℝ) :
    mixedEnergy (weighted ρ) A u v = mixedEnergy (weighted ρ) A v u := by
  unfold mixedEnergy
  apply integral_congr_ae
  filter_upwards [h.2.2.1.2.2.2.1] with x hx
  exact (hx.2.1 _ _).trans (real_inner_comm _ _)

theorem mixedEnergy_add_const_left {h : ℝ} (u v : Amb n → ℝ) :
    mixedEnergy (weighted ρ) A (fun x ↦ u x+h) v = mixedEnergy (weighted ρ) A u v := by
  unfold mixedEnergy
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    change ⟪A x (gradient (fun y ↦ u y+h) x),gradient v x⟫_ℝ =
      ⟪A x (gradient u x),gradient v x⟫_ℝ
    unfold gradient
    rw [fderiv_add_const]

/-- Lemma 6.3 on the literal round sphere. The potential is obtained from
the weighted charge, and every time primitive has the displayed smooth
representative on the physical sphere. -/
theorem lemma63_angular_energy (hn : 0 < n) (h : SmoothPair ρ A)
    {G : Amb n → ℝ} (hG : ContDiff ℝ ∞ G) :
    ∃ u : Amb n → ℝ, ContDiff ℝ ∞ u ∧ (∫ x, u x ∂round n) = 0 ∧
      (∀ x, ‖x‖ = Real.sqrt n → -lapS u x = ρ x*G x - (∫ y,G y ∂weighted ρ)) ∧
      ∀ t : ℝ, 0 < t →
        let J := fun x ↦ u x - scalarRotationHeat hn (Real.toNNReal t) u x + t * (∫ y,G y ∂weighted ρ)
        (∀ x, ‖x‖ = Real.sqrt n → J x = roundHeatPrimitive n t (fun y ↦ ρ y*G y) x) ∧
        chargeAngularAt hn (Real.toNNReal t) ρ A G =
          normalDefect ρ A G +
            (chargeCorrectedPair hn 0 ρ A G u - chargeCorrectedPair hn (Real.toNNReal t) ρ A G u) -
            2 * mixedEnergy (weighted ρ) A G J +
            (∫ x, G x * roundHeatPrimitive n t (fun y ↦ ρ y*G y) x ∂weighted ρ) -
            t * (∫ x, G x ∂weighted ρ)^2 := by
  obtain ⟨u,hu,hm,he⟩ := angular_charge_potential hn h hG
  refine ⟨u,hu,hm,fun x hx ↦ by rw [he x hx]; ring,?_⟩
  intro t ht
  let f := fun x ↦ ρ x*G x
  let w := u - scalarRotationHeat hn (Real.toNNReal t) u
  let c := t * (∫ y,G y ∂weighted ρ)
  let J := fun x ↦ w x+c
  have hE : mixedEnergy (weighted ρ) A G J = mixedEnergy (weighted ρ) A w G :=
    (mixedEnergy_symm_smoothPair h G J).trans (mixedEnergy_add_const_left (h := c) w G)
  refine ⟨fun x hx ↦ (round_heat_primitive_charge hn ht hu (h.1.continuous.mul hG.continuous) he hx).symm,?_⟩
  change chargeAngularAt hn (Real.toNNReal t) ρ A G = normalDefect ρ A G + _ -
    2 * mixedEnergy (weighted ρ) A G J + _ - _
  rw [hE]
  exact angular_energy_identity_of_potential hn h ht hu hG he

end YauGap.Geometry
