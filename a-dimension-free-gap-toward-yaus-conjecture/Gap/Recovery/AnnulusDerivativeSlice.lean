module

public import Gap.Recovery.AnnulusTransportedDerivative

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint Moving InnerProductSpace TensorProduct
open scoped ContDiff Topology InnerProductSpace Interval TensorProduct

variable {n : ℕ}

/-- Unscaled positive-time annulus primitive on an ambient charge. -/
def chargeAnnulusPrimitive (n : ℕ) (l : ℝ) (ρ p : Amb n → ℝ) : Amb n → ℝ :=
  weightedAnnulusHeat n (l/2) l (fun _ => 1) (ρ*p)

theorem chargeAnnulusPrimitive_eq (hn : 0 < n) {l : ℝ} (hl : 0 < l)
    {ρ p : Amb n → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hp : ContDiff ℝ ∞ p)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    chargeAnnulusPrimitive n l ρ p x =
      Endpoint.roundHeatPrimitive n l (ρ*p) x - Endpoint.roundHeatPrimitive n (l/2) (ρ*p) x := by
  let P := fun t => heatApply (Heat.kernel n) t (ρ*p) x
  have hC := roundHeat_fixed_point_continuousOn hn (hρ.mul hp) hx
  have ha : 0 < l/2 := half_pos hl
  have hab : l/2 ≤ l := by linarith
  have hi₁ := (hC.mono (show Icc 0 (l/2) ⊆ Ici 0 from Icc_subset_Ici_self)).intervalIntegrable_of_Icc
    (μ := volume) ha.le
  have hi₂ := (hC.mono (show Icc (l/2) l ⊆ Ici 0 from fun _ ht => ha.le.trans ht.1)).intervalIntegrable_of_Icc
    (μ := volume) hab
  have hE := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
  simp only [chargeAnnulusPrimitive,weightedAnnulusHeat,one_mul,Endpoint.roundHeatPrimitive]
  change (∫ t in 0..l/2,P t)+(∫ t in l/2..l,P t) = ∫ t in 0..l,P t at hE
  change (∫ t in l/2..l,P t) = (∫ t in 0..l,P t)-(∫ t in 0..l/2,P t)
  linarith only [hE]

set_option maxHeartbeats 550000 in
theorem actual_annulus_Killing_slice (hn : 0 < n) {ρ p : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (hp : ContDiff ℝ ∞ p) {t : ℝ} (ht : 0 < t) (x : Amb n) :
    sphereBivector n x (gradS (heatApply (Heat.kernel n) t (ρ*p)) x) =
      fixedSpaceHeat n t (killingCurrent (chargeCurrent ρ A p)) x +
        normalScoreVector n (weighted ρ) A p t x := by
  have hEq : stressedHeat n (weighted ρ) p t = heatApply (Heat.kernel n) t (ρ*p) :=
    funext fun y => stressHeatApply_eq_round_heatApply_weight hn h p ht y
  have hSplit := stressedHeat_bivector hn h ht hp x
  rw [hEq] at hSplit
  have hT : fixedSpaceHeat n t (killingCurrent (chargeCurrent ρ A p)) x =
      ∫ y, kernel n t x y • sphereBivector n y (A y (gradS p y)) ∂weighted ρ := by
    have hRep (y : Amb n) : killingCurrent (chargeCurrent ρ A p) y =
        ρ y • sphereBivector n y (A y (gradS p y)) := by
      change bivectorBilinear n ((Real.sqrt (n:ℝ))⁻¹ • y) (ρ y • A y (gradS p y)) = _
      rw [map_smul,bivectorBilinear_apply]
      rfl
    unfold fixedSpaceHeat
    rw [weighted,integral_withDensity_eq_integral_toReal_smul h.1.continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [round_support n] with y hy
    change kernel n t x y • killingCurrent (chargeCurrent ρ A p) y =
      ((ENNReal.ofReal (ρ y)).toReal : ℝ) •
        (kernel n t x y • sphereBivector n y (A y (gradS p y)))
    rw [ENNReal.toReal_ofReal (h.2.2.2 y hy).1.le,hRep,smul_comm]
  rwa [← hT] at hSplit

/-- A unit line complement is a contraction even for a nonunit operand. -/
theorem norm_lineComplement_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {η : V} (hη : ‖η‖ = 1) (v : V) : ‖lineComplement η v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [lineComplement_apply,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,hη,mul_one,sq_abs,
    real_inner_smul_right,real_inner_comm v η]
  nlinarith only [sq_nonneg ⟪η,v⟫_ℝ]

end YauGap.Recovery
