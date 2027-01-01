module

public import Gap.Moving.ActualAngularScalarBound
public import Gap.Moving.ActualTimeScoreMeasurable

@[expose] public noncomputable section

open MeasureTheory Set Filter Function TensorProduct InnerProductSpace
open scoped TensorProduct InnerProductSpace ENNReal

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry YauGap.Comparison YauGap.Selection YauGap.Transfer

/-- Evaluate the fixed-line heat angle after averaging the actual normal
law at the receiving point. -/
def sampledWeakBivectorAngle {n : ℕ} {I : Type*} [Fintype I]
    (τ : Measure (Amb n)) (A : Amb n → End n) (W : Amb n → ℝ)
    (r : {x : Amb n // ‖x‖ = Real.sqrt n} → I → ℝ)
    (ν : {x : Amb n // ‖x‖ = Real.sqrt n} → I → Amb n)
    (l : ℝ) (x : Amb n) : ℝ :=
  if hx : ‖x‖ = Real.sqrt n then
    ∑ i, r ⟨x,hx⟩ i*weakMovingHeatedAngle n τ A W l x (sphereBivector n x (ν ⟨x,hx⟩ i))
  else 0

set_option maxHeartbeats 1900000 in
/-- The true fixed-line scores in W18 give precisely the original
bivector angular integral after averaging the same normal samples. -/
theorem actual_bivector_angle_eq_sampled {n : ℕ} {I : Type*} [Fintype I] {ρ F W : Amb n → ℝ}
    {A : Amb n → End n} (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {l : ℝ} (hl : 0 < l) (hF : Charge F) (hW : Charge W)
    (r : {x : Amb n // ‖x‖ = Real.sqrt n} → I → ℝ)
    (ν : {x : Amb n // ‖x‖ = Real.sqrt n} → I → Amb n)
    (hR : ∀ x, (∑ i, r x i) = 1 ∧
      (∑ i, r x i • rankOne ℝ (ν x i) (ν x i)) = complement A x.val) :
    RoundNormal.angularIHat n hn ρ A l (F ∘ radial n) (W ∘ radial n) =
      ∫ x, F x*sampledWeakBivectorAngle (weighted ρ) A W r ν l x ∂weighted ρ := by
  let τ := weighted ρ
  let μ := tensorHeatLaw n hn l.toNNReal
  let f := ρ*F
  let w := ρ*W
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn _
  let : IsFiniteMeasure μ := inferInstance
  let : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let : SFinite μ := inferInstance
  let D := exteriorLoss A
  have hf : Charge f := (rho_charge p h).mul hF
  have hw : Charge w := (rho_charge p h).mul hW
  have hD := exterior_obs hn h
  obtain ⟨B,hB⟩ := hf.bdd
  obtain ⟨C,hC⟩ := hw.bdd
  have hInt : Integrable (signedPair f w D) ((round n).prod μ) := by
    apply Integrable.of_bound (signed_measurable hf hw hD).aestronglyMeasurable (B*C)
    have hX : ∀ᵐ z ∂(round n).prod μ, ‖(z : Amb n × TensorRotationGroup n).1‖ = Real.sqrt n :=
      measurePreserving_fst.quasiMeasurePreserving.ae (round_support n)
    filter_upwards [hX] with z hz
    have hYY : ‖(z.2 : End n) z.1‖ = Real.sqrt n := by rw [Unitary.norm_map,hz]
    have hB₀ := (abs_nonneg _).trans (hB z.1 hz)
    have hD₀ := (losses_range hn h hz z.2).2
    change ‖f z.1*w ((z.2 : End n) z.1)*D z.1 z.2‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hD₀.1]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hD₀.2).trans
      (mul_le_mul (hB _ hz) (hC _ hYY) (abs_nonneg _) hB₀)
  rw [← (onAngles_eq (F := F) (W := W) hn h l).2,
    actual_angular_rotation_integral hn p h l hD hF hW,
    show tensorHeatLaw n hn l.toNNReal = μ from rfl,integral_prod _ hInt,weighted_integral_eq_mul h]
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  let X := (⟨x,hx⟩ : {x : Amb n // ‖x‖ = Real.sqrt n})
  let e := fun i => sphereBivector n x (ν X i)
  let d := fun i y => projectedLineGap n A (e i) y
  have hD₁ (g : TensorRotationGroup n) :
      D x g = ∑ i, r X i*d i ((g : End n) x) :=
    exterior_avg (r X) (ν X) (hR X).1 (hR X).2 _
  have hInt₁ (i : I) : Integrable (fun g : TensorRotationGroup n => w ((g : End n) x)*d i ((g : End n) x)) μ :=
    row_int hn l hw.meas hC hx ((continuous_projectedLineGap h.2.1.continuous (e i)).comp
      (cont_action x))
  have hOne (i : I) :
      (∫ g : TensorRotationGroup n, w ((g : End n) x)*d i ((g : End n) x) ∂μ) =
      weakMovingHeatedAngle n τ A W l x (e i) := by
    let V := fun y => w y*d i y
    have hV : Measurable V := hw.meas.mul (continuous_projectedLineGap h.2.1.continuous (e i)).measurable
    have hv : (∫ g : TensorRotationGroup n, V ((g : End n) x) ∂μ) = heatApply (kernel n) l V x :=
      borel_orbit hn hl hV hx
    rw [hv,heatApply,ite_eq_right hl.ne',weakMovingHeatedAngle,weighted_integral_eq_mul h]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by change _ = ρ y*(kernel n l x y*W y*d i y); unfold V w; simp only [Pi.mul_apply]; ring
  have hAssoc : (∫ g, signedPair f w D (x,g) ∂μ) =
      ∫ g, f x*(w ((g : End n) x)*D x g) ∂μ :=
    integral_congr_ae (ae_of_all _ fun g => mul_assoc _ _ _)
  rw [hAssoc,integral_const_mul,sampledWeakBivectorAngle,dite_eq_left hx]
  have heq : (fun g : TensorRotationGroup n => w ((g : End n) x)*D x g) =
      fun (g : TensorRotationGroup n) => ∑ i, r X i*(w ((g : End n) x)*d i ((g : End n) x)) := by
    funext g
    rw [hD₁ g,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq,integral_finsetSum _ (fun i _ => (hInt₁ i).const_mul (r X i))]
  simp_rw [integral_const_mul,hOne]
  change (ρ x*F x)*_ = ρ x*(F x*_)
  exact mul_assoc _ _ _

end YauGap.Moving
