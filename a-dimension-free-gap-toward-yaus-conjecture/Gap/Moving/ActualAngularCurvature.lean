module

public import Gap.Geometry.PhysicalAngularBoundary
public import Gap.Moving.ActualAngularMaskedBound
public import Gap.Moving.ActualPrimitivePairBudget

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped ENNReal InnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry YauGap.Comparison YauGap.Selection YauGap.Transfer

set_option maxHeartbeats 1200000 in
/-- The physical scalar part of the weak angular identity is the actual
positive heat pairing between the two original charge measures. -/
theorem physical_angular_scalar_pair {n : ℕ} {ρ F W : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {l : ℝ} (hl : 0 < l) (hF : Charge F) (hW : Charge W) :
    physicalRotationHeatPair angularScalarAction hn l (ρ*F) (ρ*W) =
      ∫ x, measureHeat (raw (ρ*W)) l x ∂raw (ρ*F) := by
  let f := ρ*F
  let w := ρ*W
  let μ := tensorHeatLaw n hn l.toNNReal
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn _
  let : IsFiniteMeasure μ := inferInstance
  let : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let : SFinite μ := inferInstance
  let P := fun q : Amb n × TensorRotationGroup n => f q.1*w ((q.2 : End n) q.1)
  have hf : Charge f := (rho_charge p h).mul hF
  have hw : Charge w := (rho_charge p h).mul hW
  have hD : Observable (fun (_ : Amb n) (_ : TensorRotationGroup n) => 1) :=
    ⟨continuous_const,fun _ _ _ => zero_le_one,fun _ _ _ => rfl⟩
  obtain ⟨L,hL⟩ := hf.bdd
  obtain ⟨M,hM⟩ := hw.bdd
  have hP : Integrable P ((round n).prod μ) := by
    have he : P = signedPair f w (fun _ _ => 1) := funext (fun _ => (mul_one _).symm)
    apply Integrable.of_bound (he ▸ (signed_measurable hf hw hD).aestronglyMeasurable) (L*M)
    have hS : ∀ᵐ q ∂(round n).prod μ, ‖(q : Amb n × TensorRotationGroup n).1‖ = Real.sqrt n :=
      measurePreserving_fst.quasiMeasurePreserving.ae (round_support n)
    filter_upwards [hS] with q hq
    have hY : ‖(q.2 : End n) q.1‖ = Real.sqrt n := by rw [Unitary.norm_map,hq]
    unfold P
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hL _ hq) (hM _ hY) (abs_nonneg _) ((abs_nonneg _).trans (hL _ hq))
  have hR : (∫ q,P q ∂(round n).prod μ) =
      ∫ x, f x*heatApply (kernel n) l w x ∂round n := by
    rw [integral_prod _ hP]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    change (∫ g, f x*w ((g : End n) x) ∂μ) = _
    rw [integral_const_mul,← borel_orbit hn hl hw.meas hx]
    rfl
  unfold physicalRotationHeatPair
  have hEq : (∫ g, (∫ x, ⟪f x,angularScalarAction g (w ((g : End n) x))⟫_ℝ
      ∂round n) ∂μ) = ∫ g, (∫ x, P (x,g) ∂round n) ∂μ := by
    apply integral_congr_ae
    exact ae_of_all _ fun g => integral_congr_ae (ae_of_all _ fun x => Real.inner_apply _ _)
  change (∫ g, (∫ x, ⟪f x,angularScalarAction g (w ((g : End n) x))⟫_ℝ
      ∂round n) ∂μ) = _
  rw [hEq,← integral_prod_symm _ hP,hR,← actual_scalar_pairing_raw p h hl hF hW,weighted_integral_eq_mul h]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => mul_assoc _ _ _

/-- The scaled difference in the original curvature term is bounded in
absolute value by the scalar positive pairing itself. -/
theorem actual_angular_curvature_pointwise {n : ℕ} {ρ F W : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {l : ℝ} (hl : 0 < l) (hF : Charge F) (hW : Charge W) :
    let S := physicalRotationHeatPair angularScalarAction hn l (ρ*F) (ρ*W)
    let T := physicalRotationHeatPair angularTensorAction hn l
      (fun x => Geometry.tensorCoordinates (normalChargeTensor ρ A F x))
      (fun x => Geometry.tensorCoordinates (normalChargeTensor ρ A W x))
    |(((n:ℝ)+1)/n)*(T-S/((n:ℝ)+1))| ≤ ∫ x, measureHeat (raw (ρ*W)) l x ∂raw (ρ*F) := by
  let S := physicalRotationHeatPair angularScalarAction hn l (ρ*F) (ρ*W)
  let T := physicalRotationHeatPair angularTensorAction hn l
    (fun x => Geometry.tensorCoordinates (normalChargeTensor ρ A F x))
    (fun x => Geometry.tensorCoordinates (normalChargeTensor ρ A W x))
  have hS : S = ∫ x, measureHeat (raw (ρ*W)) l x ∂raw (ρ*F) :=
    physical_angular_scalar_pair hn p h hl hF hW
  have hB : S-T = RoundNormal.angularI n hn ρ A l (F ∘ radial n) (W ∘ radial n) :=
    physicalAngularBoundary_eq_angularI hn p h l hF hW
  have hE := (actual_angles_le_scalar hn p h hl hF hW).1
  rw [actual_scalar_pairing_raw p h hl hF hW,← hS,← hB] at hE
  have hS₀ : 0 ≤ S := hE.1.trans hE.2
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  change |(((n:ℝ)+1)/n)*(T-S/((n:ℝ)+1))| ≤ _
  rw [← hS,abs_le]
  have he : (((n:ℝ)+1)/n)*(T-S/((n:ℝ)+1)) = S-(((n:ℝ)+1)/n)*(S-T) := by
    field_simp [hn₀.ne']
    ring
  rw [he]
  constructor
  · have h₂ := mul_le_mul_of_nonneg_left hE.2 (by positivity : 0 ≤ ((n:ℝ)+1)/n)
    have h₃ : (((n:ℝ)+1)/n)*S ≤ 2*S := by
      apply mul_le_mul_of_nonneg_right _ hS₀
      apply (div_le_iff₀ hn₀).mpr
      linarith only [hn₁]
    linarith only [h₂,h₃]
  · exact sub_le_self _ (mul_nonneg (by positivity) hE.1)

end YauGap.Moving
