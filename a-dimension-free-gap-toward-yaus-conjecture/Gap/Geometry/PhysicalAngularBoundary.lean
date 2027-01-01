module

public import Gap.Geometry.PhysicalWeakAngularTime
public import Gap.Moving.ActualAngularInitial

/-! # Equality of the weak angular boundary and the actual sampled angle -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection YauGap.Endpoint
  YauGap.Moving YauGap.Comparison YauGap.Transfer
open scoped ContDiff Topology InnerProductSpace NNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ F W : Amb n → ℝ} {A : Amb n → End n}

set_option maxHeartbeats 1050000 in
theorem physicalAngularBoundary_eq_angularI (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (l : ℝ) (hF : Charge F) (hW : Charge W) :
    physicalAngularBoundary hn ρ A l F W =
      RoundNormal.angularI n hn ρ A l (F ∘ radial n) (W ∘ radial n) := by
  let μ := tensorHeatLaw n hn (Real.toNNReal l)
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn _
  let : IsFiniteMeasure μ := inferInstance
  let : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let : SFinite μ := inferInstance
  let f := ρ*F
  let w := ρ*W
  let J (q : Amb n × TensorRotationGroup n) := f q.1*w ((q.2 : End n) q.1)
  let D (q : Amb n × TensorRotationGroup n) :=
    ⟪tensorCoordinates (complement A q.1),tensorCoordinates (rotateTensor q.2 (complement A) q.1)⟫_ℝ
  have hS : ∀ᵐ q ∂(round n).prod μ, ‖(q : Amb n × TensorRotationGroup n).1‖ = Real.sqrt n :=
    measurePreserving_fst.quasiMeasurePreserving.ae (round_support n)
  have hf := (rho_charge p h).mul hF
  have hw := (rho_charge p h).mul hW
  obtain ⟨M₀,hM'⟩ := hf.bdd
  obtain ⟨N,hN⟩ := hw.bdd
  let M := max M₀ 0
  have hM₀ : 0 ≤ M := le_max_right _ _
  have hM (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |f x| ≤ M :=
    (hM' x hx).trans (le_max_left _ _)
  have hJ : Integrable J ((round n).prod μ) := by
    have hD₁ : Observable (fun (_ : Amb n) (_ : TensorRotationGroup n) => 1) :=
      ⟨continuous_const,fun _ _ _ => zero_le_one,fun _ _ _ => rfl⟩
    have he : J = signedPair f w (fun _ _ => 1) := by
      funext q
      exact (mul_one _).symm
    have hm : Measurable J := he ▸ signed_measurable hf hw hD₁
    apply Integrable.of_bound hm.aestronglyMeasurable (M*N)
    filter_upwards [hS] with q hq
    have hq' : ‖(q.2 : End n) q.1‖ = Real.sqrt n := by rw [Unitary.norm_map,hq]
    change ‖f q.1*w ((q.2 : End n) q.1)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hM q.1 hq) (hN _ hq') (abs_nonneg _) hM₀
  have hL : Integrable (signedPair f w (tangentLoss A)) ((round n).prod μ) := by
    apply Integrable.of_bound (signed_measurable hf hw (tangent_obs hn h)).aestronglyMeasurable (M*N)
    filter_upwards [hS] with q hq
    have hq' : ‖(q.2 : End n) q.1‖ = Real.sqrt n := by rw [Unitary.norm_map,hq]
    rw [signedPair,Real.norm_eq_abs,abs_mul,abs_mul,
      abs_of_nonneg (losses_range hn h hq q.2).1.1]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (losses_range hn h hq q.2).1.2).trans
        (mul_le_mul (hM q.1 hq) (hN _ hq') (abs_nonneg _) hM₀)
  have hJD : Integrable (fun q => J q*D q) ((round n).prod μ) := by
    refine (hJ.sub hL).congr (ae_of_all _ fun q => ?_)
    change J q-signedPair f w (tangentLoss A) q = J q*D q
    unfold J D signedPair tangentLoss
    ring
  rw [← (onAngles_eq (F := F) (W := W) hn h l).1,actual_angular_rotation_integral hn p h l (tangent_obs hn h) hF hW]
  unfold physicalAngularBoundary physicalRotationHeatPair
  change (∫ g,∫ x,⟪f x,angularScalarAction g (w ((g : End n) x))⟫_ℝ ∂round n ∂μ) -
    (∫ g,∫ x,⟪tensorCoordinates (normalChargeTensor ρ A F x),
      angularTensorAction g (tensorCoordinates (normalChargeTensor ρ A W ((g : End n) x)))⟫_ℝ ∂round n ∂μ) = _
  have hScalar : (∫ g,∫ x,⟪f x,angularScalarAction g (w ((g : End n) x))⟫_ℝ ∂round n ∂μ) =
      ∫ q,J q ∂(round n).prod μ := by
    rw [integral_prod_symm _ hJ]
    apply integral_congr_ae
    refine ae_of_all _ fun g => integral_congr_ae (ae_of_all _ fun x => ?_)
    change ⟪f x,angularScalarAction g (w ((g : End n) x))⟫_ℝ = J (x,g)
    change ⟪f x,w ((g : End n) x)⟫_ℝ = f x*w ((g : End n) x)
    exact Real.inner_apply _ _
  have hTensor : (∫ g,∫ x,⟪tensorCoordinates (normalChargeTensor ρ A F x),
      angularTensorAction g (tensorCoordinates (normalChargeTensor ρ A W ((g : End n) x)))⟫_ℝ ∂round n ∂μ) =
      ∫ q,J q*D q ∂(round n).prod μ := by
    rw [integral_prod_symm _ hJD]
    apply integral_congr_ae
    refine ae_of_all _ fun g => integral_congr_ae (ae_of_all _ fun x => ?_)
    change ⟪tensorCoordinates (normalChargeTensor ρ A F x),
      angularTensorAction g (tensorCoordinates (normalChargeTensor ρ A W ((g : End n) x)))⟫_ℝ = J (x,g)*D (x,g)
    unfold normalChargeTensor J D
    simp only [map_smul,real_inner_smul_left,real_inner_smul_right,Pi.mul_apply,f,w]
    rw [angularTensorAction_apply]
    ring
  rw [hScalar,hTensor,← integral_sub hJ hJD]
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  change J q-J q*D q = signedPair f w (tangentLoss A) q
  unfold J D signedPair tangentLoss
  ring

end YauGap.Geometry
