module

public import Gap.Endpoint.ActualWeakAntisymmetricSkew
public import Gap.Endpoint.WeakPositiveTrace

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery Mixed InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace

variable {n : ℕ} {ρ e : Amb n → ℝ} {A : Amb n → End n} {de : Amb n → Amb n}

set_option maxHeartbeats 1150000 in
/-- The physical product-form identity used in (P:22). The corrected
volume costs remain localized by the opposite response, and the
divergence term uses only the intrinsic first jet of the actual charge. -/
theorem actual_weak_exterior_energy_identity (hn : 0 < n) (pair : SmoothPair ρ A)
    (u v : RoundDomain n) {s B C : ℝ} (hs : 0 < s) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu : ∀ᵐ x ∂round n, |roundH2Value u x| ≤ B)
    (hv : ∀ᵐ x ∂round n, |roundH2Value v x| ≤ C)
    (he : VolumeHOne e de)
    (hCharge : ∀ᵐ x ∂round n,
      s*(roundH2Value u x*roundH2D n v x-roundH2Value v x*roundH2D n u x)=ρ x*e x) :
    let zu := roundGraphCorrectedTensor A pair.2.1.continuous s u
    let zv := roundGraphCorrectedTensor A pair.2.1.continuous s v
    let nu := roundGraphNormalDefect A pair.2.1.continuous s u
    let nv := roundGraphNormalDefect A pair.2.1.continuous s v
    let α x := roundH2Value u x • roundH2Gradient v x-roundH2Value v x • roundH2Gradient u x
    s^2*(∫ x,‖wedgeComponents (roundH2Gradient u x) (roundH2Gradient v x)‖^2 ∂round n) =
      (∫ x,‖roundH2Value u x • zv x-roundH2Value v x • zu x‖^2 ∂round n)+
      (∫ x,‖roundH2Value u x*nv x-roundH2Value v x*nu x‖^2 ∂round n)+
      s^2*(∫ x,‖α x‖^2 ∂round n)-
      2*s*(∫ x,⟪A x (de x),α x⟫_ℝ ∂weighted ρ) := by
  let μ := round n
  let zu := roundGraphCorrectedTensor A pair.2.1.continuous s u
  let zv := roundGraphCorrectedTensor A pair.2.1.continuous s v
  let nu := roundGraphNormalDefect A pair.2.1.continuous s u
  let nv := roundGraphNormalDefect A pair.2.1.continuous s v
  let α x := roundH2Value u x • roundH2Gradient v x-roundH2Value v x • roundH2Gradient u x
  obtain ⟨hdu,hdv,hSkew,hStress⟩ :=
    actual_weak_antisymmetric_skew_with_stress hn pair u v hs.ne' hB hC hu hv
  let J := antisymmetricRoundJet u v hu hv hdu hdv
  let q := s • J.divergence
  let P := roundContinuousFiber (roundComplementColumn A) (roundComplementColumn_continuous pair.2.1.continuous) q
  let D := roundContinuousFiber (roundNormalDefectColumn A) (roundNormalDefectColumn_continuous pair.2.1.continuous) q
  let T := roundContinuousFiber (skewStressColumn A) (skewStressColumn_continuous pair.2.1.continuous) q
  have hQa : ∀ᵐ x ∂μ, q x=s*(roundH2Value u x*roundH2D n v x-roundH2Value v x*roundH2D n u x) := by
    filter_upwards [Lp.coeFn_smul s J.divergence,antisymmetricRoundJet_divergence_ae u v hu hv hdu hdv]
      with x hx hy
    rw [hx,Pi.smul_apply,hy]
    rfl
  have hQ : q =ᵐ[μ] fun x => ρ x*e x := by
    filter_upwards [hQa,hCharge] with x hx hy
    exact hx.trans hy
  have hZ :
      s • J.hessian+P =ᵐ[μ] fun x => roundH2Value u x • zv x-roundH2Value v x • zu x := by
    filter_upwards [Lp.coeFn_add (s • J.hessian) P,Lp.coeFn_smul s J.hessian,
      antisymmetricRoundJet_hessian_ae u v hu hv hdu hdv,hQa,
      roundContinuousFiber_ae _ (roundComplementColumn_continuous pair.2.1.continuous) q,
      roundGraphCorrectedTensor_ae pair.2.1.continuous s u,
      roundGraphCorrectedTensor_ae pair.2.1.continuous s v]
      with x hx hsx hh hq hp hzu hzv
    rw [hx,Pi.add_apply,hsx,Pi.smul_apply,hh,hp,hq,hzu,hzv]
    change s • Geometry.tensorCoordinates
        (roundH2Value u x • roundH2Hess v x-roundH2Value v x • roundH2Hess u x)+
      (s*(roundH2Value u x*roundH2D n v x-roundH2Value v x*roundH2D n u x)) •
        Geometry.tensorCoordinates (complement A x) = _
    simp only [map_sub,map_add,map_smul,smul_sub,smul_add,smul_smul,mul_sub,sub_smul]
    module
  have hN : D =ᵐ[μ] fun x => roundH2Value u x*nv x-roundH2Value v x*nu x := by
    filter_upwards [hQa,roundContinuousFiber_ae _ (roundNormalDefectColumn_continuous pair.2.1.continuous) q,
      roundGraphNormalDefect_ae pair.2.1.continuous s u,
      roundGraphNormalDefect_ae pair.2.1.continuous s v] with x hq hx hnu hnv
    rw [hx,hq,hnu,hnv]
    change (s*(roundH2Value u x*roundH2D n v x-roundH2Value v x*roundH2D n u x))*
      Real.sqrt (1-hsSq (complement A x)) = _
    ring
  have hG : ⟪T,J.hessian+J.wedge⟫_ℝ = -(∫ x,⟪A x (de x),α x⟫_ℝ ∂weighted ρ) := by
    have hG := hStress he hQ
    rw [weighted_integral_eq_mul pair]
    change ⟪T,J.hessian+J.wedge⟫_ℝ = _ at hG
    rw [hG]
    congr 1
    apply integral_congr_ae
    filter_upwards [antisymmetricRoundJet_value_ae u v hu hv hdu hdv] with x hx
    change ⟪ρ x • A x (de x),J.value x⟫_ℝ = ρ x*⟪A x (de x),α x⟫_ℝ
    rw [hx,real_inner_smul_left]
  change s^2*‖J.wedge‖^2=‖s • J.hessian+P‖^2+‖D‖^2+s^2*‖J.value‖^2+
    2*s*⟪T,J.hessian+J.wedge⟫_ℝ at hSkew
  rw [lp_norm_sq_eq_of_ae _ _ (antisymmetricRoundJet_wedge_ae u v hu hv hdu hdv),
    lp_norm_sq_eq_of_ae _ _ hZ,lp_norm_sq_eq_of_ae _ _ hN,
    lp_norm_sq_eq_of_ae _ _ (antisymmetricRoundJet_value_ae u v hu hv hdu hdv),hG] at hSkew
  change _ = _+_+_ - _
  linarith only [hSkew]

end YauGap.Endpoint
