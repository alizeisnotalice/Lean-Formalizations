module

public import Gap.Endpoint.AntisymmetricWeakJet
public import Gap.Endpoint.AntisymmetricSkewGreen

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery Mixed InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ} {ρ f g : Amb n → ℝ} {A : Amb n → End n}

def skewStressColumn (A : Amb n → End n) (x : Amb n) : ℝ →L[ℝ] TensorCoordinates n :=
  ContinuousLinearMap.toSpanSingleton ℝ (Geometry.tensorCoordinates (A x))

theorem skewStressColumn_continuous (hA : Continuous A) : Continuous (skewStressColumn A) :=
  (ContinuousLinearMap.toSpanSingletonLIE (𝕜 := ℝ) (E := TensorCoordinates n)).continuous.comp
    ((tensorCoordinatesCLM n).continuous.comp hA)

def antisymmetricSkewEnergy (A : Amb n → End n) (hA : Continuous A) (s : ℝ)
    (J : AntisymmetricRoundJet n) : ℝ :=
  let q := s • J.divergence
  let P := roundContinuousFiber (roundComplementColumn A) (roundComplementColumn_continuous hA) q
  let D := roundContinuousFiber (roundNormalDefectColumn A) (roundNormalDefectColumn_continuous hA) q
  let T := roundContinuousFiber (skewStressColumn A) (skewStressColumn_continuous hA) q
  ‖s • J.hessian+P‖^2+‖D‖^2+s^2*‖J.value‖^2+2*s*⟪T,J.hessian+J.wedge⟫_ℝ

set_option maxHeartbeats 900000 in
/-- The smooth skew identity in the exact Hilbert coordinates used
for its weak closure. The additional variable is the physical
round H² graph representative of each of the two smooth functions. -/
theorem smooth_antisymmetric_skew_hilbert (hn : 0 < n) (pair : SmoothPair ρ A)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {s : ℝ} (hs : s ≠ 0)
    {B C : ℝ}
    (hu : ∀ᵐ x ∂round n, |roundH2Value (smoothRoundH2 (round n) (round_support n) f hf) x| ≤ B)
    (hv : ∀ᵐ x ∂round n, |roundH2Value (smoothRoundH2 (round n) (round_support n) g hg) x| ≤ C)
    (hdu : MemLp (roundH2Gradient (smoothRoundH2 (round n) (round_support n) f hf)) 4 (round n))
    (hdv : MemLp (roundH2Gradient (smoothRoundH2 (round n) (round_support n) g hg)) 4 (round n)) :
    let u := smoothRoundH2 (round n) (round_support n) f hf
    let v := smoothRoundH2 (round n) (round_support n) g hg
    let J := antisymmetricRoundJet u v hu hv hdu hdv
    s^2*‖J.wedge‖^2=antisymmetricSkewEnergy A pair.2.1.continuous s J := by
  let μ := round n
  let u := smoothRoundH2 μ (round_support n) f hf
  let v := smoothRoundH2 μ (round_support n) g hg
  let J := antisymmetricRoundJet u v hu hv hdu hdv
  let q := s • J.divergence
  let q₀ x := -s*(f x*lapS g x-g x*lapS f x)
  let P := roundContinuousFiber (roundComplementColumn A) (roundComplementColumn_continuous pair.2.1.continuous) q
  let D := roundContinuousFiber (roundNormalDefectColumn A) (roundNormalDefectColumn_continuous pair.2.1.continuous) q
  let T := roundContinuousFiber (skewStressColumn A) (skewStressColumn_continuous pair.2.1.continuous) q
  have hU : roundH2Value u =ᵐ[μ] f :=
    (memLp_roundSupport (round_support n) hf.continuous).coeFn_toLp
  have hV : roundH2Value v =ᵐ[μ] g :=
    (memLp_roundSupport (round_support n) hg.continuous).coeFn_toLp
  have hDU : roundH2Gradient u =ᵐ[μ] gradS f :=
    (memLp_roundSupport (round_support n) (contDiff_roundGrad hf).continuous).coeFn_toLp
  have hDV : roundH2Gradient v =ᵐ[μ] gradS g :=
    (memLp_roundSupport (round_support n) (contDiff_roundGrad hg).continuous).coeFn_toLp
  have hQ : q =ᵐ[μ] q₀ := by
    filter_upwards [Lp.coeFn_smul s J.divergence,antisymmetricRoundJet_divergence_ae u v hu hv hdu hdv,
      hU,hV,roundH2D_smooth_ae hf,roundH2D_smooth_ae hg] with x hq hJ h₁ h₂ h₃ h₄
    change q x=q₀ x
    rw [hq,Pi.smul_apply,hJ,h₁,h₂,h₃,h₄]
    change s*(f x*(-lapS g x)-g x*(-lapS f x))=_
    unfold q₀
    ring
  have hJv : J.value =ᵐ[μ] antisymmetricGradient f g := by
    filter_upwards [antisymmetricRoundJet_value_ae u v hu hv hdu hdv,hU,hV,hDU,hDV] with x hJ h₁ h₂ h₃ h₄
    rw [hJ,h₁,h₂,h₃,h₄]
    rfl
  have hJh : J.hessian =ᵐ[μ] fun x => Geometry.tensorCoordinates (antisymmetricHessian f g x) := by
    filter_upwards [antisymmetricRoundJet_hessian_ae u v hu hv hdu hdv,hU,hV,
      roundH2Hess_smooth_ae hf,roundH2Hess_smooth_ae hg] with x hJ h₁ h₂ h₃ h₄
    rw [hJ,h₁,h₂,h₃,h₄]
    rfl
  have hJw : J.wedge =ᵐ[μ] fun x => wedgeComponents (gradS f x) (gradS g x) := by
    filter_upwards [antisymmetricRoundJet_wedge_ae u v hu hv hdu hdv,hDU,hDV] with x hJ h₁ h₂
    rw [hJ,h₁,h₂]
  have hJsum : J.hessian+J.wedge =ᵐ[μ] fun x => Geometry.tensorCoordinates
      (covD (antisymmetricGradient f g) x) := by
    filter_upwards [Lp.coeFn_add J.hessian J.wedge,hJh,hJw,round_support n] with x hx hh hw hxS
    rw [hx,Pi.add_apply,hh,hw,covD_antisymmetricGradient hn hf hg hxS,map_add,antisymmetricGradientTensor_coord]
  have hJP : s • J.hessian+P =ᵐ[μ] fun x => Geometry.tensorCoordinates
      (s • antisymmetricHessian f g x+q₀ x • complement A x) := by
    filter_upwards [Lp.coeFn_add (s • J.hessian) P,Lp.coeFn_smul s J.hessian,hJh,hQ,
      roundContinuousFiber_ae _ (roundComplementColumn_continuous pair.2.1.continuous) q]
      with x hx hsx hJ hq hp
    rw [hx,Pi.add_apply,hsx,Pi.smul_apply,hJ,hp,hq,map_add,map_smul,map_smul]
    rfl
  have hD : D =ᵐ[μ] fun x => q₀ x*Real.sqrt (1-hsSq (complement A x)) := by
    filter_upwards [hQ,roundContinuousFiber_ae _ (roundNormalDefectColumn_continuous pair.2.1.continuous) q]
      with x hx hD₀
    rw [hD₀,hx]
    rfl
  have hDSq : ‖D‖^2 = ∫ x,(q₀ x)^2*(1-hsSq (complement A x)) ∂μ := by
    rw [lp_norm_sq_eq_of_ae _ _ hD]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    have hD₀ : 0 ≤ 1-hsSq (complement A x) := sub_nonneg.mpr
      (complement_hsSq_le_one hn hx (pair.2.2.2 x hx).2.1)
    change ‖q₀ x*Real.sqrt (1-hsSq (complement A x))‖^2=_
    rw [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt hD₀]
  have hT : T =ᵐ[μ] fun x => Geometry.tensorCoordinates (q₀ x • A x) := by
    filter_upwards [hQ,roundContinuousFiber_ae _ (skewStressColumn_continuous pair.2.1.continuous) q]
      with x hx hTx
    rw [hTx,hx,map_smul]
    rfl
  have hPair : ⟪T,J.hessian+J.wedge⟫_ℝ =
      ∫ x,⟪Geometry.tensorCoordinates (q₀ x • A x),
        Geometry.tensorCoordinates (covD (antisymmetricGradient f g) x)⟫_ℝ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hT,hJsum] with x hx hy
    rw [hx,hy]
  change s^2*‖J.wedge‖^2=‖s • J.hessian+P‖^2+‖D‖^2+s^2*‖J.value‖^2+2*s*⟪T,J.hessian+J.wedge⟫_ℝ
  rw [lp_norm_sq_eq_of_ae _ _ hJw,lp_norm_sq_eq_of_ae _ _ hJP,hDSq,lp_norm_sq_eq_of_ae _ _ hJv,hPair]
  exact actual_antisymmetric_skew_green hn pair hf hg hs

end YauGap.Endpoint
