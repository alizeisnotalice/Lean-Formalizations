module

public import Gap.Endpoint.AntisymmetricWeakJet

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery Mixed InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace

variable {n : ℕ}

/-- The skew graph coordinates of the two smooth test inputs identify
with the actual tangent field and its full covariant derivative. -/
theorem smooth_antisymmetric_jet_value (hn : 0 < n)
    {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {B C : ℝ}
    (hu : ∀ᵐ x ∂round n, |roundH2Value (smoothRoundH2 (round n) (round_support n) f hf) x| ≤ B)
    (hv : ∀ᵐ x ∂round n, |roundH2Value (smoothRoundH2 (round n) (round_support n) g hg) x| ≤ C)
    (hdu : MemLp (roundH2Gradient (smoothRoundH2 (round n) (round_support n) f hf)) 4 (round n))
    (hdv : MemLp (roundH2Gradient (smoothRoundH2 (round n) (round_support n) g hg)) 4 (round n)) :
    let u := smoothRoundH2 (round n) (round_support n) f hf
    let v := smoothRoundH2 (round n) (round_support n) g hg
    let J := antisymmetricRoundJet u v hu hv hdu hdv
    (J.value =ᵐ[round n] antisymmetricGradient f g) ∧
      J.hessian+J.wedge =ᵐ[round n] fun x =>
        Geometry.tensorCoordinates (covD (antisymmetricGradient f g) x) := by
  let μ := round n
  let u := smoothRoundH2 μ (round_support n) f hf
  let v := smoothRoundH2 μ (round_support n) g hg
  let J := antisymmetricRoundJet u v hu hv hdu hdv
  have hU : roundH2Value u =ᵐ[μ] f :=
    (memLp_roundSupport (round_support n) hf.continuous).coeFn_toLp
  have hV : roundH2Value v =ᵐ[μ] g :=
    (memLp_roundSupport (round_support n) hg.continuous).coeFn_toLp
  have hDU : roundH2Gradient u =ᵐ[μ] gradS f :=
    (memLp_roundSupport (round_support n) (contDiff_roundGrad hf).continuous).coeFn_toLp
  have hDV : roundH2Gradient v =ᵐ[μ] gradS g :=
    (memLp_roundSupport (round_support n) (contDiff_roundGrad hg).continuous).coeFn_toLp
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
  exact ⟨hJv,hJsum⟩

end YauGap.Endpoint
