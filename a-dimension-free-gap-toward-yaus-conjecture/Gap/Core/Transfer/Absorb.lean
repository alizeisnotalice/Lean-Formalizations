module
public import Gap.Core.Transfer.Current

/-! # Integrated absorption of the projection term -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

theorem projection_nonneg {J : Amb n → ℝ} (hJ : Fisher (projected U p) J)
    (F : Amb n → ℝ) : 0 ≤ projection U p F :=
  integral_nonneg_of_ae (hJ.positive.mono fun _ h => h _)

theorem projection_absorb (hn : 0 < n) (h : SmoothPair ρ A) (hM : 0 ≤ M)
    (hU : IsRoundSymmetricTensor U) (hp : ContDiff ℝ ∞ p) (hw : ContDiff ℝ ∞ w)
    (hf : ContDiff ℝ ∞ F) (hF : Bounded M F) (hW : Bounded M w)
    {J : Amb n → ℝ} (hJ : Fisher (projected U p) J) (hc : Cost (round n) J K)
    (hew : energy (weighted ρ) A w ≤ K) (hef : energy (weighted ρ) A F ≤ H) :
    let R := twoStressR ρ A U w p
    (∫ x, F x * ⟪divTensor R x,gradS F x⟫_ℝ + ⟪R x (gradS F x),gradS F x⟫_ℝ ∂round n) +
      1/2 * projection U p F ≤ 2*M*(K+H) + (M^2/2)*K := by
  have h1 := cost_volume hn h hw hew
  have h2 := cost_volume hn h hf hef
  have h3 := ((h1.add h2).mul (by positivity : 0 ≤ 2*M)).add
    (hc.mul (by positivity : 0 ≤ M^2/2))
  have hω := isotropic_round_stress hn
  have hdf := (contDiff_gradS hf).continuous
  have hP := smooth_projected hU hp
  have hR : ContDiff ℝ ∞ (twoStressR ρ A U w p) :=
    ((h.1.mul hw).smul h.2.1).sub hP
  refine h3.absorb ?_ ?_ (current_le hn h hU hp hw hF hW hJ)
  · exact hω.integrable ((hf.continuous.mul ((contDiff_divTensor hR).continuous.inner hdf)).add
      ((hR.continuous.clm_apply hdf).inner hdf))
  · exact hω.integrable ((hP.continuous.clm_apply hdf).inner hdf)

end YauGap.Transfer
