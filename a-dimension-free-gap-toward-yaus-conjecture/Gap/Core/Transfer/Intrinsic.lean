module
public import Gap.Core.Transfer.Support
public import Gap.Endpoint.RoundResidual

/-! # The intrinsic cross term with only a restricted trace bound -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

theorem intrinsic_cross (h : SmoothPair ρ A) (hM : 0 ≤ M)
    (hm : Marker ρ s F G) (hl : ContDiff ℝ ∞ L)
    (hW : ∀ᵐ x ∂weighted ρ, 0 ≤ W x) (hg : Supported W M G)
    (hF : Bounded M F) (hG : Bounded M G) (hL : Bounded M L)
    (hc : Cost (weighted ρ) (fun x => W x*e A L x) K)
    (hf : energy (weighted ρ) A F ≤ H) (hu : energy (weighted ρ) A G ≤ H)
    (hb : energy (weighted ρ) A (G-F) ≤ H) :
    (∫ x, ⟪A x (F x • gradS (G-F) x - (G-F) x • gradS F x),gradS L x⟫_ℝ -
       2 * L x * ⟪A x (gradS (G-F) x),gradS F x⟫_ℝ ∂weighted ρ) ≤
       M*((H+H)+2*M*K)+M*(H+H) := by
  have h1 := cost_energy h hm.smooth hf
  have h2 := cost_energy h hm.source hu
  have h3 := cost_energy h hm.residual hb
  have h4 := (((h2.add h1).add (hc.mul (by positivity : 0 ≤ 2*M))).mul hM).add
    ((h3.add h1).mul hM)
  apply h4.upper
  · have hdf := (contDiff_gradS hm.smooth).continuous
    have hdb := (contDiff_gradS hm.residual).continuous
    have hA := h.2.1.continuous
    exact h.2.2.1.integrable (((hA.clm_apply ((hm.smooth.continuous.smul hdb).sub
      (hm.residual.continuous.smul hdf))).inner (contDiff_gradS hl).continuous).sub
        (((continuous_const (y := (2:ℝ))).mul hl.continuous).mul ((hA.clm_apply hdb).inner hdf)))
  · have hgw : ∀ᵐ x ∂weighted ρ, (G x = 0 ∧ gradS G x = 0) ∨ 1 ≤ M*W x :=
      (withDensity_absolutelyContinuous _ _) hg
    filter_upwards [h.2.2.1.2.1,h.2.2.1.2.2.2.1,hW,hgw] with x hx ha hw hsx
    have he : F x • gradS (G-F) x - (G-F) x • gradS F x =
        F x • gradS G x - G x • gradS F x := by
      rw [round_gradient_sub hm.source hm.smooth,Pi.sub_apply,Pi.sub_apply,smul_sub,sub_smul]
      abel
    rw [he,sub_eq_add_neg]
    apply add_le_add (support_point ha hM hw hsx (hF x hx) (hG x hx))
    apply (neg_le_abs _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    rw [mul_comm 2 |L x|,mul_assoc]
    exact mul_le_mul (hL x hx) (quadratic_pair ha _ _) (by positivity) hM

end YauGap.Transfer
