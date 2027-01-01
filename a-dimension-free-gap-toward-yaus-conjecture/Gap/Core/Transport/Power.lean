module
public import Gap.Core.Comparison.CommonWedge

/-! # Exact integration of the common heat singularity with exponent 51/100 -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transport
open scoped ENNReal
open YauGap.Comparison YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  {c C T D t l r : ℝ} {Z : ℝ → Amb n → ℝ}
  (S : CommonPhysicalSources hn p h s ι)

theorem short_power (ht : 0 < t) (hr : 0 < r) :
    (∫⁻ l in Ioo 0 (r*t), ENNReal.ofReal ((t/l)^firstExponent)) =
      ENNReal.ofReal ((100/49:ℝ)*t*r^gainExponent) := by
  let J := Ioo (0:ℝ) (r*t)
  have hrt := mul_pos hr ht
  have hi : IntegrableOn (fun l : ℝ => l^(-firstExponent)) J :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hrt).mpr (by unfold firstExponent; norm_num)
  have hp : (∫ l in J, l^(-firstExponent)) = (100/49:ℝ)*(r*t)^gainExponent := by
    rw [show J = Ioo 0 (r*t) from rfl,restrict_Ioo_eq_restrict_Ioc,
      ← intervalIntegral.integral_of_le hrt.le,
      integral_rpow (Or.inl (by unfold firstExponent; norm_num : (-1:ℝ)< -firstExponent))]
    rw [show -firstExponent+1=gainExponent by unfold firstExponent gainExponent; norm_num,
      Real.zero_rpow (by unfold gainExponent; norm_num : gainExponent ≠ 0),sub_zero]
    unfold gainExponent
    ring
  have hm : (∫⁻ l in J, ENNReal.ofReal ((t/l)^firstExponent)) =
      ∫⁻ l in J, ENNReal.ofReal (t^firstExponent*l^(-firstExponent)) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (s := J) measurableSet_Ioo] with l hl
    rw [Real.div_rpow ht.le hl.1.le,Real.rpow_neg hl.1.le,div_eq_mul_inv]
  have hn' : ∀ᵐ l ∂volume.restrict J, 0 ≤ t^firstExponent*l^(-firstExponent) := by
    filter_upwards [ae_restrict_mem (s := J) measurableSet_Ioo] with l hl
    have := hl.1
    positivity
  have hT : t^firstExponent*t^gainExponent = t := by
    rw [← Real.rpow_add ht,show firstExponent+gainExponent = 1 by
      unfold firstExponent gainExponent; norm_num,Real.rpow_one]
  apply hm.trans
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) hn',integral_const_mul,hp,
    Real.mul_rpow hr.le ht.le]
  congr 1
  calc
    _ = (100/49:ℝ)*(t^firstExponent*t^gainExponent)*r^gainExponent := by ring
    _ = _ := by rw [hT]

end YauGap.Transport
