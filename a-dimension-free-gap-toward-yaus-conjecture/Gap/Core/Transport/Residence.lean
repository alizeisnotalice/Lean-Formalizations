module
public import Gap.Core.Transport.Range

/-! # The integrated common-source heat primitive on every central band -/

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
  {S : CommonPhysicalSources hn p h s ι}
variable (B : Range S c C T)

include B in
theorem Range.row (ht : t ∈ Ioc 0 T) (hr : r ∈ Ioc 0 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    primitiveMass (S.law.restrict (centralBand c C s S.scale t)) r t x ≤
      ENNReal.ofReal (spatialMass C s r) := by
  apply (single_upper S B.hs B.hc B.hcc ht.1 (B.time ht).1 (B.time ht).2 hr hx).trans
  apply ENNReal.ofReal_le_ofReal
  have h1 := B.hc.trans_le B.hcc
  have h2 := B.hs
  have h3 := hr.1
  exact mul_le_of_le_one_right (by unfold spatialMass massConstant; positivity)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold Comparison.rate bandHeatExponent; positivity)))

include B in
/-- Formula (M:9) at every spherical target. -/
theorem M9 (hr : r ∈ Ioc 0 1) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (∫⁻ t, primitiveMass (S.law.restrict (centralBand c C s S.scale t)) r t x ∂logTime T) ≤
      ENNReal.ofReal (spatialMass C s r*residence c C) := by
  have h1 := B.hc.trans_le B.hcc
  have h2 := B.hs
  have h3 := hr.1
  have hp : 0 ≤ spatialMass C s r := by unfold spatialMass massConstant; positivity
  rw [ENNReal.ofReal_mul hp]
  refine le_trans ?_ (mul_le_mul_right (common_residence S B.hs B.hc B.hcc B.hT B.hU hx) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_time T] with t ht
  rw [← ENNReal.ofReal_mul hp]
  exact single_upper S B.hs B.hc B.hcc ht.1 (B.time ht).1 (B.time ht).2 hr hx

end YauGap.Transport
