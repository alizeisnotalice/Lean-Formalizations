module
public import Gap.Core.Transport.RowColumn
@[expose] public noncomputable section
namespace YauGap.Transport
open MeasureTheory Filter Set Geometry Selection Moving Recovery Endpoint Comparison Transfer Heat
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{hn:0<n}{p:RoundDensityBounds ρ}{h:SmoothPair ρ A}{s:ℝ}{ι:Type*}
  (S:CommonPhysicalSources hn p h s ι){c C T:ℝ}
theorem M20_single_upper_strong (hs : 0 < s) (hc : 0 < c) (hcc : c ≤ C)
    (ht : 0 < t) (htU : 2*t ≤ S.U) (hsmall : C*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    (hr : r ∈ Ioc 0 1) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    primitiveMass (S.law.restrict (centralBand c C s S.scale t)) r t x ≤
      ENNReal.ofReal (spatialMass C s r*Real.exp (-((2*Comparison.rate)*(distBand c C s S.scale t x)^2))) := by
  let b := distBand c C s S.scale t x
  let H := 24*C*Real.exp 1935000*(s/t)
  have hc' := hc.trans_le hcc
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have h1 := mul_nonneg hH (Real.exp_nonneg (-((2*Comparison.rate)*b^2)))
  refine (short_bound ht hr h1 ?_).trans_eq ?_
  · intro l hl
    apply (S.restricted_band_heat hs hc hcc ht htU hsmall hl hx).trans
    rw [mul_right_comm H (Real.exp _)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hH
      (Real.rpow_nonneg (div_nonneg ht.le hl.1.le) firstExponent))
    apply Real.exp_le_exp.mpr
    change -(b^2/245760000) ≤ -((2*Comparison.rate)*b^2)
    unfold Comparison.rate bandHeatExponent
    linarith only [sq_nonneg b]
  · congr 1
    unfold spatialMass massConstant H b
    field_simp

end YauGap.Transport
