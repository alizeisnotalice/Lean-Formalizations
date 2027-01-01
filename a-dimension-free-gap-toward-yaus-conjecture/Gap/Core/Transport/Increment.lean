module
public import Gap.Core.Transport.Power

/-! # Integration of a heat bound at a fixed center -/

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

def primitiveMass (σ : Measure (Amb n)) (r t : ℝ) (x : Amb n) :=
  ∫⁻ l in Ioo 0 (r*t), ENNReal.ofReal (measureHeat σ l x)

theorem short_bound (ht : 0 < t) (hr : r ∈ Ioc 0 1) (hH : 0 ≤ H)
    {σ : Measure (Amb n)} {x : Amb n}
    (hb : ∀ l ∈ Ioc 0 t, measureHeat σ l x ≤ H*(t/l)^firstExponent) :
    primitiveMass σ r t x ≤ ENNReal.ofReal (H*((100/49:ℝ)*t*r^gainExponent)) := by
  rw [ENNReal.ofReal_mul hH,← short_power ht hr.1,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
  rw [← ENNReal.ofReal_mul hH]
  exact ENNReal.ofReal_le_ofReal (hb l ⟨hl.1,hl.2.le.trans (mul_le_of_le_one_left ht.le hr.2)⟩)

def massConstant (C : ℝ) := 24*C*Real.exp 1935000*(100/49)
def spatialMass (C s r : ℝ) := massConstant C*s*r^gainExponent

theorem single_upper (hs : 0 < s) (hc : 0 < c) (hcc : c ≤ C)
    (ht : 0 < t) (htU : 2*t ≤ S.U) (hsmall : C*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    (hr : r ∈ Ioc 0 1) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    primitiveMass (S.law.restrict (centralBand c C s S.scale t)) r t x ≤
      ENNReal.ofReal (spatialMass C s r*Real.exp (-(Comparison.rate*(distBand c C s S.scale t x)^2))) := by
  let b := distBand c C s S.scale t x
  let H := 24*C*Real.exp 1935000*(s/t)
  have hc' := hc.trans_le hcc
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have h1 := mul_nonneg hH (Real.exp_nonneg (-(Comparison.rate*b^2)))
  refine (short_bound ht hr h1 ?_).trans_eq ?_
  · intro l hl
    apply (S.restricted_band_heat hs hc hcc ht htU hsmall hl hx).trans
    rw [mul_right_comm H (Real.exp _)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hH
      (Real.rpow_nonneg (div_nonneg ht.le hl.1.le) firstExponent))
    apply Real.exp_le_exp.mpr
    change -(b^2/245760000) ≤ -(Comparison.rate*b^2)
    unfold Comparison.rate bandHeatExponent
    linarith only [sq_nonneg b]
  · congr 1
    unfold spatialMass massConstant H b
    field_simp

end YauGap.Transport
