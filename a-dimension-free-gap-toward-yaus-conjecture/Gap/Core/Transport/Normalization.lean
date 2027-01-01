module
public import Gap.Core.Transport.RowColumn
public import Gap.Core.Schur.Product

/-! # Cancellation of the physical scale in the squared trace estimates -/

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


def transportConstant (C : ℝ) := massConstant C*((3/2:ℝ)*C*(100/49))

theorem scale_cancel (hC : 0 < C) (hs : 0 < s) (hr : 0 < r) {L : ℝ} (hL : 0 ≤ L) :
    ENNReal.ofReal (s⁻¹)^2 * (ENNReal.ofReal (spatialMass C s r*L) *
      ENNReal.ofReal (columnMass C s r)) =
        ENNReal.ofReal (transportConstant C * L * r^(2*gainExponent)) := by
  have hm : 0 ≤ massConstant C := by unfold massConstant; positivity
  unfold spatialMass columnMass transportConstant
  rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ s⁻¹),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ massConstant C*s*r^gainExponent*L),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (s⁻¹)^2)]
  congr 1
  rw [two_mul,Real.rpow_add hr]
  field_simp
  <;> ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_normalize {s : ℝ} (hs : 0 < s) (x : E) :
    ‖s⁻¹ • x‖ₑ^2 = ENNReal.ofReal (s⁻¹)^2 * ‖x‖ₑ^2 := by
  rw [← ofReal_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
    ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),ofReal_norm,mul_pow]

theorem normalize_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} {v : X → E}
    (hC : 0 < C) (hs : 0 < s) (hr : 0 < r) {L : ℝ} (hL : 0 ≤ L) {Q : ℝ≥0∞}
    (hb : (∫⁻ x, ‖v x‖ₑ^2 ∂μ) ≤
      ENNReal.ofReal (spatialMass C s r*L) * ENNReal.ofReal (columnMass C s r) * Q) :
    (∫⁻ x, ‖s⁻¹ • v x‖ₑ^2 ∂μ) ≤ ENNReal.ofReal (transportConstant C * L * r^(2*gainExponent))*Q := by
  simp_rw [norm_normalize hs]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),←scale_cancel hC hs hr hL,
    mul_assoc (ENNReal.ofReal (s⁻¹)^2)]
  exact mul_le_mul_right hb _

end YauGap.Transport
