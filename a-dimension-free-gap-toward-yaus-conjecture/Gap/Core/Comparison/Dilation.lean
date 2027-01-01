module
public import Gap.Core.Comparison.Factor

/-! # The half-time and full-time bounds in the moving variables -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal
variable {hn : 0 < n} {h : SmoothPair ρ A} {ε b c C T : ℝ}
  (B : Band hn h s ε b M c C T)

variable {t l z D η : ℝ}

def Band.distance (t z : ℝ) (x : Amb n) :=
  max 0 (logBandDistance (Real.log (c*s)) (Real.log (C*s)) (Real.log (B.scale t x))-144*Real.log z)

include B in
theorem Band.coeff_nonneg (ht : 0 < t) (hD : 0 ≤ D) :
    0 ≤ D*(bandHeatConstant C*(s/t)) := by
  have := B.hs
  have := B.Cpos
  unfold bandHeatConstant
  positivity

theorem Band.mask_budget (ht : t ∈ Ioc 0 T) (hz : 1 ≤ z) (hw : Charge w) (he : raw w = B.law)
    (m : MaskAt (B.central t) D F) (hl : t/2 ≤ l) (hlz : l ≤ z*t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let Q := 6*(D*(bandHeatConstant C*(s/t)))
    let d := envelope (ε^2/32) (B.distance t z x) (z*t)
    heatApply (kernel n) l (w*F) x ≤ Q ∧ heatApply (kernel n) l (w*F) x ≤ d^2*Q := by
  have hlp : 0 < l := lt_of_lt_of_le (half_pos ht.1) hl
  have henv := actual_band_heat_envelope hn B.p h B.hs B.hε B.hb B.hM B.u B.q B.hq B.hq₀ B.hu
    B.hc B.hcc ht.1 hlp (B.small ht).1 (B.small ht).2 hz hlz hx
  have hle := (B.mask_heat ht hw he m hlp hx).trans (mul_le_mul_of_nonneg_left henv m.hd)
  apply adjusted_budget (B.coeff_nonneg ht.1 m.hd)
    (by have := ht.1; positivity) (upper_factor ht.1 hl)
  rw [mul_assoc D,mul_assoc D]
  exact hle

def errorCoeff (η D C : ℝ) := 4608*(1+η⁻¹)*D*bandHeatConstant C

theorem Band.error_bound (hη : 0 < η) (ht : t ∈ Ioc 0 T) (hz : 1 ≤ z) (hw : Charge w)
    (he : raw w = B.law) (m : MaskAt (B.central t) D F) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    error hn η (z*t) A (w*F) x ≤
      ENNReal.ofReal ((errorCoeff η D C*s*z)*envelope (ε^2/32) (B.distance t z x) (z*t)) := by
  have htp := ht.1
  have hzt := le_mul_of_one_le_left htp.le hz
  have hp := htp.trans_le hzt
  have hf := hw.mul m.charge
  obtain ⟨L,hL⟩ := hf.bdd
  have h1 := fun y hy => (B.mask_budget ht hz hw he m (div_le_div_of_nonneg_right hzt (by norm_num : (0:ℝ) ≤ 2))
    (half_le_self hp.le) (x := y) hy).1
  have h2 := (B.mask_budget ht hz hw he m ((half_le_self htp.le).trans hzt) le_rfl hx).2
  have hQ := mul_nonneg (by norm_num : (0:ℝ) ≤ 6) (B.coeff_nonneg htp m.hd)
  have he' := row_replace hn h hη hp hf.meas hL hf.pos hQ (profile_estimates _ _ _).1 h1 hx h2
  apply ENNReal.ofReal_le_ofReal
  exact (sub_le_iff_le_add'.mpr he').trans_eq (by unfold errorCoeff; field_simp; ring)

end YauGap.Comparison
