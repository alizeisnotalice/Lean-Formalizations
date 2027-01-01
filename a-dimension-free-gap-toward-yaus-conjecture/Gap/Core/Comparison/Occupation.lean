module
public import Gap.Core.Comparison.Dilation

/-! # Logarithmic occupation for the displacement error -/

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

def residence (c C : ℝ) :=
  Real.exp (2*rate)*(20*(1+Real.log (C/c)+(52:ℝ)*Real.log 2))*(1+2/rate)/(1-Real.exp (-rate/2))

theorem residence_nonneg (hc : 0 < c) (hcc : c ≤ C) : 0 ≤ residence c C := by
  have hr : 0 < rate := by unfold rate bandHeatExponent; norm_num
  have hlog : 0 ≤ Real.log (C/c) := Real.log_nonneg ((one_le_div hc).mpr hcc)
  have hlog₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hDen : 0 < 1-Real.exp (-rate/2) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by linarith only [hr]))
  exact div_nonneg (by positivity) hDen.le

/-- Same occupation argument as for the heat primitive, at half the Gaussian rate. -/
theorem Band.envelope_budget {z R : ℝ} (hz : 1 ≤ z) (hR : 0 ≤ R)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (∫⁻ w in Iic (Real.log T), ENNReal.ofReal ((R*z)*
      envelope (ε^2/32) (B.distance (Real.exp w) z x) (z*Real.exp w))) ≤
        ENNReal.ofReal ((R*(145*residence c C+1))*z^2) := by
  let I := Iic (Real.log T)
  let G := fun w : ℝ => Real.exp (-(rate*(B.distance (Real.exp w) z x)^2))
  let E := fun w : ℝ => late (ε^2/32) (z*Real.exp w)
  let Q := residence c C
  have hz₀ := zero_lt_one.trans_le hz
  have hQ := residence_nonneg B.hc B.hcc
  have hLog := Real.log_nonneg hz
  have hO := actual_logBand_gaussian_occupation hn B.p h B.hs B.hε B.hb B.hM B.u B.q B.hq
    B.hq₀ B.hu B.hc B.hcc B.hT B.hTU (r := rate) (a := 144*Real.log z)
    (by unfold rate bandHeatExponent; positivity) (mul_nonneg (by norm_num) hLog) hx
  have hOE : (∫⁻ w in I, ENNReal.ofReal (G w)) ≤ ENNReal.ofReal (Q*(1+144*Real.log z)) := by
    change (∫⁻ w in I, ENNReal.ofReal (G w)) ≤ _ at hO
    exact hO.trans_eq (by congr 1; dsimp only [Q,residence]; ring)

  have hE (w : ℝ) : 0 ≤ E w := by dsimp only [E,late]; split <;> norm_num
  have hEM : Measurable (fun w => ENNReal.ofReal (E w)) := by
    apply ENNReal.measurable_ofReal.comp
    have he : MeasurableSet {w : ℝ | ε^2/32 < 2*(z*Real.exp w)} :=
      measurableSet_lt measurable_const (by fun_prop)
    exact measurable_const.piecewise he measurable_const
  have hK := mul_nonneg hR hz₀.le
  change (∫⁻ w in I, ENNReal.ofReal ((R*z)*(G w+E w))) ≤ _
  have hG (w : ℝ) : 0 ≤ G w := Real.exp_nonneg _
  simp_rw [ENNReal.ofReal_mul hK,ENNReal.ofReal_add (hG _) (hE _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_right _ hEM]
  calc
    _ ≤ ENNReal.ofReal (R*z)*(ENNReal.ofReal (Q*(1+144*Real.log z))+ENNReal.ofReal (Real.log z)) :=
      mul_le_mul_right (add_le_add hOE (late_heat_lintegral B.hT B.hTU hz)) _
    _ = ENNReal.ofReal ((R*z)*(Q*(1+144*Real.log z)+Real.log z)) := by
      have : 0 ≤ Q := hQ
      rw [← ENNReal.ofReal_add (by positivity) hLog,← ENNReal.ofReal_mul hK]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hz' := (Real.log_le_sub_one_of_pos hz₀).trans (sub_le_self _ zero_le_one)
      have hh : 1+144*Real.log z ≤ 145*z := by linarith only [hz',hz]
      apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hh hQ) hz') hK).trans_eq
      ring

end YauGap.Comparison
