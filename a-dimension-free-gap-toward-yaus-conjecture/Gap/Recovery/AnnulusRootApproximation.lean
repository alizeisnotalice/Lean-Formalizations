module

public import Gap.Recovery.AnnulusPositiveApproximation

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

theorem regularizedCharge_abs_le (hn : 0 < n) {ρ : Amb n → ℝ} (D : RoundDensityBounds ρ)
    {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M) {f : Amb n → ℝ}
    (hf : Integrable (ρ*f) (round n)) (hb : ∀ᵐ x ∂round n, |ρ x*f x| ≤ M)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    |regularizedCharge D t f x| ≤ M/D.lower := by
  have hF (c : ℝ) := round_heat_apply_const hn ht.le hx c
  have hU := round_heat_apply_mono_ae hn ht hx hf (integrable_const M)
    (hb.mono fun y hy => (le_abs_self (ρ y*f y)).trans hy)
  rw [hF] at hU
  have hL := round_heat_apply_mono_ae hn ht hx (integrable_const (-M)) hf
    (hb.mono fun y hy => (abs_le.mp hy).1)
  rw [hF] at hL
  have hR := D.lower_pos.trans_le (D.lower_le x hx)
  unfold regularizedCharge
  simp only [Pi.mul_apply,densityReciprocal_eq D hx,abs_mul,abs_of_nonneg (inv_nonneg.mpr hR.le)]
  rw [div_eq_mul_inv]
  exact mul_le_mul (abs_le.mpr ⟨hL,hU⟩) ((inv_le_inv₀ hR D.lower_pos).2 (D.lower_le x hx))
    (inv_nonneg.mpr hR.le) hM

theorem regularizedCharge_root_primitive (hn : 0 < n) {ρ : Amb n → ℝ} (D : RoundDensityBounds ρ)
    (hρ : ContDiff ℝ ∞ ρ) {l t M B ε : ℝ} (hl : 0 ≤ l) (ht : 0 < t) (hM : 0 ≤ M)
    (hε : 0 < ε) {f : Amb n → ℝ} (hf : MemLp (ρ*f) 2 (round n))
    (hpos : 0 ≤ᵐ[round n] f) (hb : ∀ᵐ x ∂round n, |ρ x*f x| ≤ M)
    (hB : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (ρ*f) x ≤ B)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let u := shiftedPositiveRoot ε ∘ regularizedCharge D t f
    Endpoint.roundHeatPrimitive n l (fun y => ρ y*u y^2) x ≤ B+ε*(l*D.upper) := by
  intro u
  let a := regularizedCharge D t f
  have ha := regularizedCharge_smooth hn D hρ ht (hf.integrable (by norm_num))
  have hu : ContDiff ℝ ∞ u := (shiftedPositiveRoot_smooth hε).comp ha
  have hc : ∀ y, ‖y‖ = Real.sqrt n → ρ y*u y^2 = ((ρ*a)+ε • ρ) y := by
    intro y hy
    have h0 := regularizedCharge_nonneg hn D ht hpos hy
    have hb : 0 ≤ a y+ε := add_nonneg h0 hε.le
    change ρ y*(shiftedPositiveRoot ε (a y))^2 = ρ y*a y+ε*ρ y
    rw [shiftedPositiveRoot_eq hε (by linarith only [h0,hε]),Real.sq_sqrt hb]
    ring
  have hPrim := regularizedCharge_primitive hn D hρ hl ht hM hf hb hB hx
  have hρB := round_heat_primitive_mono hn hl hρ.continuous continuous_const D.le_upper hx
  have hC : Endpoint.roundHeatPrimitive n l (fun _ => D.upper) x = l*D.upper := by
    let X : RoundSupport n := ⟨x,hx⟩
    exact (roundHeatPrimitiveMap_apply_restrict hn hl continuous_const X).symm.trans (by
      have he := congrArg (fun z : C(RoundSupport n,ℝ) => z X) (roundHeatPrimitiveMap_const hn hl D.upper)
      exact he)
  rw [hC] at hρB
  change Endpoint.roundHeatPrimitive n l (ρ*u^2) x ≤ _
  rw [round_heat_primitive_congr hn hl (hρ.continuous.mul (hu.continuous.pow 2))
    ((hρ.mul ha).continuous.add (hρ.continuous.const_smul ε)) hc hx,
    round_heat_primitive_add hn hl (hρ.mul ha).continuous (hρ.continuous.const_smul ε) hx,
    round_heat_primitive_smul]
  exact add_le_add hPrim (mul_le_mul_of_nonneg_left hρB hε.le)

end YauGap.Recovery
