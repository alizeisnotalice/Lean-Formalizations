module

public import Gap.Moving.ActualScaleDerivative
public import Gap.Moving.ScalePrimitiveBounds

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace YauGap.Moving

/-- Smallness relative to the ceiling at the final time propagates to
all earlier times. The actual logarithmic primitive then has numerical
comparison constants on the active scale. -/
theorem actual_scale_primitive_active {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    v t x ≤ scaleCeiling s t/(2^52 : ℝ) →
      (∀ l ∈ Ioc 0 t, v l x ≤ scaleCeiling s l/(2^52 : ℝ)) ∧
      IntegrableOn (fun l => v l x/l) (Ioo 0 t) ∧
      v t x/96 ≤ scalePrimitive v t x ∧ scalePrimitive v t x ≤ 4*v t x := by
  dsimp only
  intro hsmall
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let f := fun l => v l x
  have htime (l : ℝ) (hl : l ∈ Ioc 0 t) := actual_temporal_moving_scale hn p h hs hε hb hM
    u q hq hq₀ hu hl.1 ((mul_le_mul_of_nonneg_left hl.2 (by norm_num : (0 : ℝ) ≤ 2)).trans htU) hx
  have hDiff (l : ℝ) (hl : l ∈ Ioc 0 t) : DifferentiableAt ℝ (fun r => Real.log (f r)) l := by
    have hlU : l < ε^2/32 := by linarith only [hl.1,hl.2,htU]
    have H := actual_moving_scale_hasDerivAt hn p h hs hε hb hM u q hq hu hl.1 hlU hx
    change HasDerivAt f _ l at H
    exact (H.log (htime l hl).1.ne').differentiableAt
  have hearlier (l : ℝ) (hl : l ∈ Ioc 0 t) : f l ≤ scaleCeiling s l/(2^52 : ℝ) := by
    have hslope := scale_power_upper (v := f) (a := -48) hl.1 hl.2 (fun r hr => by
      have hr' : r ∈ Ioc 0 t := ⟨hl.1.trans_le hr.1,hr.2⟩
      exact ⟨(htime r hr').1,hDiff r hr',(htime r hr').2.1.1⟩)
    have hsm := mul_le_mul_of_nonneg_right hsmall
      (Real.rpow_nonneg (div_nonneg hl.1.le ht.le) (-48 : ℝ))
    apply hslope.trans (hsm.trans_eq ?_)
    rw [Real.rpow_neg (div_nonneg hl.1.le ht.le),
      show (48 : ℝ) = (48 : ℕ) from rfl,Real.rpow_natCast]
    unfold scaleCeiling
    field_simp [ht.ne',hl.1.ne']
  refine ⟨hearlier,?_⟩
  exact scale_primitive_comparison ht (v := f) fun l hl =>
    ⟨(htime l hl).1,hDiff l hl,((htime l hl).2.2 (hearlier l hl)).1,(htime l hl).2.1.2⟩

end YauGap.Moving
