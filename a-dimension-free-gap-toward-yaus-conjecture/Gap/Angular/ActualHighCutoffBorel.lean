module

public import Gap.Angular.ActualSingleCurlTrajectory
public import Gap.Moving.SharpHighCutoffApprox
public import Gap.Moving.CrossingJets
public import Gap.Core.Measure.Directional

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Endpoint

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Borel representatives of the retained high cutoff and its genuine
physical gradient on the positive joint time strip. -/
theorem actual_high_cutoff_borel (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ x ∂weighted ρ, |weightedH2Value p q x| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ x ∂weighted ρ, max
      (obstacleY p h ε u x - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) x)
      (obstacleZ p h s ε u x - obstacleZ p h s ε q x) = 0) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    ∃ H : ℝ → Amb n → ℝ, ∃ dH : ℝ → Amb n → Amb n,
      Measurable (Function.uncurry H) ∧ Measurable (Function.uncurry dH) ∧
      ∀ t ∈ Ioo 0 (ε^2/32), ∀ x, ‖x‖ = Real.sqrt n →
        H t x = 1-sharpHighMovingCutoff s t (v t) x ∧ dH t x = -gradS (sharpHighMovingCutoff s t (v t)) x := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let v₀ (t : ℝ) (x : Amb n) := if t ∈ Ioo 0 (ε^2/32) then v t x else 0
  let m (t : ℝ) := if 0 < t then s/t^18 else 1
  let φ (t r : ℝ) := sharpHighScalarCutoff (m t) r
  have hm : Measurable m := ((measurable_const (a := s)).div (measurable_id.pow_const 18)).ite
    measurableSet_Ioi measurable_const
  have hmp (t : ℝ) : 0 < m t := by
    unfold m
    split_ifs with ht
    · exact div_pos hs (pow_pos ht _)
    · exact zero_lt_one
  have hφ : Measurable (Function.uncurry φ) := by
    unfold φ Function.uncurry sharpHighScalarCutoff
    exact (((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).continuous.measurable.comp
      ((Real.measurable_log.comp (measurable_snd.div (hm.comp measurable_fst))).div_const _)).ite
        (measurableSet_Ioi.preimage measurable_snd) measurable_const)
  have hDer : Measurable (fun z : ℝ × ℝ ↦ deriv (φ z.1) z.2) := by
    have hf := measurable_parameter_derivative hφ measurable_fst measurable_snd (measurable_const (a := (1:ℝ)))
      (fun z ↦ (sharpHighScalarCutoff_smooth (hmp z.1)).differentiable (by simp) z.2)
    simpa only [fderiv_apply_one_eq_deriv] using hf
  have hv₀ : Measurable (Function.uncurry v₀) := actual_single_scale_strip_borel hn p h (b := b) hs hε hM u q hq hu
  let H (t : ℝ) (x : Amb n) := 1-φ t (v₀ t x)
  let D (t : ℝ) (x : Amb n) := -(deriv (φ t) (v₀ t x) • movingScaleSpaceJet v (t,x))
  have hH : Measurable (Function.uncurry H) := measurable_const.sub (hφ.comp (measurable_fst.prodMk hv₀))
  have hD : Measurable (Function.uncurry D) := ((hDer.comp (measurable_fst.prodMk hv₀)).smul
    (movingScaleSpaceJet_measurable v)).neg
  refine ⟨H,D,hH,hD,?_⟩
  intro t ht x hx
  have hvEq : v₀ t = v t := funext fun _ ↦ ite_eq_left ht
  have hmEq : m t = s/t^18 := ite_eq_left ht.1
  have he : φ t = sharpHighScalarCutoff (s/t^18) := by unfold φ; rw [hmEq]
  have hEq := (actual_movingScale_joint_jets hn p h (b := b) hs hε hM u q hq hu ht.1 ht.2 x).1
  have hvD := (actual_spatial_moving_scale hn p h hs hε hb hM u q hq hq₀ hu ht.1 ht.2.le hx).2.2.1
  have hR := round_gradient_chain hvD ((sharpHighScalarCutoff_smooth (div_pos hs (pow_pos ht.1 18))).differentiable (by simp))
  refine ⟨?_,?_⟩
  · unfold H sharpHighMovingCutoff
    rw [he,hvEq]
    rfl
  · change -(deriv (φ t) (v₀ t x) • movingScaleSpaceJet v (t,x)) = -gradS (sharpHighScalarCutoff (s/t^18) ∘ v t) x
    rw [he,hvEq,hEq,hR]

end YauGap.Geometry
