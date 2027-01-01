module

public import Gap.Endpoint.CommonRetainedBaseComponent

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry Components
open scoped NNReal ENNReal Topology ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ}
  {a : Amb n → ℝ} {L : NNReal} {hs : 0 < s} {ha : ContDiff ℝ ∞ a}

theorem activated_massSq_eq (ctx : Amb n → Fin 5 → ℝ)
    (hctx : Measurable ctx) (K : ℝ) :
    let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
    ENNReal.ofReal (massSq (weighted ρ) (fun x => activatedFactor K (ctx x))) =
      ∫⁻ x, ENNReal.ofReal (activatedFactor K (ctx x))^2 ∂weighted ρ := by
  intro
  let u x := activatedFactor K (ctx x)
  have hu : Measurable u := ((risingCutoff_smooth (1/3) (2/3)).continuous.comp
    (activationWeight_smooth K).continuous).measurable.comp hctx
  have hu₀ (x : Amb n) : 0 ≤ u x := risingCutoff_nonneg _ _ _
  have hu₁ (x : Amb n) : u x ≤ 1 := risingCutoff_le_one _ _ _
  have hI : Integrable (fun x => u x^2) (weighted ρ) := (integrable_const (1:ℝ)).mono'
    (hu.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (hu₀ x) (hu₁ x))
  change ENNReal.ofReal (∫ x, u x^2 ∂weighted ρ) = _
  rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun _ => sq_nonneg _))]
  exact lintegral_congr (fun x => ENNReal.ofReal_pow (hu₀ x) 2)

/-- The genuine P:29 volume part for the physical retained rows, including
either real component of the frequency phase. Its leading constant is
independent of the frequency and the full number of retained bands. -/
theorem CommonOrderObstacleFamily.retained_phase_volume
    (O : CommonOrderObstacleFamily hn p pair hs ha L) {j J : ℕ} (hj : j ∈ Finset.Icc 2 J)
    (I : Finset ℕ) (hN : ∀ i ∈ I, i < O.N j)
    (M : Lp ℝ 2 (weighted ρ)) {K T r : ℝ} (hK : 0 < K) (hr : r ∈ Ioc 0 1)
    (hMarker : ∀ i ∈ I, 0 < weighted ρ (O.retainedMarker j i M K))
    (c : ℕ → ℝ) (hc : ∀ j, 0 < c j)
    (hq : ∀ i ∈ I, ∃ z ∈ commonOrderIndices J i O.N, weightedH2Value p (O.source z).q ≠ 0)
    (S : ℕ → CommonPhysicalSources hn p pair s (ℕ × (ℕ × Bool)))
    (hS : ∀ i, ∀ hi : i ∈ I, S i = (O.physicalSources J i c hc (hq i hi)).pruneZero)
    (H : ∀ i ∈ I, Transport.Range (S i) (1/8) 16 T)
    (P : ℕ → Amb n → ℝ) (hP : ∀ i ∈ I, Measurable (P i)) (hPB : ∀ i x, |P i x| ≤ 1) :
    let ctx i := O.retainedContext j i M (S i)
    let g i t x := activatedFactor K (ctx i t x)*P i x
    ∃ U : ℕ → ℝ → RoundDomain n,
      (∀ i ∈ I, ∀ t, ∀ ht : t ∈ Ioc 0 T,
        ∃ h₂ : MemLp (ρ*g i t) 2 (round n),
          let L := h₂.toLp (ρ*g i t)
          roundH2Value (U i t) = s⁻¹ • roundHeatL2Primitive hn (mul_pos hr.1 ht.1).le L ∧
          roundH2D n (U i t) = s⁻¹ • (L-roundHeatL2At hn (r*t) L)) ∧
      (∑ i ∈ I, ENNReal.ofReal (amplitudeLevel i)^2 *
        (∫⁻ t, ENNReal.ofReal (s*‖roundH2Gradient (U i t)‖^2) ∂logTime T)) ≤
      ENNReal.ofReal (4*traceConstant 16*r^(49/100 : ℝ)*(c j*(1/4:ℝ)^4)⁻¹) *
        commonActivatedMass ρ I T K ctx := by
  intro ctx g
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  let idx (i : ℕ) := (j,i,true)
  let lev := c j*(1/4:ℝ)^4
  have hLev : 0 < lev := mul_pos (hc j) (by norm_num)
  have hC (i : ℕ) (hi : i ∈ I) :
      idx i ∈ (S i).indices ∧ ((S i).component (idx i)).b < 1/16 ∧
      lev ≤ (S i).c (idx i)*(5/16-((S i).component (idx i)).b)^4 ∧
      (∀ t x, ctx i t x 2 = weightedH2Value p ((S i).component (idx i)).u x) := by
    dsimp only [ctx,idx,lev]
    rw [hS i hi]
    exact O.retained_positive_component hj (hN i hi) M K (hMarker i hi) c hc (hq i hi)
  have hctx (i : ℕ) (t : ℝ) : Measurable (ctx i t) :=
    Measurable.of_uncurry_left (O.retainedContext_measurable j i M (S i))
  obtain ⟨U,hU,hBudget⟩ := actual_phase_family_volume I S hr hK hLev H idx
    (fun i hi => (hC i hi).1) (fun i hi => (hC i hi).2.1)
    (fun i hi => (hC i hi).2.2.1) ctx (fun i _ t => hctx i t)
    (fun i hi => (hC i hi).2.2.2) (fun _ _ _ _ => rfl) P hP hPB
    (fun i => ENNReal.ofReal (amplitudeLevel i)^2)
  refine ⟨U,hU,hBudget.trans_eq ?_⟩
  unfold commonActivatedMass
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  apply lintegral_congr
  intro t
  exact activated_massSq_eq (pair := pair) (ctx i t) (hctx i t) K

end YauGap.Endpoint
