module

public import Gap.Endpoint.CommonSelectedCoefficientExact
public import Gap.Endpoint.DyadicTimeMeasure

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry
open scoped NNReal ENNReal Topology ContDiff

section Local

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ}
  {a : Amb n → ℝ} {K : NNReal} {hs : 0 < s} {ha : ContDiff ℝ ∞ a}

theorem CommonOrderObstacleFamily.coefficientValue_measurable
    (O : CommonOrderObstacleFamily hn p pair hs ha K) (j i : ℕ) :
    Measurable (O.coefficientValue j i) := by
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  exact (Lp.stronglyMeasurable (weightedPhysicalResolvent hn p pair.1.continuous
    (mul_pos (half_pos (coefficientOrderParameters K j).ε_pos) hs)
    (resolvedClippedInput p (2*(coefficientOrderParameters K j).θ) (O.up j i)-
      resolvedClippedInput p (2*(coefficientOrderParameters K j).θ) (O.un j i)))).measurable

theorem CommonOrderObstacleFamily.coefficientTail_measurable
    (O : CommonOrderObstacleFamily hn p pair hs ha K) (j i : ℕ) :
    Measurable (O.coefficientTail j i) := by
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  exact (Lp.stronglyMeasurable (weightedH2Value p
    (physicalTailMarker hn p pair (mul_pos (half_pos (coefficientOrderParameters K j).ε_pos) hs)
      (2*(coefficientOrderParameters K j).θ) (Finset.Ico ((j+1)/2) (O.N j))
      (O.up j) (O.un j) i))).measurable

/-- Physical coefficient error on the actual time and label product.
The restriction is the unweighted common marker support, not an
amplitude-weighted measure. -/
def CommonOrderObstacleFamily.coefficientProductError
    (O : CommonOrderObstacleFamily hn p pair hs ha K) (j : ℕ)
    (D ζ : ℝ → ℝ) (S : Set (Amb n × (ℕ × ℝ))) : Amb n × (ℕ × ℝ) → ℝ :=
  S.indicator fun z => D (a z.1/amplitudeLevel z.2.1) -
    ζ (O.coefficientTail j z.2.1 z.1)*D (O.coefficientValue j z.2.1 z.1)

theorem CommonOrderObstacleFamily.coefficientProductError_measurable
    (O : CommonOrderObstacleFamily hn p pair hs ha K) (j : ℕ)
    {D ζ : ℝ → ℝ} (hD : Measurable D) (hζ : Measurable ζ)
    {S : Set (Amb n × (ℕ × ℝ))} (hS : MeasurableSet S) :
    Measurable (O.coefficientProductError j D ζ S) := by
  let F (q : Amb n × ℕ) := D (a q.1/amplitudeLevel q.2) -
    ζ (O.coefficientTail j q.2 q.1)*D (O.coefficientValue j q.2 q.1)
  have hF : Measurable F := by
    apply measurable_from_prod_countable_left
    intro i
    change Measurable (fun x : Amb n => D (a x/amplitudeLevel i) -
      ζ (O.coefficientTail j i x)*D (O.coefficientValue j i x))
    exact (hD.comp (ha.continuous.measurable.div_const (amplitudeLevel i))).sub
      ((hζ.comp (O.coefficientTail_measurable j i)).mul
        (hD.comp (O.coefficientValue_measurable j i)))
  exact (hF.comp (measurable_fst.prodMk measurable_snd.fst)).indicator hS

end Local

/-- Passing from (P:12)/(P:21) to the physical product error entering
the actual stress/volume pairing bound. -/
theorem common_coefficient_product_error_small (I : ℕ → Input) {B : ℝ}
    (r : CommonTestResponses I B) (p : ∀ k, RoundDensityBounds (I k).ρ) (K : NNReal)
    (Nmin : ℕ → ℕ)
    (O : ∀ k, CommonOrderObstacleFamily (n := (I k).dim)
      (by have := (I k).dim_ge; omega) (p k) (I k).pair (r.scale_pos k) (r.smooth k).2.1 K)
    (hO : ∀ k, ∀ j ∈ Finset.Icc 2 k, (O k).hasCoefficientBudget (Nmin k) j)
    (R : ℕ → Finset ℕ) (hR : ∀ k i, i ∈ R k → i < Nmin k)
    (T : ℕ → ℝ)
    (S : ∀ k, Set (Amb (I k).dim × (ℕ × ℝ))) (hS : ∀ k, MeasurableSet (S k))
    {lo hi E C : ℝ} {L : NNReal} {D ζ : ℝ → ℝ}
    (hL : LipschitzWith L D) (hLo : 0 < lo) (hHi : 0 ≤ hi) (hE : 0 < E) (hC : 0 ≤ C)
    (hSupport : ∀ x, D x ≠ 0 → lo ≤ x ∧ x ≤ hi)
    (hζm : Measurable ζ) (hζ : ∀ y, |ζ y| ≤ 1)
    (hζ₁ : ∀ y ≤ 1/4, ζ y = 1) (hζ₀ : ∀ y ≥ 1/2, ζ y = 0)
    (hOver : ∀ᶠ k in atTop, ∀ᵐ x ∂round (I k).dim,
      dyadicLogTime (R k) (T k) {t : ℕ × ℝ | (x,t) ∈ S k} ≤ ENNReal.ofReal C) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ k in atTop,
      (∫⁻ z, ENNReal.ofReal (((O k).coefficientProductError j D ζ (S k) z)^2)
        ∂(responseGradientLaw (I k).ρ (I k).A (r.s k) (r.a k)).prod
          (dyadicLogTime (R k) (T k))) ≤ ENNReal.ofReal E := by
  let weight (k i : ℕ) (t : ℝ) (x : Amb (I k).dim) :=
    (S k).indicator (fun _ => (1:ℝ≥0∞)) (x,i,t)
  have hW (k i : ℕ) : Measurable (Function.uncurry (weight k i)) :=
    (measurable_const.indicator (hS k)).comp
      (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
  have hOver' : ∀ᶠ k in atTop, ∀ᵐ x ∂responseGradientLaw (I k).ρ (I k).A (r.s k) (r.a k),
      ∑ i ∈ R k, ∫⁻ t, weight k i t x ∂logTime (T k) ≤ ENNReal.ofReal C := by
    filter_upwards [hOver] with k hk
    have hAC : responseGradientLaw (I k).ρ (I k).A (r.s k) (r.a k) ≪ round (I k).dim :=
      (responseGradientLaw_ac_weighted (p k) (r.s k)).trans (withDensity_absolutelyContinuous _ _)
    filter_upwards [hAC.ae_le hk] with x hx
    have hMx : MeasurableSet {t : ℕ × ℝ | (x,t) ∈ S k} :=
      (hS k).preimage (measurable_const.prodMk measurable_id)
    rw [dyadic_logTime_apply (R k) (T k) _ hMx] at hx
    apply le_trans (Finset.sum_le_sum fun i hi => ?_) hx
    have hMi : MeasurableSet {t : ℝ | (x,i,t) ∈ S k} :=
      (hS k).preimage (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    exact (lintegral_indicator_one hMi).le
  have hApprox := common_coefficient_bracket_same_orders I r p K Nmin O hO R hR
    (fun k => logTime (T k)) weight hL hLo hHi hE hC hSupport hζ hζ₁ hζ₀
    (fun k i _ => hW k i) hOver'
  refine hApprox.mono fun j hj => hj.mono fun k hk => ?_
  let ν := responseGradientLaw (I k).ρ (I k).A (r.s k) (r.a k)
  let _ := responseGradientLaw_isFinite (by have := (I k).dim_ge; omega)
    (I k).pair (r.scale_pos k).le (r.smooth k).2.1
  rw [lintegral_prod_dyadic_logTime ν (R k) (T k) _
    (((O k).coefficientProductError_measurable j hL.continuous.measurable hζm (hS k)).pow_const 2).ennreal_ofReal]
  refine (Finset.sum_le_sum (fun i hi => ?_)).trans hk
  apply lintegral_mono
  intro t
  apply lintegral_mono
  intro x
  by_cases h : (x,i,t) ∈ S k
  · simp only [CommonOrderObstacleFamily.coefficientProductError,weight,indicator_of_mem h,
      Pi.one_apply,one_mul,smul_eq_mul,Real.norm_eq_abs,sq_abs]
    exact le_rfl
  · simp only [CommonOrderObstacleFamily.coefficientProductError,weight,indicator_of_notMem h,
      Pi.zero_apply,zero_pow (by norm_num : (2:ℕ)≠0),ENNReal.ofReal_zero,zero_mul]
    exact le_rfl

end YauGap.Endpoint
