module

public import Gap.Recovery.RecoveryPotentialBracket

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint TensorProduct
open scoped ENNReal ContDiff Topology TensorProduct

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι]

/-- The clipped local field used at all fractions in the same interval.
The radius is fixed by the interval, rather than by an individual pair. -/
def RecoveryGradientList.clippedField (L : RecoveryGradientList n ι) (hn : 0 < n)
    (g β : ι → ℝ → Amb n → ℝ) (h : ℝ) (p : RecoveryGradientList.Sample n ι) :
    Amb n ⊗[ℝ] Amb n :=
  β p.1 p.2.1 p.2.2.2 • radialDetector (h^(-1/16 : ℝ))
    (L.scaledGradient p-L.potentialBivector hn g (fun t _ => t) p)

def RecoveryGradientList.clippedCancellation (L : RecoveryGradientList n ι) (hn : 0 < n)
    (g β : ι → ℝ → Amb n → ℝ) (h : ℝ) : ℝ :=
  ∫ p, ‖L.clippedField hn g β h p+L.potentialBivector hn g (fun t _ => t) p‖ ∂L.observationLaw h 2

/-- The actual ordered limit (M:36), on the same weighted heat pair law
as the gradient exception. The quantitative inputs are the (M:30)
gradient estimate, the cutoff estimate, and the first (M:33) budget. -/
theorem actual_clipped_cancellation_bracket_limit
    (n : ℕ → ℕ) (hn : ∀ k, 0 < n k) (ι : ℕ → Type*)
    [∀ k, MeasurableSpace (ι k)] [∀ k, Countable (ι k)] [∀ k, MeasurableSingletonClass (ι k)]
    (L : (k : ℕ) → RecoveryGradientList (n k) (ι k))
    (g β : (k : ℕ) → ι k → ℝ → Amb (n k) → ℝ)
    (hβ : ∀ k i, Measurable (Function.uncurry (β k i)))
    (hβ₁ : ∀ k h, h ∈ Ioo (0:ℝ) (1/8) →
      ∀ᵐ p ∂(L k).observationLaw h 2, 0 ≤ β k p.1 p.2.1 p.2.2.2 ∧ β k p.1 p.2.1 p.2.2.2 ≤ 1)
    {C M : ℝ} (hC : 0 < C) (hM : 0 ≤ M)
    (hMass : ∀ k, (L k).mass ≤ ENNReal.ofReal M)
    (hPotential : ∀ k h, h ∈ Ioo (0:ℝ) (1/8) →
      let z := (L k).potentialBivector (hn k) (g k) (fun t _ => t)
      let ν := (L k).observationLaw h 2
      MemLp z 2 ν ∧ (∫ p, ‖z p‖^2 ∂ν) ≤ C*h^(-1/50 : ℝ))
    (hCut : ∀ k h, h ∈ Ioo (0:ℝ) (1/8) →
      (L k).observationLaw h 2 {p | β k p.1 p.2.1 p.2.2.2 ≠ 1} ≤ ENNReal.ofReal (C*h^(49/100 : ℝ)))
    (hGrad : ∀ ε > 0, ∀ h ∈ Ioo (0:ℝ) (1/8),
      limsup (fun k => ∫⁻ r,(L k).gradient ε r ∂recoveryAverageLaw (2*h)) atTop ≤ ENNReal.ofReal (C*h^(49/200 : ℝ))) :
    Tendsto (fun h => limsup (fun k => (L k).clippedCancellation (hn k) (g k) (β k) h) atTop)
      (𝓝[>] 0) (𝓝 0) := by
  let P := fun h k => (L k).clippedCancellation (hn k) (g k) (β k) h
  let μ := fun k => (L k).mass.toReal
  have hμ (k : ℕ) : μ k ≤ M :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hMass k)).trans_eq (ENNReal.toReal_ofReal hM)
  have hA {h : ℝ} (hh : h ∈ Ioo (0:ℝ) (1/8)) :
      ∀ k, (L k).observationLaw h 2 univ = (L k).mass :=
    fun k => (L k).observationLaw_univ (hn k) hh.1 (by norm_num)
  have hPos (h : ℝ) (k : ℕ) : 0 ≤ P h k := integral_nonneg fun _ => norm_nonneg _
  let Bad := fun (k : ℕ) (ε : ℝ) =>
    {p : RecoveryGradientList.Sample (n k) (ι k) | β k p.1 p.2.1 p.2.2.2 ≠ 1} ∪
    {p | ε < Real.sqrt p.2.1*‖gradS ((L k).f p.1) p.2.2.2‖}
  let a := fun h ε k => ((L k).observationLaw h 2).real (Bad k ε)
  let V := fun h k => ∫ p,‖(L k).potentialBivector (hn k) (g k) (fun t _ => t) p‖^2 ∂(L k).observationLaw h 2
  have hB {h : ℝ} (hh : h ∈ Ioo (0:ℝ) (1/8)) (ε : ℝ) (k : ℕ) :
      (L k).observationLaw h 2 (Bad k ε) ≤ ENNReal.ofReal M :=
    (measure_mono (subset_univ _)).trans ((hA hh k).le.trans (hMass k))
  have ha {h : ℝ} (hh : h ∈ Ioo (0:ℝ) (1/8)) (ε : ℝ) (k : ℕ) : a h ε k ≤ M :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB hh ε k)).trans_eq (ENNReal.toReal_ofReal hM)
  have hV {h : ℝ} (hh : h ∈ Ioo (0:ℝ) (1/8)) (k : ℕ) : V h k ≤ C*h^(-1/50 : ℝ) :=
    (hPotential k h hh).2
  have hK {h : ℝ} (hh : h ∈ Ioo (0:ℝ) (1/8)) : 1 ≤ h^(-1/16 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh.1 (hh.2.le.trans (by norm_num)) (by norm_num)
  have hClip {h ε : ℝ} (hh : h ∈ Ioo (0:ℝ) (1/8)) (hε : ε ∈ Ioo (0:ℝ) (1/2)) (k : ℕ) :
      P h k ≤ ε*μ k + (10/h^(-1/16 : ℝ))*V h k +
        (2*h^(-1/16 : ℝ))*a h ε k + Real.sqrt (a h ε k)*Real.sqrt (V h k) := by
    have hMeas : Measurable (fun p : RecoveryGradientList.Sample (n k) (ι k) => β k p.1 p.2.1 p.2.2.2) :=
      measurable_from_prod_countable_right fun i => (hβ k i).comp (measurable_fst.prodMk measurable_snd.snd)
    have hFinite := (hMass k).trans_lt ENNReal.ofReal_lt_top
    exact (L k).observationLaw_clipped_cancellation (hn k) hh.1 (by norm_num) hFinite.ne
      hMeas (hβ₁ k h hh) (hPotential k h hh).1 (zero_lt_one.trans_le (hK hh)) hε.1.le
      (hε.2.le.trans (div_le_div_of_nonneg_right (hK hh) (by norm_num)))
  apply tendsto_limsup_clipped_cancellation (C := 2*C) hM P hPos
  · intro h hh
    let K := h^(-1/16 : ℝ)
    let Z := C*h^(-1/50 : ℝ)
    have hK₀ : 0 < K := zero_lt_one.trans_le (hK hh)
    have hε : (1/4:ℝ) ∈ Ioo 0 (1/2) := by norm_num
    refine isBoundedUnder_of_eventually_le (a := (1/4)*M+10/K*Z+2*K*M+Real.sqrt M*Real.sqrt Z)
      (Eventually.of_forall fun k => (hClip hh hε k).trans ?_)
    dsimp only [K,Z]
    gcongr <;> first | exact hμ k | exact ha hh (1/4) k | exact hV hh k
  · intro ε hε h hh
    let b := fun k => (L k).observationLaw h 2 (Bad k ε)
    let c := fun k => (L k).observationLaw h 2 {p | β k p.1 p.2.1 p.2.2.2 ≠ 1}
    let e := fun k => ∫⁻ r,(L k).gradient ε r ∂recoveryAverageLaw (2*h)
    let D := C*h^(49/200 : ℝ)
    have hD : 0 ≤ D := mul_nonneg hC.le (Real.rpow_nonneg hh.1.le _)
    have hc (k : ℕ) : c k ≤ ENNReal.ofReal D := (hCut k h hh).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh.1 (hh.2.le.trans (by norm_num)) (by norm_num)) hC.le))
    have hb : limsup b atTop ≤ ENNReal.ofReal (D+D) := by
      have hbE (k : ℕ) : b k ≤ ENNReal.ofReal D + e k := by
        have he := (L k).observationLaw_gradientTail_scaled (hn k) hh.1 (by norm_num : (0:ℝ) < 2) ε
        exact (measure_union_le _ _).trans (add_le_add (hc k) he.le)
      calc
        _ ≤ limsup (fun k => ENNReal.ofReal D + e k) atTop := limsup_le_limsup (Eventually.of_forall hbE)
        _ ≤ _ := by
          have hLe := ENNReal.limsup_add_le (fun _ : ℕ => ENNReal.ofReal D) e (f := atTop)
          rw [limsup_const] at hLe
          rw [ENNReal.ofReal_add hD hD]
          exact hLe.trans (add_le_add_right (hGrad ε hε.1 h hh) _)
    have hbR : limsup (a h ε) atTop ≤ (2*C)*h^(49/200 : ℝ) := by
      change limsup (fun k => (b k).toReal) atTop ≤ _
      rw [ENNReal.limsup_toReal_eq ENNReal.ofReal_ne_top (Eventually.of_forall (hB hh ε))]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (by
        rw [ENNReal.toReal_ofReal (add_nonneg hD hD)]
        dsimp [D]
        ring)
    have hVp : ∀ᶠ k in atTop, V h k ≤ (2*C)*h^(-1/50 : ℝ) := Eventually.of_forall fun k =>
      (hV hh k).trans (mul_le_mul_of_nonneg_right (by linarith only [hC.le]) (Real.rpow_nonneg hh.1.le _))
    exact limsup_clipped_cancellation_bound (by linarith only [hC] : 0 < 2*C) hε.1.le hh.1
      (P h) μ (a h ε) (V h) hμ hbR
      (isBoundedUnder_of_eventually_le (Eventually.of_forall (ha hh ε))) (fun _ => ENNReal.toReal_nonneg)
      hVp (hPos h) (hClip hh hε)

end YauGap.Recovery
