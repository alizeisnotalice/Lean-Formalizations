module

public import Gap.Endpoint.ScaledGlobalMajorant
public import Gap.Endpoint.CommonRetainedBaseComponent
public import Gap.Recovery.Section10.ActualPhasePsiHeat

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry Limit
open scoped NNReal ENNReal Topology ContDiff

/-- Exact P:17 enlarged ψ heat estimate on the retained physical rows.
The constant is fixed by the base order, majorant cutoff and common
coefficient, before dimensions and row amplitudes. The fourth
coordinate is the original global majorant divided by M_i. -/
theorem exists_retained_recovery_psi_positive_heat (L : NNReal) (j : ℕ) (hj : 2 ≤ j)
    (c : ℕ → ℝ) (hc : ∀ j, 0 < c j) {K : ℝ} (hK : 0 < K) :
    ∃ C ≥ 0, ∀ {n : ℕ} (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
      (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A) {s : ℝ} (hs : 0 < s)
      {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a)
      (g b : SmoothSphereTests n)
      (hfg : weightedH2X p pair.1.continuous s (smoothGraphMap n ⟨a,ha⟩) =
        weightedH2Value p (smoothGraphMap n g))
      (hgb : weightedH2X p pair.1.continuous s (smoothGraphMap n g) =
        weightedH2Value p (smoothGraphMap n b))
      (O : CommonOrderObstacleFamily hn p pair hs ha L)
      {J i : ℕ} (hJ : j ≤ J) (hi : i < O.N j)
      (hq : ∃ z ∈ commonOrderIndices J i O.N, weightedH2Value p (O.source z).q ≠ 0)
      (hPositive : 0 < weighted ρ (O.retainedMarker j i
        (weightedH2Value p (actualAmplitudeMajorant hn p pair hs (smoothGraphMap n ⟨a,ha⟩)
          (smoothGraphMap n g) (smoothGraphMap n b))) K))
      {T t : ℝ}
      (B : Transport.Range ((O.physicalSources J i c hc hq).pruneZero) (1/256) 64 T)
      (ht : t ∈ Ioc 0 T),
      let X := (O.physicalSources J i c hc hq).pruneZero
      let M := weightedH2Value p (actualAmplitudeMajorant hn p pair hs (smoothGraphMap n ⟨a,ha⟩)
        (smoothGraphMap n g) (smoothGraphMap n b))
      let ctx := O.retainedContext j i M X t
      ∃ w : PhysicalCutoff n,
        (w.value =ᵐ[round n] fun y => (Recovery.phasePsiWindow K).value (ctx y)) ∧
        (∀ᵐ y ∂round n, w.value y ≠ 0 →
          y ∈ centralBand (1/256) 64 s X.scale t ∧ c j*(1/8-(coefficientOrderParameters L j).θ)^4 ≤ X.weight y) ∧
        ∀ x, ‖x‖ = Real.sqrt n →
          positiveHeatPrimitive n t w.derivativeSource x ≤ ENNReal.ofReal C := by
  let P := coefficientOrderParameters L j
  let R := max 1 (baseMaskPointwiseBound j)
  have hj₀ : 0 < j := zero_lt_two.trans_le hj
  have hb : P.θ < 1/16 := by
    apply P.θ_le.trans_lt
    apply (div_lt_iff₀ (by positivity)).mpr
    have hJ : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
    linarith only [hJ]
  obtain ⟨cost,hHeat⟩ := literal_scaled_recovery_psi_positive_heat P.θ_pos.le hb (le_max_left _ _) hK
  let C := max 0 (cost (baseMaskPointwiseBound j) P.ε (c j))
  refine ⟨C,le_max_left _ _,?_⟩
  intro n hn ρ A p pair s hs a ha g b hfg hgb O J i hJ hi hq hPositive T t B ht X M ctx
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  let z := (j,i,true)
  let Q := O.source z
  have hJ' : j ∈ Finset.Icc 2 J := Finset.mem_Icc.mpr ⟨hj,hJ⟩
  have hComp := O.retained_positive_component hJ' hi M K hPositive c hc hq
  have hI : z ∈ X.indices := hComp.1
  have hε : (X.component z).ε ≤ 1 := by
    change Q.ε ≤ 1
    rw [(O.source_shape z).1]
    exact P.ε_le
  have hB : (X.component z).b = P.θ := (O.source_shape z).2.1
  have hR : (X.component z).M ≤ R := by
    change Q.M ≤ R
    rw [(O.source_shape z).2.2]
    exact le_max_right _ _
  have hXB : ∀ᵐ y ∂weighted ρ, |weightedH2X p pair.1.continuous s (X.component z).q y| ≤ (X.component z).M :=
    O.source_X_bound hj₀ hi true
  let a₀ : SmoothSphereTests n := ⟨a,ha⟩
  let m₀ := actualAmplitudeMajorant hn p pair hs (smoothGraphMap n a₀) (smoothGraphMap n g) (smoothGraphMap n b)
  let m := (amplitudeLevel i)⁻¹ • m₀
  let f : SmoothSphereTests n := ⟨(amplitudeLevel i)⁻¹ • a,(ha.const_smul (amplitudeLevel i)⁻¹)⟩
  let g' : SmoothSphereTests n := ⟨(amplitudeLevel i)⁻¹ • g.val,(SmoothSphereTests.smooth g).const_smul (amplitudeLevel i)⁻¹⟩
  obtain ⟨hM₀,hMX,hMA,hEq,hMW,hMR⟩ := scaled_global_majorant_inputs hn p pair hs
    (inv_pos.mpr (amplitudeLevel_pos i)) a₀ g b hfg hgb
  obtain ⟨w,hw,hSupport,hCost⟩ := hHeat X hI hε hB hR hXB B ht f g' m hM₀ hMX hMA hEq
  refine ⟨w,?_,hSupport,?_⟩
  · let F₀ := (weightedGraphShift hn p pair.1.continuous (mul_pos (half_pos Q.ε_pos) hs)).symm
      (resolvedClippedInput p (2*Q.b) Q.u)
    have hU : Q.u = O.up j i := (O.source_signed hj₀ hi).2.2.1
    have hQε : Q.ε = P.ε := (O.source_shape z).1
    have hQb : Q.b = P.θ := (O.source_shape z).2.1
    have hF : weightedH2Value p F₀ = positiveObstacleMarker hn p pair hs P.ε_pos P.θ (O.up j i) := by
      unfold F₀
      simp only [hQε,hQb,hU,positiveObstacleMarker,resolvedClippedInput,obstacleValueResolvent_eq_physical]
      rfl
    have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
    have hFR : roundH2Value F₀ =ᵐ[round n]
      positiveObstacleMarker hn p pair hs P.ε_pos P.θ (O.up j i) :=
      hAC.ae_le ((p.volumeToWeighted_ae (roundH2Value F₀)).symm.trans (hF ▸ EventuallyEq.rfl))
    have hUR : roundH2Value Q.u =ᵐ[round n] weightedH2Value p (O.up j i) := by
      rw [hU]
      exact EventuallyEq.symm (hAC.ae_le (p.volumeToWeighted_ae (roundH2Value (O.up j i))))
    have hmR : roundH2Value m =ᵐ[round n] fun y => M y/amplitudeLevel i := by
      filter_upwards [hAC.ae_le hMW,hAC.ae_le (p.volumeToWeighted_ae (roundH2Value m))] with y hy hz
      change weightedH2Value p m y = (amplitudeLevel i)⁻¹ * M y at hy
      change weightedH2Value p m y = roundH2Value m y at hz
      rw [← hz,hy,div_eq_mul_inv,mul_comm]
    filter_upwards [hw,hFR,hUR,hmR] with y hy hFy hUy hMy
    rw [hy]
    congr 1
    funext k
    fin_cases k
    · change (amplitudeLevel i)⁻¹*a y = a y/amplitudeLevel i
      rw [div_eq_mul_inv,mul_comm]
    · exact hFy
    · exact hUy
    · exact hMy
    · rfl
  · intro x hx
    have h := hCost x hx
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    change cost Q.M Q.ε (c j) ≤ C
    rw [(O.source_shape z).2.2,(O.source_shape z).1]
    exact le_max_right _ _

end YauGap.Endpoint
