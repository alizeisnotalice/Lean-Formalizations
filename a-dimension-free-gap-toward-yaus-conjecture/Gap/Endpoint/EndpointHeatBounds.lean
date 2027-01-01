module

public import Gap.Endpoint.PhysicalActivationHeat
public import Gap.Endpoint.ActivationEnlargement

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Limit Transport
open scoped ContDiff ENNReal

/-- The three pointwise heat bounds of (P:19) for the literal common
activation, its physical resolvent residual, and the prescribed
enlargement. The cost function precedes the dimension and every
geometric, scale, and time parameter. -/
theorem endpoint_marker_heat_bounds {b R K : ℝ}
    (hb₀ : 0 ≤ b) (hb : b < 1/16) (hR : 1 ≤ R) (hK : 0 < K) :
    ∃ cost : ℝ → ℝ → ℝ → ℝ,
      (∀ M ε q, 0 ≤ cost M ε q) ∧
      ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
        {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
        (Q : CommonPhysicalSources hn p h s ι) {i : ι},
        i ∈ Q.indices → (Q.component i).ε ≤ 1 → (Q.component i).b = b → (Q.component i).M ≤ R →
        (∀ᵐ y ∂weighted ρ, |weightedH2X p h.1.continuous s (Q.component i).q y| ≤ (Q.component i).M) →
        ∀ {T t : ℝ}, (B : Transport.Range Q (1/8) 16 T) → t ∈ Ioc 0 T →
          ∀ (f g b₁ : SmoothSphereTests n),
          (weightedH2X p h.1.continuous s (smoothGraphMap n f) = weightedH2Value p (smoothGraphMap n g)) →
          (weightedH2X p h.1.continuous s (smoothGraphMap n g) = weightedH2Value p (smoothGraphMap n b₁)) →
          let O := Q.component i
          let _ : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
          let F₀ := (weightedGraphShift hn p h.1.continuous (mul_pos (half_pos O.ε_pos) B.hs)).symm
            (resolvedClippedInput p (2*O.b) O.u)
          let M := actualAmplitudeMajorant hn p h B.hs (smoothGraphMap n f) (smoothGraphMap n g) (smoothGraphMap n b₁)
          let z y := ![f.val y,roundH2Value F₀ y,roundH2Value O.u y,roundH2Value M y,Q.scale t y/s]
          let ψ y := activationEnlargement K (z y)
          let level := Q.c i*(5/16-b)^4
          let C := cost O.M O.ε (Q.c i)
          ∃ (w : PhysicalCutoff n) (W : Lp ℝ 2 (weighted ρ)),
            (w.value =ᵐ[round n] fun y => activationWeight K (z y)) ∧ (W =ᵐ[weighted ρ] w.value) ∧
            (∀ᵐ y ∂round n, w.value y ≠ 0 → ψ y = 1) ∧
            (∀ x, ‖x‖ = Real.sqrt n →
              positiveHeatPrimitive n t w.derivativeSource x ≤ ENNReal.ofReal C) ∧
            ∀ {δ : ℝ} (hδ : 0 < δ),
              let F := (weightedGraphShift hn p h.1.continuous (mul_pos hδ B.hs)).symm W
              let e := roundH2Value F-w.value
              let de := roundH2Gradient F-w.gradient
              (∀ᵐ y ∂round n, roundH2Value F y ∈ Icc 0 1) ∧
              ∀ x, ‖x‖ = Real.sqrt n →
                positiveHeatPrimitive n t (fun y => ρ y*(e y)^2/s) x ≤ ENNReal.ofReal (δ*(1/2+C)) ∧
                positiveHeatPrimitive n t (fun y => ‖de y‖^2) x ≤ ENNReal.ofReal (1/2+C) ∧
                ∀ {r : ℝ}, r ∈ Ioc 0 1 →
                  positiveHeatPrimitive n (r*t) (fun y => ρ y*(ψ y+(roundH2Value F y)^2)/s) x ≤
                    ENNReal.ofReal (2*((2/level)*massConstant 16*r^Comparison.gainExponent)+2*(δ*(1/2+C))) := by
  obtain ⟨cost₀,hActivation⟩ := literal_activation_positive_heat hb₀ hb hR hK
  let cost M ε q := max 0 (cost₀ M ε q)
  refine ⟨cost,fun _ _ _ => le_max_left _ _,?_⟩
  intro n ρ A hn p h s ι Q i hi hε hbO hOR hX T t B ht f g b₁ hfg hgb
  let O := Q.component i
  let _ : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let F₀ := (weightedGraphShift hn p h.1.continuous (mul_pos (half_pos O.ε_pos) B.hs)).symm
    (resolvedClippedInput p (2*O.b) O.u)
  let M := actualAmplitudeMajorant hn p h B.hs (smoothGraphMap n f) (smoothGraphMap n g) (smoothGraphMap n b₁)
  let z y : Fin 5 → ℝ := ![f.val y,roundH2Value F₀ y,roundH2Value O.u y,roundH2Value M y,Q.scale t y/s]
  let ψ y := activationEnlargement K (z y)
  let C := cost O.M O.ε (Q.c i)
  let level := Q.c i*(5/16-b)^4
  have hLevel : 0 < level := mul_pos (Q.positive i hi) (pow_pos (by linarith only [hb]) 4)
  have hC : 0 ≤ C := le_max_left _ _
  obtain ⟨w,hw,hSupp,hHeat⟩ := hActivation Q hi hε hbO hOR hX B ht f g b₁ hfg hgb
  have hAC := Measure.absolutelyContinuous_of_le_smul p.weighted_le
  have hwBτ : ∀ᵐ y ∂weighted ρ, w.value y ∈ Icc 0 1 := hAC.ae_le w.nonnegative_le_one
  have hW : MemLp w.value 2 (weighted ρ) := MemLp.of_bound w.measurable.aestronglyMeasurable 1 (hwBτ.mono
    fun y hy => by rw [Real.norm_of_nonneg hy.1]; exact hy.2)
  let W := hW.toLp _
  have hz : Measurable z := by
    apply Measurable.of_eval
    intro j
    fin_cases j
    · exact (SmoothSphereTests.smooth f).continuous.measurable
    · exact (Lp.stronglyMeasurable (roundH2Value F₀)).measurable
    · exact (Lp.stronglyMeasurable (roundH2Value O.u)).measurable
    · exact (Lp.stronglyMeasurable (roundH2Value M)).measurable
    · exact ((Q.scale_joint_measurable B.hs.le).comp (measurable_const.prodMk measurable_id)).div_const s
  have hψ : Measurable ψ := (activationEnlargement_smooth K).continuous.measurable.comp hz
  have hψB : ∀ᵐ y ∂round n, ψ y ∈ Icc 0 1 := Eventually.of_forall fun _ => activationEnlargement_between _ _
  have hSub : ∀ᵐ y ∂round n, ψ y ≠ 0 → y ∈ centralBand (1/8) 16 s Q.scale t ∧ level ≤ Q.weight y := by
    have hAC₂ := Measure.absolutelyContinuous_of_le_smul p.le_weighted
    have hO : weightedH2Value p O.u =ᵐ[round n] roundH2Value O.u :=
      hAC₂.ae_le (p.volumeToWeighted_ae _)
    filter_upwards [hO] with y hy hP
    obtain ⟨_,_,hU,_,hB⟩ := activationEnlargement_support hK hP
    change 3/8 < roundH2Value O.u y at hU
    change Q.scale t y/s ∈ Ioo (3/8) 6 at hB
    have hLo : (1/8:ℝ)*s ≤ Q.scale t y := (le_div_iff₀ B.hs).mp
      ((by norm_num : (1:ℝ)/8 ≤ 3/8).trans hB.1.le)
    have hHi : Q.scale t y ≤ 16*s := (div_le_iff₀ B.hs).mp (hB.2.le.trans (by norm_num))
    have ha : 0 ≤ (5/16:ℝ)-b := by linarith only [hb]
    have hu : O.b+((5/16:ℝ)-b) ≤ weightedH2Value p O.u y := by
      rw [hbO,hy]
      linarith only [hU]
    exact ⟨⟨hLo,hHi⟩,Q.weight_ge_component hi y ha hu⟩
  have hSupp' : ∀ᵐ y ∂round n, (w.value y ≠ 0 ∨ ψ y ≠ 0) →
      y ∈ centralBand (1/8) 16 s Q.scale t ∧ level ≤ Q.weight y :=
    (hSupp.and hSub).mono fun y hy hwy => hwy.elim hy.1 hy.2
  have hInside : ∀ᵐ y ∂round n, w.value y ≠ 0 → ψ y = 1 := by
    filter_upwards [hw] with y hy hwy
    exact activationEnlargement_one_of_activation_ne_zero hK (hy ▸ hwy)
  have hHeat' (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      positiveHeatPrimitive n t w.derivativeSource x ≤ ENNReal.ofReal C :=
    (hHeat x hx).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hLap (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      positiveHeatPrimitive n t (fun y => |w.laplacian y|) x ≤ ENNReal.ofReal C :=
    (positiveHeatPrimitive_mono_source hn hx w.weak.integrable.abs w.derivativeSource_integrable
      (Eventually.of_forall fun y => le_add_of_nonneg_right (sq_nonneg ‖w.gradient y‖))).trans (hHeat' x hx)
  refine ⟨w,W,hw,hW.coeFn_toLp,hInside,hHeat',?_⟩
  intro δ hδ
  have hRes (x : Amb n) (hx : ‖x‖ = Real.sqrt n) := actual_weak_second_marker_residual hn p h B.hs hδ ht.1
    hC W hW.coeFn_toLp w.weak w.nonnegative_le_one hx (hLap x hx)
  obtain ⟨x₀,hx₀⟩ : ∃ x : Amb n, ‖x‖ = Real.sqrt n :=
    ⟨(Real.sqrt n) • EuclideanSpace.single (0 : Fin (n+2)) (1:ℝ),by simp [norm_smul,Real.sqrt_nonneg]⟩
  refine ⟨(hRes x₀ hx₀).1,?_⟩
  intro x hx
  exact ⟨(hRes x hx).2.1,(hRes x hx).2.2,fun hr =>
    actual_weak_second_marker_fractional hn p h Q B ht hr hδ hC hLevel W hW.coeFn_toLp w.weak
      w.nonnegative_le_one hψ.aestronglyMeasurable hψB hSupp' hx (hLap x hx)⟩

end YauGap.Endpoint
