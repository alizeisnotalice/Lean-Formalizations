module

public import Gap.Endpoint.ScaledMajorantActivation
public import Gap.Recovery.Section10.ActualPhasePsiBaseHeat
public import Gap.Recovery.ActualPhaseMarkerRoot
public import Gap.Recovery.PhysicalRecoveryNested

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Transport Limit
open scoped ContDiff ENNReal

/-- The literal five-factor activation admits its positive heat bound
for the physically scaled global majorant. Its harmless constant part
is not changed from the actual rank-one amplitude normalization. -/
theorem literal_scaled_recovery_psi_positive_heat {b R K : ℝ}
    (hb₀ : 0 ≤ b) (hb : b < 1/16) (hR : 1 ≤ R) (hK : 0 < K) :
    ∃ cost : ℝ → ℝ → ℝ → ℝ,
      ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
      {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (Q : CommonPhysicalSources hn p h s ι) {i : ι},
        i ∈ Q.indices → (Q.component i).ε ≤ 1 → (Q.component i).b = b → (Q.component i).M ≤ R →
        (∀ᵐ y ∂weighted ρ, |weightedH2X p h.1.continuous s (Q.component i).q y| ≤ (Q.component i).M) →
        ∀ {T t : ℝ}, (B : Transport.Range Q (1/256) 64 T) → t ∈ Ioc 0 T →
          ∀ (f g : SmoothSphereTests n) (M : RoundDomain n),
          (∀ᵐ y ∂weighted ρ, 0 ≤ weightedH2Value p M y) →
          (∀ᵐ y ∂weighted ρ, -(weightedH2Value p M y) ≤ weightedH2X p h.1.continuous s M y) →
          (∀ᵐ y ∂round n, |f.val y|+|g.val y| ≤ roundH2Value M y) →
          (∀ᵐ y ∂round n, s*lapS f.val y = -(ρ y*g.val y)) →
          let O := Q.component i
          let _ : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
          let F := (weightedGraphShift hn p h.1.continuous (mul_pos (half_pos O.ε_pos) B.hs)).symm
            (resolvedClippedInput p (2*O.b) O.u)
          ∃ w : PhysicalCutoff n,
            (w.value =ᵐ[round n] fun y => (Recovery.phasePsiWindow K).value
              ![f.val y,roundH2Value F y,roundH2Value O.u y,roundH2Value M y,Q.scale t y/s]) ∧
            (∀ᵐ y ∂round n, w.value y ≠ 0 → y ∈ centralBand (1/256) 64 s Q.scale t ∧
              Q.c i*(1/8-b)^4 ≤ Q.weight y) ∧
            ∀ x, ‖x‖ = Real.sqrt n →
              positiveHeatPrimitive n t w.derivativeSource x ≤ ENNReal.ofReal (cost O.M O.ε (Q.c i)) := by
  let α := activationPlateau (-2) (-1) (2*K) (3*K)
  let β := activationPlateau (-2) (-1) (3*K) (4*K)
  let φ := activationPlateau (1/2) (3/4) (9/4) 3
  have hαS : ContDiff ℝ ∞ α := activationPlateau_smooth ..
  have hβS : ContDiff ℝ ∞ β := activationPlateau_smooth ..
  have hφS : ContDiff ℝ ∞ φ := activationPlateau_smooth ..
  have hαC : HasCompactSupport α := activationPlateau_compact (by norm_num) (by linarith only [hK])
  have hβC : HasCompactSupport β := activationPlateau_compact (by norm_num) (by linarith only [hK])
  have hφC : HasCompactSupport φ := activationPlateau_compact (by norm_num) (by norm_num)
  have hαB (y : ℝ) : α y ∈ Icc 0 1 := activationPlateau_between ..
  have hβB (y : ℝ) : β y ∈ Icc 0 1 := activationPlateau_between ..
  have hφB (y : ℝ) : φ y ∈ Icc 0 1 := activationPlateau_between ..
  have hα₀ : ∀ y ≥ 4*(2*K), α y = 0 := fun y hy =>
    activationPlateau_zero_right (by linarith only [hK]) (by linarith only [hy,hK])
  have hβ₀ : ∀ y ≥ 4*(2*K), β y = 0 := fun y hy =>
    activationPlateau_zero_right (by linarith only [hK]) (by linarith only [hy,hK])
  have hβ₁ : ∀ y ≥ 0, α y ≠ 0 → β y = 1 := fun y h₀ hy => by
    have hB := activationPlateau_support (by norm_num : (-2:ℝ) < -1) (by linarith only [hK] : 2*K < 3*K) hy
    exact activationPlateau_one (by norm_num) (by linarith only [hK]) ⟨by linarith only [h₀], hB.2.le⟩
  obtain ⟨d₀,d₁,d₂,hBase⟩ := exists_explicit_nested_recovery_psi hb₀ hb hR
  obtain ⟨C₁,_,C₂,_,D,_,hFinal⟩ := positive_graph_five_factor_heat (by positivity : 0 < 2*K) (hαS.of_le (by simp)) hαC hαB hα₀ (hβS.of_le (by simp)) hβC hβB hβ₀ hβ₁
    hφS hφC hφB
  let G := 2*(4*(2*K)+3)
  let A (level q : ℝ) := ((6*(2*K))^4)^2+(16*(6*(2*K))^8/level)*massConstant 64+((6*(2*K))^4)^2*(14*q)
  let cost M ε q :=
    let level := q*(1/8-b)^4
    let B₀ := 3*(d₀ M ε q+C₁*A level (d₁ M ε q))
    let B₁ := 3*(d₁ M ε q+C₂*A level (d₂ M ε q))
    3*(B₀+D*((4*(2*K)/level)*massConstant 64+G^2+(4*G*(4*(2*K))/level)*massConstant 64+G^2*(14*B₁)))
  refine ⟨cost,?_⟩
  intro n ρ A hn p h s ι Q i hi hε hbO hOR hX T t B ht f g M hM₀ hMX hMA hEq
  let O := Q.component i
  let _ : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let F := (weightedGraphShift hn p h.1.continuous (mul_pos (half_pos O.ε_pos) B.hs)).symm
    (resolvedClippedInput p (2*O.b) O.u)
  have hLevel : 0 < Q.c i*(1/8-b)^4 := mul_pos (Q.positive i hi) (pow_pos (by linarith only [hb]) 4)
  obtain ⟨W,h₀,h₁,h₂,hW⟩ := hBase Q hi hε hbO hOR hX B ht
  obtain ⟨hSupp,hHeat⟩ := hFinal Q B ht hLevel W f g M hM₀ hMX hMA hEq
  let m := PhysicalCutoff.ofGraphProfile hn M (hαS.of_le (by simp)) hαC hαB
  let w := (W.w₀.mul hn m).mul hn (PhysicalCutoff.ofSmooth hn
    (hφS.comp (SmoothSphereTests.smooth f)) (fun y => hφB (f.val y)))
  refine ⟨w,?_,hSupp,?_⟩
  · have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
    have hOC : ∀ᵐ y ∂round n, roundH2Value O.u y ≤ R := by
      filter_upwards [hAC.ae_le (commonObstacle_weight_bounds O B.hs.le),
        hAC.ae_le (p.volumeToWeighted_ae (roundH2Value O.u))] with y hy hRep
      exact (hRep ▸ hy).trans hOR
    have hFC : ∀ᵐ y ∂round n, roundH2Value F y ≤ R :=
      ((actual_resolvent_bounded_laplacian hn p h B.hs (half_pos O.ε_pos) _
        (commonObstacle_resolved_input_bounds O B.hs.le)).2).mono fun y hy => hy.1.2.trans hOR
    filter_upwards [hOC,hFC,hMA] with y hyU hyF hyM
    have hMn : 0 ≤ roundH2Value M y := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hyM
    let v : Fin 5 → ℝ :=
      ![f.val y,roundH2Value F y,roundH2Value O.u y,roundH2Value M y,Q.scale t y/s]
    have hv₀ : v 0 = f.val y := rfl
    have hv₁ : v 1 = roundH2Value F y := rfl
    have hv₂ : v 2 = roundH2Value O.u y := rfl
    have hv₃ : v 3 = roundH2Value M y := rfl
    have hv₄ : v 4 = Q.scale t y/s := rfl
    change W.w₀.value y*α (roundH2Value M y)*φ (f.val y) = (Recovery.phasePsiWindow K).value v
    unfold Recovery.phasePsiWindow Recovery.RecoveryWindow.value
    rw [hv₀,hv₁,hv₂,hv₃,hv₄,hW]
    dsimp only [α,φ,activationPlateau]
    rw [risingCutoff_zero (by linarith only : R < R+1) hyU,
      risingCutoff_zero (by linarith only : R < R+1) hyF,
      risingCutoff_one (by norm_num : (-2:ℝ) < -1) (by linarith only [hMn])]
    ring
  · intro x hx
    simpa only [cost, h₀,h₁,h₂] using hHeat x hx


end YauGap.Endpoint
