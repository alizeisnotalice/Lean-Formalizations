module

public import Gap.Endpoint.PhysicalCoefficientStage
public import Gap.Endpoint.SelectedTailParameters

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection
open scoped ContDiff ENNReal Topology

/-- The fixed-order scalar response approximation on the original gradient
law. Each obstacle parameter is fixed before taking the limit over input
dimensions and stresses. -/
theorem selected_coefficient_approximation (I : ℕ → Input) {B : ℝ}
    (r : CommonTestResponses I B) (p : ∀ k, RoundDensityBounds (I k).ρ) (kmin : ℕ → ℕ)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {lo hi tol : ℝ} {L : NNReal} {D₀ : ℝ → W} {ζ : ℝ → ℝ}
    (hL : LipschitzWith L D₀) (hLo : 0 < lo) (hHi : 0 ≤ hi) (hTol : 0 < tol)
    (hSupport : ∀ x, D₀ x ≠ 0 → lo ≤ x ∧ x ≤ hi)
    (hζ₁ : ∀ y ≤ 1/4, ζ y = 1) (hζ₀ : ∀ y ≥ 1/2, ζ y = 0) :
    ∀ᶠ j : ℕ in atTop, ∃ hj : 0 < j, ∃ ε : ℝ, ∃ hε : 0 < ε, ε ≤ 1 ∧
      ∃ θ > 0, θ ≤ 1/(128*((j:ℝ)+1)) ∧ ∀ᶠ k in atTop,
        let h := (I k).pair
        let _ : IsProbabilityMeasure (weighted (I k).ρ) := h.2.2.1.1
        let hn : 0 < (I k).dim := by have := (I k).dim_ge; omega
        let hr := mul_pos (half_pos hε) (r.scale_pos k)
        let V := weightedH2Value (p k)
        let z := baseMaskGraph (r.smooth k).2.1 hj
        let q i := actualAmplitudeResponse hn (p k) h.1.continuous (r.scale_pos k) (z i)
          (retainedMaskLabel i)
        let ν := responseGradientLaw (I k).ρ (I k).A (r.s k) (r.a k)
        ∃ N : ℕ, kmin k ≤ N ∧ ∃ up un : ℕ → RoundDomain (I k).dim, ∃ S : Set (Amb (I k).dim),
          MeasurableSet S ∧ ν S ≤ ENNReal.ofReal tol ∧
          (∀ i < N, (∀ᵐ x ∂weighted (I k).ρ, 0 ≤ obstacleZ (p k) h (r.s k) ε (q i-up i) x) ∧
            (∀ᵐ x ∂weighted (I k).ρ, 0 ≤ obstacleZ (p k) h (r.s k) ε (-q i-un i) x)) ∧
          let G i := resolvedClippedInput (p k) (2*θ) (up i)-resolvedClippedInput (p k) (2*θ) (un i)
          let F i := weightedPhysicalResolvent hn (p k) h.1.continuous hr (G i)
          let H i := V (physicalTailMarker hn (p k) h hr (2*θ) (Finset.Ico ((j+1)/2) N) up un i)
          ∀ᵐ x ∂ν, x ∉ S → ∀ i < N,
            ‖D₀ (r.a k x/amplitudeLevel i)-ζ (H i x) • D₀ (F i x)‖ ≤ tol := by
  obtain ⟨C,hC,e,he,heLim,hClip⟩ := selected_smooth_gradient_clipping I r
  obtain ⟨K,hK⟩ := dyadicAmplitudeCutoff_lipschitz
  let E₀ := min (1/8:ℝ) (min (lo/4) (tol/(4*((L:ℝ)+1))))
  let η := min (1/40:ℝ) (min (1/(80*(hi+1))) (tol/(40*((L:ℝ)+1)*(hi+1))))
  have hE₀ : 0 < E₀ := by unfold E₀; positivity
  have hE₁ : E₀ ≤ 1/4 := (min_le_left _ _).trans (by norm_num)
  have hElo : E₀ ≤ lo/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hEt : E₀ ≤ tol/(4*((L:ℝ)+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hη : 0 < η := by unfold η; positivity
  have hη₁ : 5*η ≤ 1/4 := by linarith only [show η ≤ 1/40 from min_le_left _ _]
  have hSecond : (5*η)*(2*(hi+1)) ≤ 1/4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 80*(hi+1))).mp
      ((min_le_right (1/40:ℝ) _).trans (min_le_left (1/(80*(hi+1))) (tol/(40*((L:ℝ)+1)*(hi+1)))))
    nlinarith only [h]
  have hErrTol : (L:ℝ)*(2*(5*η)*(hi+1)+E₀) ≤ tol := by
    have hηt : η ≤ tol/(40*((L:ℝ)+1)*(hi+1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hp := (le_div_iff₀ (by positivity : 0 < 40*((L:ℝ)+1)*(hi+1))).mp hηt
    have hq := (le_div_iff₀ (by positivity : 0 < 4*((L:ℝ)+1))).mp hEt
    nlinarith only [hp,hq,hE₀.le,mul_nonneg hη.le (by linarith : 0 ≤ hi+1),hTol]
  let b := η*tol/(4*(C+1))
  let η₀ := b^2/8
  have hb : 0 < b := by unfold b; positivity
  have hη₀ : 0 < η₀ := by unfold η₀; positivity
  let C₀ := 373760*(5+5*(K:ℝ)^2/(Real.log 2)^2)
  have hTail :
      Tendsto (fun j : ℕ => (4*(1/2:ℝ)^j)*(C₀*(j:ℝ)*4)) atTop (𝓝 0) := by
    have h := dyadic_tail_linear_decay.const_mul (16*C₀)
    simp only [mul_zero] at h
    exact h.congr (fun _ => by ring)
  have hLittle : Tendsto (fun j : ℕ => (1+5*η)*(2:ℝ)^(-(j:ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)).const_mul (1+5*η)
    simp only [mul_zero] at h
    apply h.congr
    intro j
    change (1+5*η)*(1/2:ℝ)^j = (1+5*η)*(2:ℝ)^(-(j:ℝ))
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div,inv_pow]
  have hLarge : ∀ᶠ j : ℕ in atTop, hi ≤ (2:ℝ)^(j:ℝ) := by
    have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
    simpa only [Real.rpow_natCast] using ht.eventually_ge_atTop hi
  have hLate := selected_full_mask_error_eventually I r p hη₀
  filter_upwards [hLate,hTail.eventually_lt_const (by positivity : 0 < b^2/4),
    hLittle.eventually_lt_const (by linarith only [hLo,hElo] : 0 < lo-E₀),hLarge] with j hj' hTailj hSmallj hLargej
  obtain ⟨hj,hMask⟩ := hj'
  let Q := 1344 * (2*(4*(j : ℝ)+1+5*(K : ℝ)^2/(j*(Real.log 2)^2)))
  have hQ : 0 ≤ Q := by unfold Q; positivity
  let U := Q*4
  obtain ⟨ε,hε,hε₁,θ,hθ,hθ₁,hParam,hParam'⟩ := choose_coefficient_obstacle_parameters
    (mul_nonneg hQ (by norm_num : (0:ℝ) ≤ 4)) (baseMaskPointwiseBound_nonneg j) hE₀
    (by positivity : 0 < b^2/4) j
  refine ⟨hj,ε,hε,hε₁,θ,hθ,hθ₁,?_⟩
  have hDefectTol : 0 < tol/(4*(1+b/η)) := by positivity
  filter_upwards [selected_mask_input_form_eventually I r p,hMask,hClip,
    heLim.eventually_lt_const hDefectTol] with k hA hC8 hc hSmallE
  dsimp only
  let h := (I k).pair
  let hn : 0 < (I k).dim := by have := (I k).dim_ge; omega
  let _ := h.2.2.1.1
  have hU : Q*(graphClipNorm (p k) h (r.s k) (smoothGraphMap (I k).dim ⟨r.a k,(r.smooth k).2.1⟩))^2 ≤ U :=
    mul_le_mul_of_nonneg_left hA hQ
  obtain ⟨N,hN,hTop,up,un,_,hSigns,hGraph⟩ := actual_coefficient_graphs hn (p k) h
    (r.scale_pos k) hε hε₁ hθ.le hj (r.smooth k).2.1 hK hU hC8 (kmin k)
  obtain ⟨S,hS,hMass,hPoint⟩ := actual_coefficient_gradient_exception hn (p k) h
    (r.scale_pos k) hε hθ.le (r.smooth k).2.1 hj N hTop up un hSigns hL hLo hHi hSupport hη hη₁
    hE₀.le hE₁ hParam (by linarith only [hSmallj]) hSecond hLargej hζ₁ hζ₀ hC (he k) hc
  refine ⟨N,hN,up,un,S,hS,?_,fun i hi => ⟨(hSigns i hi).1,(hSigns i hi).2.1⟩,
    hPoint.mono fun x hx hSx i hi => (hx hSx i hi).trans hErrTol⟩
  have hCj : C₀*(j:ℝ) ≥ 0 := by unfold C₀; positivity
  have hTailK := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA hCj)
    (by positivity : 0 ≤ 4*(1/2:ℝ)^j)).trans hTailj.le
  have hGraph' := hGraph.trans (show _ ≤ b^2 by
    linarith only [hParam',hTailK,show η₀=b^2/8 by rfl,sq_nonneg b])
  have hSquare := Real.sqrt_le_sqrt hGraph'
  rw [Real.sqrt_sq hb.le] at hSquare
  have hb' := div_le_div_of_nonneg_right hSquare hη.le
  apply hMass.trans (ENNReal.ofReal_le_ofReal ?_)
  have hBE : e k*(1+b/η) ≤ tol/4 := by
    have hp := (le_div_iff₀ (by positivity : 0 < 4*(1+b/η))).mp hSmallE.le
    nlinarith only [hp]
  have hCtol : C*(b/η) ≤ tol/4 := by
    have hb₁ : b/η = tol/(4*(C+1)) := by unfold b; field_simp
    rw [hb₁,← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 4*(C+1))).mpr
    nlinarith only [hTol.le]
  exact (add_le_add (mul_le_mul_of_nonneg_left hb' hC)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb') (he k))).trans
      (by linarith only [hBE,hCtol,hTol.le])

end YauGap.Endpoint
