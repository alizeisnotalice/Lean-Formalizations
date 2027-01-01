module

public import Gap.Endpoint.PhysicalCoefficientStage
public import Gap.Endpoint.SelectedTailParameters

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection
open scoped ContDiff Topology

/-- Fixed positive obstacle parameters for all coefficients at an
order, chosen before the response dimensions and phases. -/
structure CoefficientOrderParameters (L : NNReal) (j : ℕ) where
  ε : ℝ
  θ : ℝ
  ε_pos : 0 < ε
  ε_le : ε ≤ 1
  θ_pos : 0 < θ
  θ_le : θ ≤ 1/(128*((j:ℝ)+1))
  shift_error : 2*θ+(ε/2)*baseMaskPointwiseBound j ≤ 1/((j:ℝ)+1)
  form_error : 34*Real.sqrt ε*
    ((1344*(2*(4*(j:ℝ)+1+5*(L:ℝ)^2/(j*(Real.log 2)^2))))*4) ≤ 1/((j:ℝ)+1)

def coefficientFormConstant (L : NNReal) : ℝ :=
  373760*(5+5*(L:ℝ)^2/(Real.log 2)^2)

def coefficientGraphError (L : NNReal) (j : ℕ) : ℝ :=
  2*((baseMaskErrorConstant L+1)/j)+1/((j:ℝ)+1)+
    (4*(1/2:ℝ)^j)*(coefficientFormConstant L*(j:ℝ)*4)

theorem coefficient_graph_error_nonnegative (L : NNReal) (j : ℕ) :
    0 ≤ coefficientGraphError L j := by
  unfold coefficientGraphError coefficientFormConstant baseMaskErrorConstant
  positivity

theorem coefficient_graph_error_tendsto (L : NNReal) :
    Tendsto (coefficientGraphError L) atTop (𝓝 0) := by
  have hN : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hN' : Tendsto (fun j : ℕ => (j:ℝ)⁻¹) atTop (𝓝 0) := hN.inv_tendsto_atTop
  have h₁ := hN'.const_mul (2*(baseMaskErrorConstant L+1))
  have h₂ := (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun j : ℕ => 1/((j:ℝ)+1)) atTop (𝓝 0))
  have h₃ := dyadic_tail_linear_decay.const_mul (16*coefficientFormConstant L)
  have h := h₁.add h₂ |>.add h₃
  simp only [mul_zero,add_zero] at h
  exact h.congr fun j => by unfold coefficientGraphError; rw [div_eq_mul_inv (baseMaskErrorConstant L+1)]; ring

noncomputable def coefficientOrderParameters (L : NNReal) (j : ℕ) : CoefficientOrderParameters L j := by
  apply Classical.choice
  have hU : 0 ≤ ((1344*(2*(4*(j:ℝ)+1+5*(L:ℝ)^2/(j*(Real.log 2)^2))))*4) := by positivity
  obtain ⟨ε,hε,hε₁,θ,hθ,hθ₁,hShift,hForm⟩ := choose_coefficient_obstacle_parameters
    hU (baseMaskPointwiseBound_nonneg j) (show 0 < 1/((j:ℝ)+1) by positivity)
    (show 0 < 1/((j:ℝ)+1) by positivity) j
  exact ⟨⟨ε,θ,hε,hε₁,hθ,hθ₁,hShift,hForm⟩⟩

/-- For the prescribed common sequence of obstacle parameters, the
true finite obstacle family has a four-column error bound going to
zero in the mask order. No scalar phase or frequency entered the choice. -/
theorem selected_coefficient_graphs_at_order (I : ℕ → Input) {B : ℝ}
    (r : CommonTestResponses I B) (p : ∀ k, RoundDensityBounds (I k).ρ)
    (Nmin : ℕ → ℕ) {L : NNReal} (hL : LipschitzWith L dyadicAmplitudeCutoff)
    {j : ℕ} (hj : 0 < j) :
    let P := coefficientOrderParameters L j
    ∀ᶠ k in atTop,
      let h := (I k).pair
      let _ : IsProbabilityMeasure (weighted (I k).ρ) := h.2.2.1.1
      let hn : 0 < (I k).dim := by have := (I k).dim_ge; omega
      let z := baseMaskGraph (r.smooth k).2.1 hj
      let q i := actualAmplitudeResponse hn (p k) h.1.continuous (r.scale_pos k) (z i)
        (retainedMaskLabel i)
      let hr := mul_pos (half_pos P.ε_pos) (r.scale_pos k)
      ∃ N : ℕ, Nmin k ≤ N ∧ (∀ᵐ x ∂weighted (I k).ρ, |r.a k x| < amplitudeLevel N) ∧
        ∃ up un : ℕ → RoundDomain (I k).dim,
          (∀ i < N, PairedObstacleEquations hn (p k) h (r.s k) P.ε (q i) (up i) (un i)) ∧
          (∀ i < N, (∀ᵐ x ∂weighted (I k).ρ, 0 ≤ obstacleZ (p k) h (r.s k) P.ε (q i-up i) x) ∧
            (∀ᵐ x ∂weighted (I k).ρ, 0 ≤ obstacleZ (p k) h (r.s k) P.ε (-q i-un i) x) ∧
            (∀ᵐ x ∂weighted (I k).ρ, |weightedH2X (p k) h.1.continuous (r.s k) (q i) x| ≤
              baseMaskPointwiseBound j)) ∧
          let H i := physicalTailMarker hn (p k) h hr (2*P.θ) (Finset.Ico ((j+1)/2) N) up un i
          (∑ i : Fin N × Fin 4, (graphClipNorm (p k) h (r.s k)
            (amplitudeErrorGraphs (amplitudeLevel i.1) (z i.1) (q i.1) (up i.1) (un i.1) (H i.1) i.2))^2)
            ≤ coefficientGraphError L j := by
  let P := coefficientOrderParameters L j
  let η := (baseMaskErrorConstant L+1)/j
  have hjR : 0 < (j:ℝ) := by exact_mod_cast hj
  have hη : baseMaskErrorConstant L/j < η := by
    apply div_lt_div_of_pos_right _ hjR
    linarith only
  filter_upwards [selected_full_mask_error_at_order I r p hj hL hη,
    selected_mask_input_form_eventually I r p] with k hMask hForm
  dsimp only
  let h := (I k).pair
  let hn : 0 < (I k).dim := by have := (I k).dim_ge; omega
  let _ := h.2.2.1.1
  let Q := 1344*(2*(4*(j:ℝ)+1+5*(L:ℝ)^2/(j*(Real.log 2)^2)))
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hU : Q*(graphClipNorm (p k) h (r.s k) (smoothGraphMap (I k).dim ⟨r.a k,(r.smooth k).2.1⟩))^2
      ≤ Q*4 := mul_le_mul_of_nonneg_left hForm hQ
  obtain ⟨N,hN,hTop,up,un,hEq,hSign,hGraph⟩ := actual_coefficient_graphs hn (p k) h (r.scale_pos k)
    P.ε_pos P.ε_le P.θ_pos.le hj (r.smooth k).2.1 hL hU hMask (Nmin k)
  refine ⟨N,hN,hTop,up,un,hEq,hSign,hGraph.trans ?_⟩
  apply add_le_add (add_le_add le_rfl P.form_error)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_left hForm (by positivity)

end YauGap.Endpoint
