module

public import Gap.Endpoint.ActualBaseMarker
public import Gap.Endpoint.SelectedMaskError
public import Gap.Angular.SelectedMajorant

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter Geometry Moving Selection InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

/-- In (10.4), the base mask order, the obstacle smoothing, the positive
threshold, and the cutoff on the majorant are fixed before the input
limit. The conclusion accepts every late retained dyadic sublist. -/
theorem selected_base_marker (I : ℕ → Input) {B : ℝ}
    (r : CommonTestResponses I B) (p : ∀ k, RoundDensityBounds (I k).ρ) :
    ∃ j : ℕ, ∃ hj : 0 < j, ∃ ε : ℝ, ∃ hε : 0 < ε, ε ≤ 1 ∧
      ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/128 ∧ θ ≤ 1/j ∧ ∃ K₀ > 0,
        ∀ᶠ k in atTop,
          let h := (I k).pair
          let hn : 0 < (I k).dim := by have := (I k).dim_ge; omega
          let sa := (r.smooth k).2.1
          let sb := (r.smooth k).2.2.1
          let sc := (r.smooth k).2.2.2
          let a := smoothRoundH2 (round (I k).dim) (round_support (I k).dim) (r.a k) sa
          let b := smoothRoundH2 (round (I k).dim) (round_support (I k).dim) (r.b k) sb
          let c := smoothRoundH2 (round (I k).dim) (round_support (I k).dim) (r.c₂ k) sc
          let M := weightedH2Value (p k) (actualAmplitudeMajorant hn (p k) h (r.scale_pos k) a b c)
          ∀ R : Finset ℕ,
            ((1/16 : ℝ≥0∞) ≤ ∑ i ∈ R, ENNReal.ofReal (amplitudeLevel i)^2*
              (weighted (I k).ρ) {x | r.a k x ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i)}) →
            HasBaseMarker hn (p k) h (r.scale_pos k) hε θ K₀ R sa M hj := by
  let η := (1/98304 : ℝ)
  obtain ⟨j,hj,hError⟩ := selected_baseMask_error_eventually I r p (show 0 < η by norm_num [η])
  obtain ⟨L,hL⟩ := dyadicAmplitudeCutoff_lipschitz
  obtain ⟨C,hC,hMaj⟩ := selected_clipping_majorant I r p
  let K₀ := 16*(C+1)
  have hK₀ : 0 < K₀ := by unfold K₀; positivity
  let U := (1344 * (2*(4*(j : ℝ)+1+5*(L : ℝ)^2/(j*(Real.log 2)^2)))) * 4
  have hU : 0 ≤ U := by unfold U; positivity
  obtain ⟨ε,hε,hε₁,hδ,hSmall⟩ := exists_base_marker_parameter (baseMaskPointwiseBound_nonneg j) hU
  let θ := min (1/128:ℝ) (1/j)
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ₁ : θ ≤ 1/128 := min_le_left _ _
  have hθ₂ : θ ≤ 1/j := min_le_right _ _
  have hδ' : 2*θ+(ε/2)*baseMaskPointwiseBound j ≤ 1/16 := by linarith only [hδ,hθ₁]
  refine ⟨j,hj,ε,hε,hε₁,θ,hθ,hθ₁,hθ₂,K₀,hK₀,?_⟩
  have hDef := (selected_response_defects_tendsto I r).2.1.eventually_lt_const
    (by norm_num : (0:ℝ) < 1/4)
  have hGrad := (selected_central_gradient_tendsto I r).eventually_lt_const
    (by norm_num : (1:ℝ) < 2)
  filter_upwards [hError,hMaj,hDef,hGrad] with k hErr hM hD hG
  dsimp only
  let h := (I k).pair
  let hn : 0 < (I k).dim := by have := (I k).dim_ge; omega
  let _ := h.2.2.1.1
  let sa := (r.smooth k).2.1
  let a := smoothRoundH2 (round (I k).dim) (round_support (I k).dim) (r.a k) sa
  let b := smoothRoundH2 (round (I k).dim) (round_support (I k).dim) (r.b k) (r.smooth k).2.2.1
  let c := smoothRoundH2 (round (I k).dim) (round_support (I k).dim) (r.c₂ k) (r.smooth k).2.2.2
  let v := actualAmplitudeMajorant hn (p k) h (r.scale_pos k) a b c
  let M := weightedH2Value (p k) v
  let s := r.s k
  let τ := weighted (I k).ρ
  have hVar : variance τ (r.a k) = 1 := by
    rw [h.2.2.1.variance_eq sa.continuous,(r.centered k).2.1,r.unit_mass k]
    norm_num
  have hEn : energy τ (I k).A (r.a k) ≤ 3/4 := by
    unfold defectFormValue at hD
    change energy τ (I k).A (r.a k)-(1/2)*variance τ (r.a k) < 1/4 at hD
    rw [hVar] at hD
    linarith only [hD]
  have hNormA : (graphClipNorm (p k) h s a)^2 ≤ 4 := by
    rw [graphClipNorm_smooth hn (p k) h s sa]
    unfold smoothFormNorm
    have hG₀ : 0 ≤ roundGradSq (I k).dim (r.a k) := integral_nonneg fun _ => sq_nonneg _
    rw [Real.sq_sqrt (add_nonneg (add_nonneg (massSq_nonneg _ _) (h.2.2.1.energy_nonneg _))
      (mul_nonneg (r.scale_pos k).le hG₀))]
    have hG' : s*roundGradSq (I k).dim (r.a k) < 2 := hG
    change massSq τ (r.a k)+energy τ (I k).A (r.a k)+s*roundGradSq (I k).dim (r.a k) ≤ 4
    rw [r.unit_mass k]
    linarith only [hEn,hG']
  have hMbound : ‖M‖^2 ≤ C^2 :=
    (graphClipNorm_controls_mass hn (p k) h (r.scale_pos k).le v).trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hM.1 2)
  have hTail : K₀⁻¹^2*‖M‖^2 ≤ 1/256 := by
    have hI : 0 ≤ K₀⁻¹^2 := sq_nonneg _
    apply (mul_le_mul_of_nonneg_left hMbound hI).trans
    rw [← mul_pow,← div_eq_inv_mul]
    calc
      _ ≤ (1/16 : ℝ)^2 := by
        apply pow_le_pow_left₀ (div_nonneg hC hK₀.le)
        exact (div_le_iff₀ hK₀).mpr (by unfold K₀; linarith)
      _ = _ := by norm_num
  intro R hBand
  have hForm := baseMask_actual_weighted_budget hn (p k) h (r.scale_pos k) hj hL sa R
  have hU' := hForm.trans (mul_le_mul_of_nonneg_left hNormA (by positivity))
  have hErr' := hErr R
  apply actual_base_marker hn (p k) h (r.scale_pos k) hε hε₁ hθ.le hK₀ hj sa R M
    hδ' hSmall hBand hU'
  exact (add_le_add (mul_le_mul_of_nonneg_left hErr' (by norm_num : (0:ℝ) ≤ 384)) hTail).trans
    (by norm_num [η])

end YauGap.Endpoint
