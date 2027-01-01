module

public import Gap.Endpoint.SelectedBaseMarker
public import Gap.Endpoint.CoefficientFamilyDiagonal
public import Gap.Endpoint.SignedResponses

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter Geometry Moving Selection InnerProductSpace
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

/-- The fixed base order can use the exact same smoothing and threshold
as the full common family. Its majorant cutoff is fixed before inputs. -/
theorem selected_base_marker_for_common_order (I : ℕ → Input) {B : ℝ}
    (r : CommonTestResponses I B) (p : ∀ k, RoundDensityBounds (I k).ρ) {L : NNReal}
    (hL : LipschitzWith L dyadicAmplitudeCutoff) {j : ℕ} (hj : 12287 ≤ j)
    (hJ : baseMaskErrorConstant L / j < 1/98304) :
    let hj₀ : 0 < j := by omega
    let P := coefficientOrderParameters L j
    ∃ K₀ > 0, ∀ᶠ k in atTop,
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
        HasBaseMarker hn (p k) h (r.scale_pos k) P.ε_pos P.θ K₀ R sa M hj₀ := by
  intro hj₀ P
  obtain ⟨C,hC,hMaj⟩ := selected_clipping_majorant I r p
  let K₀ := 16*(C+1)
  have hK₀ : 0 < K₀ := by unfold K₀; positivity
  let U := (1344 * (2*(4*(j : ℝ)+1+5*(L : ℝ)^2/(j*(Real.log 2)^2)))) * 4
  have hJr : (12287:ℝ) ≤ j := by exact_mod_cast hj
  have hRec : 1/((j:ℝ)+1) ≤ 1/12288 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hJr])
  have hδ : 2*P.θ+(P.ε/2)*baseMaskPointwiseBound j ≤ 1/16 :=
    P.shift_error.trans (hRec.trans (by norm_num))
  have hSmall : 6528*Real.sqrt P.ε*U ≤ 1/64 := by
    have hForm : 34*Real.sqrt P.ε*U ≤ 1/((j:ℝ)+1) := P.form_error
    have h := mul_le_mul_of_nonneg_left (hForm.trans hRec) (by norm_num : (0:ℝ) ≤ 192)
    nlinarith only [h]
  refine ⟨K₀,hK₀,?_⟩
  filter_upwards [selected_full_mask_error_at_order I r p hj₀ hL hJ,hMaj,
    selected_mask_input_form_eventually I r p] with k hErr hM hForm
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
  have hMbound : ‖M‖^2 ≤ C^2 :=
    (graphClipNorm_controls_mass hn (p k) h (r.scale_pos k).le v).trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hM.1 2)
  have hTail : K₀⁻¹^2*‖M‖^2 ≤ 1/256 := by
    apply (mul_le_mul_of_nonneg_left hMbound (sq_nonneg _)).trans
    rw [← mul_pow,← div_eq_inv_mul]
    calc
      _ ≤ (1/16 : ℝ)^2 := by
        apply pow_le_pow_left₀ (div_nonneg hC hK₀.le)
        exact (div_le_iff₀ hK₀).mpr (by unfold K₀; linarith)
      _ = _ := by norm_num
  intro R hBand
  have hForm' := (baseMask_actual_weighted_budget hn (p k) h (r.scale_pos k) hj₀ hL sa R).trans
    (mul_le_mul_of_nonneg_left hForm (by positivity))
  have hErr' := (add_le_add
    (Finset.sum_le_sum fun i _ => graphClipNorm_controls_mass hn (p k) h (r.scale_pos k).le _)
    le_rfl).trans (hErr R)
  apply actual_base_marker hn (p k) h (r.scale_pos k) P.ε_pos P.ε_le P.θ_pos.le hK₀ hj₀ sa R M
    hδ hSmall hBand hForm'
  exact (add_le_add (mul_le_mul_of_nonneg_left hErr' (by norm_num : (0:ℝ) ≤ 384)) hTail).trans
    (by norm_num)

end YauGap.Endpoint
