module

public import Gap.Recovery.AnnulusRootApproximation
public import Gap.Recovery.AnnulusWeakConvergence

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {n : ℕ}

theorem volumeHOne_square_bounded {e : Amb n → ℝ} {de : Amb n → Amb n}
    (h : VolumeHOne e de) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ᵐ x ∂round n, |e x| ≤ M) :
    VolumeHOne (fun x => e x^2) (fun x => (2*e x) • de x) := by
  have hE := volumeHOne_mul_bounded h h hM hM hb hb
  apply volumeHOne_congr_ae hE
  · exact ae_of_all _ fun x => by change e x*e x = e x^2; ring
  · exact ae_of_all _ fun x => by
      change e x • de x+e x • de x = (2*e x) • de x
      rw [← add_smul,two_mul]

/-- The weak gradient of the padded absolute value has energy at most
the original weak stress energy, including the zero set. -/
theorem shifted_weak_root_energy {ρ e : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (D : RoundDensityBounds ρ) {de : Amb n → Amb n}
    (he : MemLp e 2 (round n)) (hd : MemLp de 2 (round n)) {ε : ℝ} (hε : 0 < ε) :
    let d := fun x => (2*Real.sqrt (e x^2+ε))⁻¹ • ((2*e x) • de x)
    MemLp d 2 (round n) ∧
      (∫ x,⟪A x (d x),d x⟫_ℝ ∂weighted ρ) ≤
        ∫ x,⟪A x (de x),de x⟫_ℝ ∂weighted ρ := by
  intro d
  let α := fun x => e x/Real.sqrt (e x^2+ε)
  have hp (x : Amb n) : 0 < Real.sqrt (e x^2+ε) :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hε)
  have hα (x : Amb n) : |α x| ≤ 1 := by
    unfold α
    rw [abs_div,abs_of_pos (hp x),div_le_iff₀ (hp x),one_mul,← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    linarith
  have hEq (x : Amb n) : d x = α x • de x := by
    dsimp only [d,α]
    rw [smul_smul]
    congr 1
    field_simp [(hp x).ne']
  have hαc : Continuous (fun r : ℝ => r/Real.sqrt (r^2+ε)) :=
    continuous_id.div (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))
      (fun r => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg r) hε)).ne')
  have hαm : AEStronglyMeasurable α (round n) := hαc.comp_aestronglyMeasurable he.aestronglyMeasurable
  have hD₂ := memLp_round_bdd_smul hαm hd (ae_of_all _ hα)
  have hD : MemLp d 2 (round n) :=
    (memLp_congr_ae (ae_of_all _ hEq)).mpr hD₂
  refine ⟨hD,?_⟩
  let μ := weighted ρ
  have hDτ := hD.of_measure_le_smul ENNReal.ofReal_ne_top D.weighted_le
  have hdτ := hd.of_measure_le_smul ENNReal.ofReal_ne_top D.weighted_le
  have hAB : ∀ᵐ x ∂μ, ‖A x‖ ≤ 1 := h.2.2.1.2.2.2.1.mono
    fun _ hx => Smoothing.admissible_norm_le hx
  have hI {u : Amb n → Amb n} (hu : MemLp u 2 μ) :
      Integrable (fun x => ⟪A x (u x),u x⟫_ℝ) μ :=
    (abs_integral_boundedOperator_inner_le h.2.1.continuous.aestronglyMeasurable hAB hu hu).1
  apply integral_mono_ae (hI hDτ) (hI hdτ)
  filter_upwards [h.2.2.1.2.2.2.1] with x hx
  rw [hEq,map_smul,real_inner_smul_left,real_inner_smul_right]
  have hA : 0 ≤ ⟪A x (de x),de x⟫_ℝ := hx.2.2.1 _
  have hSq : (α x)^2 ≤ 1 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hα x) 2
    simpa only [sq_abs,one_pow] using hh
  have hh := mul_le_mul_of_nonneg_right hSq hA
  simpa only [pow_two,one_mul,mul_assoc] using hh

end YauGap.Recovery
