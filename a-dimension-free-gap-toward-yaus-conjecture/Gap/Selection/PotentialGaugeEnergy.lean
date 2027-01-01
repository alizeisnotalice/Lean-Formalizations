module

public import Gap.Selection.PotentialCappedLimit
public import Gap.Selection.PotentialGauge

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Recovery YauGap.Moving

theorem commonPotential_plateau_energy_tendsto (I : ℕ → Input) {C : ℝ} (hC : 0 ≤ C)
    (r : CommonTestResponses I C) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let v i := Real.sqrt (r.s i) • r.a i
    Tendsto (fun i => ∫ x, ‖gradS (plateauIdentity δ ∘ v i) x‖^2 ∂round (I i).dim) atTop (𝓝 0) := by
  let v i := Real.sqrt (r.s i) • r.a i
  let τ i := weighted (I i).ρ
  let a := r.a
  let b := r.b
  let w i := plateauIdentity δ ∘ v i
  let G i := plateauAverage δ ∘ v i
  let M i := ∫ x, squareCap 1 (v i x)*a i x^2 ∂τ i
  let H i := ∫ x, ‖gradS (w i) x‖^2 ∂round (I i).dim
  obtain ⟨B,hB,hD⟩ := plateauIdentity_deriv_bound
  let L := 4*B^2/δ^2
  have hL : 0 ≤ L := by unfold L; positivity
  have ha (i : ℕ) := (r.smooth i).2.1
  have hb (i : ℕ) := (r.smooth i).2.2.1
  have hv (i : ℕ) : ContDiff ℝ ∞ (v i) := (ha i).const_smul (Real.sqrt (r.s i))
  have hG (i : ℕ) : ContDiff ℝ ∞ (G i) := (plateauAverage_smooth hδ).comp (hv i)
  have hM : Tendsto M atTop (𝓝 0) := commonPotential_capped_integral_tendsto I hC r
  have hE : Tendsto (fun i => massSq (τ i) (a i-b i)) atTop (𝓝 0) :=
    commonPotential_mass_difference_tendsto I r
  have hBound (i : ℕ) : H i ≤ L*M i + L*Real.sqrt (massSq (τ i) (a i-b i)) := by
    have hn₀ : 0 < (I i).dim := Nat.lt_of_lt_of_le (by decide) (I i).dim_ge
    have hId : H i = ∫ x, G i x*a i x*b i x ∂τ i := by
      have hP := potential_primitive_green (plateauPrimitive_smooth δ)
        (fun x => (plateauPrimitive_hasDerivAt δ x).deriv) (plateauPrimitive_eq δ)
        hn₀ (I i).pair (r.scale_pos i) (ha i) (fun x hx => (r.chain i x hx).2.1)
      change _ = ∫ x, plateauAverage δ (v i x)*a i x*b i x ∂τ i
      rw [← hP]
      unfold H w
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change ‖gradS (plateauIdentity δ ∘ v i) x‖^2 = plateauEnergy δ (v i x)*‖gradS (v i) x‖^2
        rw [gradS_comp_real (plateauIdentity_smooth δ) (hv i),norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
        rfl
    have hs := (I i).pair.2.2.1
    have hS₁ : Integrable (fun x => G i x*a i x^2) (τ i) :=
      hs.integrable ((hG i).continuous.mul ((ha i).continuous.pow 2))
    have hS₂ : Integrable (fun x => G i x*a i x*(a i x-b i x)) (τ i) :=
      hs.integrable (((hG i).continuous.mul (ha i).continuous).mul ((ha i).continuous.sub (hb i).continuous))
    have hS₃ : Integrable (fun x => squareCap 1 (v i x)*a i x^2) (τ i) := by
      have hCap : Continuous (fun x => squareCap 1 (v i x)) := ((hv i).continuous.pow 2).min continuous_const
      exact hs.integrable (hCap.mul ((ha i).continuous.pow 2))
    have hB₁ : (∫ x, G i x*a i x^2 ∂τ i) ≤ L*M i := by
      refine (integral_mono hS₁ (hS₃.const_mul L) (fun x => ?_)).trans_eq (integral_const_mul _ _)
      change G i x*a i x^2 ≤ L*(squareCap 1 (v i x)*a i x^2)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (plateauAverage_bounds (hD δ hδ) hδ hδ₁ (v i x)).2 (sq_nonneg _)
    have hB₂ : |∫ x, G i x*a i x*(a i x-b i x) ∂τ i| ≤ L*Real.sqrt (massSq (τ i) (a i-b i)) := by
      apply potential_scalar_mass_error_le (I i).pair (ha i) (hb i) (hG i) hL
      · intro x _
        have hbnd := plateauAverage_bounds (hD δ hδ) hδ hδ₁ (v i x)
        rw [show G i x = plateauAverage δ (v i x) from rfl,abs_of_nonneg hbnd.1]
        exact hbnd.2.trans (mul_le_of_le_one_right hL
          ((min_le_right _ _).trans_eq (show (1:ℝ)^2 = 1 by norm_num)))
      · exact r.unit_mass i
    have hRw : H i = (∫ x, G i x*a i x^2 ∂τ i) - ∫ x, G i x*a i x*(a i x-b i x) ∂τ i := by
      rw [hId,← integral_sub hS₁ hS₂]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [hRw]
    linarith only [hB₁,hB₂,neg_le_abs (∫ x, G i x*a i x*(a i x-b i x) ∂τ i)]
  have hLimit : Tendsto (fun i => L*M i + L*Real.sqrt (massSq (τ i) (a i-b i))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero,add_zero] using (hM.const_mul L).add (hE.sqrt.const_mul L)
  exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hBound hLimit

end YauGap.Selection
