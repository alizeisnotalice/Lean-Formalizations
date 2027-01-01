module

public import Gap.Recovery.AnnulusNormalSource
public import Gap.Recovery.VectorHeatAdjoint
public import Gap.Moving.DensityTransport
public import Gap.Geometry.LocalizedVectorCauchy
public import Gap.Core.Smoothing.Cone
public import Gap.Angular.TensorBochner

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

def weakChargeCurrent (ρ : Amb n → ℝ) (A : Amb n → End n) (dp : Amb n → Amb n)
    (x : Amb n) : Amb n := ρ x • A x (dp x)

theorem round_vector_pair_sq_le {F Y : Amb n → Amb n} (hF : MemLp F 2 (round n))
    (hY : MemLp Y 2 (round n)) :
    (roundVectorPair n F Y)^2 ≤ (∫ x, ‖F x‖^2 ∂round n)*(∫ x, ‖Y x‖^2 ∂round n) := by
  have hI := memLp_one_iff_integrable.mp (hF.norm.mul hY.norm)
  have hMeas : AEStronglyMeasurable (fun x => ⟪F x,Y x⟫_ℝ) (round n) :=
    hF.aestronglyMeasurable.inner hY.aestronglyMeasurable
  have hb := abs_integral_le_integral_abs.trans
    (integral_mono_ae (hI.mono' hMeas (ae_of_all _ fun x => by
      exact abs_real_inner_le_norm _ _)).abs hI (ae_of_all _ fun x =>
        abs_real_inner_le_norm _ _))
  have hc := integral_abs_mul_le_sqrt_mul_sqrt hF.norm hY.norm
  simp only [abs_of_nonneg (norm_nonneg _)] at hc
  have hL := pow_le_pow_left₀ (abs_nonneg _) (hb.trans hc) 2
  simp only [sq_abs,mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hL
  exact hL

theorem weak_current_memLp {ρ : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) {d : Amb n → Amb n} (hd : MemLp d 2 (round n)) :
    MemLp (weakChargeCurrent ρ A d) 2 (round n) := by
  have hT : Continuous (fun x => ρ x • A x) := h.1.continuous.smul h.2.1.continuous
  refine hd.of_le_mul (c := p.upper) ((ContinuousLinearMap.apply ℝ (Amb n)).flip.aestronglyMeasurable_comp₂
    hT.aestronglyMeasurable hd.aestronglyMeasurable) ?_
  filter_upwards [round_support n] with x hx
  have hρ := (h.2.2.2 x hx).1.le
  have hAx := Smoothing.admissible_norm_le (h.2.2.2 x hx).2.1
  have hA : ‖A x (d x)‖ ≤ ‖d x‖ :=
    ((A x).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hAx)
  change ‖ρ x • A x (d x)‖ ≤ p.upper*‖d x‖
  rw [norm_smul,Real.norm_of_nonneg hρ]
  exact mul_le_mul (p.le_upper x hx) hA (norm_nonneg _) (hρ.trans (p.le_upper x hx))

/-- Passing from a weak charge current to a smooth approximant changes
its squared negative norm by a term controlled by its actual round
L² jet error. -/
theorem weak_annulus_current_dual_stable {ρ p₀ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (p : RoundDensityBounds ρ) {dp : Amb n → Amb n}
    (hd : MemLp dp 2 (round n)) (hp : ContDiff ℝ ∞ p₀) {l K : ℝ} (hl : 0 < l)
    (hDual : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      (roundVectorPair n (weakChargeCurrent ρ A dp) Y)^2 ≤
        K*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n)) :
    ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      (roundVectorPair n (chargeCurrent ρ A p₀) Y)^2 ≤
        (2*K+2*l*(p.upper)^2*(∫ x, ‖gradS p₀ x-dp x‖^2 ∂round n))*
          ∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n := by
  intro Y hY hTan
  let μ := round n
  let D := fun x => gradS p₀ x-dp x
  let T := weakChargeCurrent ρ A D
  let E := ∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂μ
  let U := ∫ x, ‖D x‖^2 ∂μ
  have hU : 0 ≤ U := integral_nonneg fun _ => sq_nonneg _
  have hD : MemLp D 2 μ :=
    (memLp_roundSupport (round_support n) (contDiff_gradS hp).continuous).sub hd
  have hTL : MemLp T 2 μ := weak_current_memLp h p hD
  have hWL : MemLp (weakChargeCurrent ρ A dp) 2 μ := weak_current_memLp h p hd
  have hYL : MemLp Y 2 μ := memLp_roundSupport (round_support n) hY.continuous
  have hY₂ : Integrable (fun x => ‖Y x‖^2) μ := hYL.integrable_norm_pow (by norm_num)
  have hCov : Integrable (fun x => hsSq (covD Y x)) μ :=
    round_integrable_of_continuous (continuous_hsSq.comp (contDiff_covD hY).continuous)
  have hPos : 0 ≤ ∫ x, hsSq (covD Y x) ∂μ := integral_nonneg fun _ => by unfold hsSq; positivity
  have hE : (∫ x, ‖Y x‖^2 ∂μ) ≤ l*E := by
    unfold E
    have he : (∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂μ) =
        l⁻¹*(∫ x,‖Y x‖^2 ∂μ)+(∫ x,hsSq (covD Y x) ∂μ) := by
      rw [← integral_const_mul]
      exact integral_add (hY₂.const_mul _) hCov
    rw [he,mul_add,← mul_assoc,mul_inv_cancel₀ hl.ne',one_mul]
    exact le_add_of_nonneg_right (mul_nonneg hl.le hPos)
  have hT : (∫ x, ‖T x‖^2 ∂μ) ≤ p.upper^2*U := by
    unfold U
    rw [← integral_const_mul]
    apply integral_mono_ae (hTL.integrable_norm_pow (by norm_num))
      ((hD.integrable_norm_pow (p := 2) (by norm_num)).const_mul _)
    filter_upwards [round_support n] with x hx
    have hρ := (h.2.2.2 x hx).1.le
    have hAx := Smoothing.admissible_norm_le (h.2.2.2 x hx).2.1
    have hA := ((A x).le_opNorm (D x)).trans (mul_le_of_le_one_left (norm_nonneg _) hAx)
    have he : ‖T x‖ ≤ p.upper*‖D x‖ := by
      change ‖ρ x • A x (D x)‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg hρ]
      exact mul_le_mul (p.le_upper x hx) hA (norm_nonneg _) (hρ.trans (p.le_upper x hx))
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) he 2
  have hh : (roundVectorPair n T Y)^2 ≤ (l*p.upper^2*U)*E := by
    have hi := round_vector_pair_sq_le hTL hYL
    exact (hi.trans (mul_le_mul hT hE (integral_nonneg fun _ => sq_nonneg _)
      (mul_nonneg (sq_nonneg _) hU))).trans_eq (by ring)
  have hAdd : roundVectorPair n (chargeCurrent ρ A p₀) Y =
      roundVectorPair n (weakChargeCurrent ρ A dp) Y + roundVectorPair n T Y := by
    have hIi {F : Amb n → Amb n} (hF : MemLp F 2 μ) :
        Integrable (fun x => ⟪F x,Y x⟫_ℝ) μ :=
      (memLp_one_iff_integrable.mp (hF.norm.mul hYL.norm)).mono'
        (hF.aestronglyMeasurable.inner hYL.aestronglyMeasurable)
        (ae_of_all _ fun x => abs_real_inner_le_norm _ _)
    unfold roundVectorPair
    rw [← integral_add (hIi hWL) (hIi hTL)]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change ⟪ρ x • A x (gradS p₀ x),Y x⟫_ℝ =
        ⟪ρ x • A x (dp x),Y x⟫_ℝ+⟪ρ x • A x (gradS p₀ x-dp x),Y x⟫_ℝ
      rw [map_sub,smul_sub,inner_sub_left]
      ring
  rw [hAdd]
  change _ ≤ (2*K+2*l*p.upper^2*U)*E
  have hK := hDual Y hY hTan
  change (roundVectorPair n (weakChargeCurrent ρ A dp) Y)^2 ≤ K*E at hK
  nlinarith only [hK,hh,sq_nonneg
    (roundVectorPair n (weakChargeCurrent ρ A dp) Y-roundVectorPair n T Y)]

end YauGap.Recovery
