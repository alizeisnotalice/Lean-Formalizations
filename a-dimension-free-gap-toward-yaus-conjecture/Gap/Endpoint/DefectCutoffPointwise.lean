module

public import Gap.Endpoint.DefectCutoffExterior
public import Gap.Geometry.CommonSquareCutoffFisher

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Mixed Moving Geometry Selection
open scoped ENNReal Topology ContDiff InnerProductSpace

variable {n : ℕ}

private theorem norm_sum_sq {V : Type*} [SeminormedAddCommGroup V] (u v : V) :
    ‖u+v‖^2 ≤ 2*(‖u‖^2+‖v‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans
    (by nlinarith only [sq_nonneg (‖u‖-‖v‖)])

private theorem norm_smul_sq {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (a : ℝ) (v : V) : ‖a • v‖^2 = a^2*‖v‖^2 := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

private theorem wedge_scale_left (a : ℝ) (u v : Amb n) :
    wedgeComponents (a • u) v = a • wedgeComponents u v := by
  unfold wedgeComponents
  rw [← map_smul]
  congr 1
  ext1 z
  change ⟪a • u,z⟫_ℝ • v = a • (⟪u,z⟫_ℝ • v)
  rw [real_inner_smul_left,smul_smul]

private theorem wedge_scale_right (u : Amb n) (a : ℝ) (v : Amb n) :
    wedgeComponents u (a • v) = a • wedgeComponents u v := by
  unfold wedgeComponents
  rw [← map_smul]
  congr 1
  ext1 z
  change ⟪u,z⟫_ℝ • (a • v) = a • (⟪u,z⟫_ℝ • v)
  rw [smul_smul,smul_smul,mul_comm]

/-- The physical mixed form has separate costs for the heat gradient,
the marker gradient and the fixed-order wedges. The constants contain
only the fixed coefficient and profile bounds. -/
theorem actual_defect_cutoff_pointwise (F J H : RoundDomain n)
    (χ Φ ζ : ℝ → ℝ) (p : Amb n → ℝ) (x : Amb n) {K : ℝ} (hK : 1 ≤ K)
    (hp : p x ∈ Icc 0 1)
    (hχ : |weakProfile F χ x| ≤ K) (hχ' : |deriv χ (roundH2Value F x)| ≤ K)
    (hΦ : |weakProfile J Φ x| ≤ K) (hΦ' : |deriv Φ (roundH2Value J x)| ≤ K)
    (hζ : |weakProfile H ζ x| ≤ K) (hζ' : |deriv ζ (roundH2Value H x)| ≤ K)
    {A : End n} (hA : ∀ u, 0 ≤ ⟪A u,u⟫_ℝ) (hA₁ : ∀ u, ⟪A u,u⟫_ℝ ≤ ‖u‖^2) :
    let q := (weakProfile J Φ x*weakProfile H ζ x) • defectCutoffGradient χ F p x
    let d := wedgeComponents (defectCoefficientGradient Φ ζ J H x) (defectCutoffGradient χ F p x)
    let dF := roundH2Gradient F x
    let dJ := roundH2Gradient J x
    let dH := roundH2Gradient H x
    let dp := gradS p x
    ‖q‖^2 ≤ 2*K^6*((p x)^2*‖dF‖^2+‖dp‖^2) ∧
    ⟪A q,q⟫_ℝ ≤ 2*K^6*(⟪A dF,dF⟫_ℝ+(weakProfile F χ x)^2*‖dp‖^2) ∧
    ‖d‖^2 ≤ 16*K^6*(‖wedgeComponents dJ dF‖^2+‖wedgeComponents dH dF‖^2+
      (weakProfile F χ x)^2*(‖dJ‖^2+‖dH‖^2)*‖dp‖^2) := by
  let c := weakProfile F χ x
  let c' := deriv χ (roundH2Value F x)
  let u := weakProfile J Φ x
  let u' := deriv Φ (roundH2Value J x)
  let v := weakProfile H ζ x
  let v' := deriv ζ (roundH2Value H x)
  let dF := roundH2Gradient F x
  let dJ := roundH2Gradient J x
  let dH := roundH2Gradient H x
  let dp := gradS p x
  let α := (p x*c') • dF+c • dp
  let β := (v*u') • dJ+(u*v') • dH
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hEqα : defectCutoffGradient χ F p x = α := by
    unfold defectCutoffGradient weakProfileGradient α
    rw [← smul_smul]
  have hEqβ : defectCoefficientGradient Φ ζ J H x = β := by
    unfold defectCoefficientGradient weakProfileGradient β
    rw [← smul_smul,← smul_smul]
  simp only [hEqα,hEqβ]
  change ‖(u*v) • α‖^2 ≤ 2*K^6*((p x)^2*‖dF‖^2+‖dp‖^2) ∧
    ⟪A ((u*v) • α),(u*v) • α⟫_ℝ ≤ 2*K^6*(⟪A dF,dF⟫_ℝ+c^2*‖dp‖^2) ∧
    ‖wedgeComponents β α‖^2 ≤ 16*K^6*(‖wedgeComponents dJ dF‖^2+
      ‖wedgeComponents dH dF‖^2+c^2*(‖dJ‖^2+‖dH‖^2)*‖dp‖^2)
  have bnd (z : ℝ) (hz : |z| ≤ K) : z^2 ≤ K^2 := (sq_le_sq).mpr
    (by simpa only [abs_of_nonneg hK₀] using hz)
  have hp2 : (p x)^2 ≤ 1 := by simpa using pow_le_pow_left₀ hp.1 hp.2 2
  have hkpow : K^4 ≤ K^6 := pow_le_pow_right₀ hK (by norm_num)
  have hUV : (u*v)^2 ≤ K^4 := by
    rw [mul_pow]
    exact (mul_le_mul (bnd u hΦ) (bnd v hζ) (sq_nonneg v) (sq_nonneg K)).trans_eq (by ring)
  have hB₁ : (v*u')^2 ≤ K^4 := by
    rw [mul_pow]
    exact (mul_le_mul (bnd v hζ) (bnd u' hΦ') (sq_nonneg u') (sq_nonneg K)).trans_eq (by ring)
  have hB₂ : (u*v')^2 ≤ K^4 := by
    rw [mul_pow]
    exact (mul_le_mul (bnd u hΦ) (bnd v' hζ') (sq_nonneg v') (sq_nonneg K)).trans_eq (by ring)
  have hpc : (p x*c')^2 ≤ (p x)^2*K^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (bnd c' hχ') (sq_nonneg _)
  have hpc' : (p x*c')^2 ≤ K^2 := hpc.trans
    ((mul_le_mul_of_nonneg_right hp2 (sq_nonneg K)).trans_eq (one_mul _))
  refine ⟨?_,?_,?_⟩
  · calc
      ‖(u*v) • α‖^2 = (u*v)^2*‖α‖^2 := by rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      _ ≤ K^4*(2*((p x*c')^2*‖dF‖^2+c^2*‖dp‖^2)) := by
        have h := norm_sum_sq ((p x*c') • dF) (c • dp)
        simp only [norm_smul_sq] at h
        exact mul_le_mul hUV h (sq_nonneg _) (by positivity)
      _ ≤ _ := by
        have w := add_le_add (mul_le_mul_of_nonneg_right hpc (sq_nonneg ‖dF‖))
          (mul_le_mul_of_nonneg_right (bnd c hχ) (sq_nonneg ‖dp‖))
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w (by norm_num)) (by positivity)).trans_eq (by ring)
  · calc
      _ = (u*v)^2*⟪A α,α⟫_ℝ := by rw [map_smul,real_inner_smul_left,real_inner_smul_right]; ring
      _ ≤ K^4*(2*(p x*c')^2*⟪A dF,dF⟫_ℝ+2*c^2*⟪A dp,dp⟫_ℝ) :=
        mul_le_mul hUV (stress_energy_two_term hA dF dp _ _) (hA α) (by positivity)
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpc' (by norm_num : (0:ℝ) ≤ 2)) (hA dF)
        have h₂ := mul_le_mul_of_nonneg_left (hA₁ dp) (show 0 ≤ 2*c^2 by positivity)
        have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (show 0 ≤ K^4 by positivity)
        refine h₃.trans ?_
        rw [mul_add]
        have h₄ := mul_le_mul_of_nonneg_right hkpow (show 0 ≤ 2*c^2*‖dp‖^2 by positivity)
        linarith only [h₄]
  · let a := wedgeComponents dJ dF
    let b := wedgeComponents dH dF
    let e := wedgeComponents dJ dp
    let f := wedgeComponents dH dp
    have hW : wedgeComponents β α =
        (p x*c') • ((v*u') • a+(u*v') • b)+c • ((v*u') • e+(u*v') • f) := by
      unfold α β a b e f
      rw [wedgeComponents_add_right,wedge_scale_right,wedge_scale_right,
        wedgeComponents_add_left,wedgeComponents_add_left]
      simp only [wedge_scale_left]
    have hbnd (P Q : TensorCoordinates n) :
        ‖(v*u') • P+(u*v') • Q‖^2 ≤ 2*K^4*(‖P‖^2+‖Q‖^2) := by
      have h := norm_sum_sq ((v*u') • P) ((u*v') • Q)
      simp only [norm_smul_sq] at h
      exact h.trans ((mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hB₁ (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hB₂ (sq_nonneg _))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
    have he : ‖e‖^2 ≤ 4*‖dJ‖^2*‖dp‖^2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (wedgeComponents_norm_le dJ dp) 2).trans_eq (by ring)
    have hf : ‖f‖^2 ≤ 4*‖dH‖^2*‖dp‖^2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (wedgeComponents_norm_le dH dp) 2).trans_eq (by ring)
    rw [hW]
    refine (norm_sum_sq _ _).trans ?_
    simp only [norm_smul_sq]
    have h₁ := mul_le_mul hpc' (hbnd a b) (sq_nonneg _) (sq_nonneg K)
    have h₂ := mul_le_mul_of_nonneg_left (hbnd e f) (sq_nonneg c)
    have h₃ := mul_le_mul_of_nonneg_left (add_le_add he hf) (show 0 ≤ c^2*(2*K^4) by positivity)
    have h₄ := mul_le_mul_of_nonneg_right hkpow
      (show 0 ≤ c^2*2*(4*‖dJ‖^2*‖dp‖^2+4*‖dH‖^2*‖dp‖^2) by positivity)
    have h₅ : 0 ≤ K^6*(‖a‖^2+‖b‖^2) := by positivity
    linarith only [h₁,h₂,h₃,h₄,h₅]

end YauGap.Endpoint
