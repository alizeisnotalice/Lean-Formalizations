module

public import Gap.Angular.ActualProjectedScore
public import Gap.Core.Transfer.Current

@[expose] public section

open MeasureTheory Filter InnerProductSpace TensorProduct
open scoped InnerProductSpace RealInnerProductSpace TensorProduct ContDiff

namespace YauGap.Endpoint

open Geometry Selection Heat Transfer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem bivector_norm_sq_gram (a b : H) :
    ‖bivector a b‖^2 = ‖a‖^2*‖b‖^2 - ⟪a,b⟫_ℝ^2 := by
  rw [← real_inner_self_eq_norm_sq, inner_bivector_bivector,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    show ⟪b,a⟫_ℝ = ⟪a,b⟫_ℝ from real_inner_comm _ _]
  ring

/-- Projecting relative to the direction of the first factor gives the
exact squared wedge against an arbitrary second factor. The zero first
factor is included using the convention (0⁻¹ = 0). -/
theorem bivector_norm_sq_projected (a b : H) :
    ‖bivector a b‖^2 = ‖a‖^2 * ‖lineComplement ((‖a‖)⁻¹ • a) b‖^2 := by
  by_cases hA : a = 0
  · simp [hA,bivector_norm_sq_gram]
  let e := (‖a‖)⁻¹ • a
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr hA
  have he : ‖e‖ = 1 := by
    rw [show ‖e‖ = ‖(‖a‖)⁻¹ • a‖ from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr ha.le), inv_mul_cancel₀ ha.ne']
  have hInner : ⟪e,b⟫_ℝ = (‖a‖)⁻¹*⟪a,b⟫_ℝ := real_inner_smul_left a b _
  have hNorm : ‖lineComplement e b‖^2 = ‖b‖^2 - ⟪e,b⟫_ℝ^2 := by
    rw [lineComplement_apply, norm_sub_sq_real,
      real_inner_smul_right, norm_smul, he, Real.norm_eq_abs, mul_one, sq_abs,
      show ⟪b,e⟫_ℝ = ⟪e,b⟫_ℝ from real_inner_comm _ _]
    ring
  change ‖bivector a b‖^2 = ‖a‖^2 * ‖lineComplement e b‖^2
  rw [bivector_norm_sq_gram,hNorm,hInner]
  field_simp [ha.ne']

variable {n : ℕ}

/-- The ambient bivector map is isometric on the actual tangent space
at radius (√n). One tangent input suffices for the inner product identity. -/
theorem sphereBivector_inner_tangent (hn : 0 < n) {x a b : Amb n}
    (hx : ‖x‖ = Real.sqrt n) (ha : ⟪a,x⟫_ℝ = 0) :
    ⟪sphereBivector n x a, sphereBivector n x b⟫_ℝ = ⟪a,b⟫_ℝ := by
  let e := (Real.sqrt (n : ℝ))⁻¹ • x
  have hE : ‖e‖ = 1 := by
    rw [show ‖e‖ = ‖(Real.sqrt (n : ℝ))⁻¹ • x‖ from rfl, norm_smul, hx, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), inv_mul_cancel₀]
    exact (Real.sqrt_pos_of_pos (by exact_mod_cast hn)).ne'
  have hA : ⟪a,e⟫_ℝ = 0 := by
    unfold e
    rw [real_inner_smul_right,ha,mul_zero]
  change ⟪bivector e a,bivector e b⟫_ℝ = _
  rw [inner_bivector_bivector, real_inner_self_eq_norm_sq, hE, hA]
  ring

theorem sphereBivector_norm_sq_tangent (hn : 0 < n) {x a : Amb n}
    (hx : ‖x‖ = Real.sqrt n) (ha : ⟪a,x⟫_ℝ = 0) :
    ‖sphereBivector n x a‖^2 = ‖a‖^2 := by
  rw [← real_inner_self_eq_norm_sq, sphereBivector_inner_tangent hn hx ha, real_inner_self_eq_norm_sq]

/-- Wedge norms are preserved by the actual common tangent bivector map. -/
theorem sphereBivector_wedge_norm_sq (hn : 0 < n) {x a b : Amb n}
    (hx : ‖x‖ = Real.sqrt n) (ha : ⟪a,x⟫_ℝ = 0) (hb : ⟪b,x⟫_ℝ = 0) :
    ‖bivector (sphereBivector n x a) (sphereBivector n x b)‖^2 = ‖bivector a b‖^2 := by
  rw [bivector_norm_sq_gram, bivector_norm_sq_gram,
    sphereBivector_norm_sq_tangent hn hx ha, sphereBivector_norm_sq_tangent hn hx hb,
    sphereBivector_inner_tangent hn hx ha]

/-- The rotated line average produces exactly the projected gradient cost
in (M:22), for the very same tensor and its trace used in the transfer. -/
theorem sphere_normal_wedge_sum_eq_projection (hn : 0 < n) {I : Type*} [Fintype I]
    {x a : Amb n} (hx : ‖x‖ = Real.sqrt n) (ha : ⟪a,x⟫_ℝ = 0)
    (m : I → ℝ) (ν : I → Amb n) (hν : ∀ i, ‖ν i‖ = 1 ∧ ⟪ν i,x⟫_ℝ = 0) :
    let p := ∑ i, m i
    let U := ∑ i, m i • rankOne ℝ (ν i) (ν i)
    (∑ i, m i * ‖bivector (sphereBivector n x a) (sphereBivector n x (ν i))‖^2) =
      ⟪(p • proj x - U) a,a⟫_ℝ := by
  simp_rw [fun i => sphereBivector_wedge_norm_sq hn hx ha (hν i).2]
  simp_rw [bivector_norm_sq_gram, fun i => (hν i).1, one_pow, mul_one,
    mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hPr : proj x a = a := by
    change a - (n : ℝ)⁻¹ • (⟪x,a⟫_ℝ • x) = a
    rw [show ⟪x,a⟫_ℝ = 0 from (real_inner_comm _ _).trans ha, zero_smul, smul_zero, sub_zero]
  change _ = ⟪(∑ i, m i) • proj x a - (∑ i, m i • rankOne ℝ (ν i) (ν i)) a,a⟫_ℝ
  rw [inner_sub_left,real_inner_smul_left,hPr,real_inner_self_eq_norm_sq, _root_.sum_apply, sum_inner]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  change m i * ⟪a,ν i⟫_ℝ^2 = ⟪m i • (rankOne ℝ (ν i) (ν i) a),a⟫_ℝ
  rw [real_inner_smul_left,rankOne_apply,
    real_inner_smul_left,show ⟪a,ν i⟫_ℝ = ⟪ν i,a⟫_ℝ from real_inner_comm _ _]
  ring

/-- The normal-score wedge uses the angular estimate about the normalized
line of (Λ dF), with the exact factor (|dF|²) needed in (M:23). -/
theorem actual_normal_score_wedge_sq (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) {t : ℝ} (ht : 0 < t)
    {x a : Amb n} (hx : ‖x‖ = Real.sqrt n) (ha : ⟪a,x⟫_ℝ = 0)
    {g : Amb n → ℝ} (hg : Continuous g) :
    let d := sphereBivector n x a
    let e := (‖d‖)⁻¹ • d
    ‖bivector d (normalScoreVector n (weighted ρ) A g t x)‖^2 ≤
      ‖a‖^2 * angularError n (weighted ρ) A g e t x *
        (deriv (heatMass n (weighted ρ) x) t + heatMass n (weighted ρ) x t / (2*t)) := by
  let d := sphereBivector n x a
  let e := (‖d‖)⁻¹ • d
  have hd₀ := sphereBivector_norm_sq_tangent hn hx ha
  change ‖d‖^2 = ‖a‖^2 at hd₀
  by_cases hd : d = 0
  · have hA : ‖a‖^2 = 0 := by rw [← hd₀,hd]; simp
    change ‖bivector d (normalScoreVector n (weighted ρ) A g t x)‖^2 ≤ _
    simp [hd,hA,bivector_norm_sq_gram]
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have he : ‖e‖ = 1 := by
    rw [show ‖e‖ = ‖(‖d‖)⁻¹ • d‖ from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hdpos.le),inv_mul_cancel₀ hdpos.ne']
  have hBound := Heat.projected_normalScore hn h ht hx hg he
  change ‖bivector d (normalScoreVector n (weighted ρ) A g t x)‖^2 ≤ _
  rw [bivector_norm_sq_projected,show ‖d‖^2 = ‖a‖^2 from hd₀]
  exact (mul_le_mul_of_nonneg_left hBound (sq_nonneg _)).trans_eq (by ring)

/-- The transported derivative contributes precisely the weighted gradient
factor tested by the resolvent in (M:23). -/
theorem transported_wedge_gradient_bound (hn : 0 < n)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {V : Amb n → Amb n ⊗[ℝ] Amb n} (hV : Continuous V) {s : ℝ} (hs : 0 ≤ s) :
    s * (∫ x, ‖bivector (sphereBivector n x (gradS f x)) (V x)‖^2 ∂round n) ≤
      s * ∫ x, ‖gradS f x‖^2*‖V x‖^2 ∂round n := by
  let hRound := isotropic_round_stress hn
  have hGrad := (contDiff_gradS hf).continuous
  apply mul_le_mul_of_nonneg_left _ hs
  refine integral_mono_ae
    (hRound.integrable ((continuous_bivector (sphereBivector_continuous continuous_id hGrad) hV).norm.pow 2))
    (hRound.integrable ((hGrad.norm.pow 2).mul (hV.norm.pow 2))) ?_
  filter_upwards [round_support n] with x hx
  have ht : ⟪gradS f x,x⟫_ℝ = 0 := proj_tangent hn hx _
  rw [bivector_norm_sq_gram,sphereBivector_norm_sq_tangent hn hx ht]
  exact sub_le_self _ (sq_nonneg _)

end YauGap.Endpoint
