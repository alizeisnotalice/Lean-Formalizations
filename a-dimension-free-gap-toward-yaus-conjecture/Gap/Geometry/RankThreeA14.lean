module

public import Gap.Geometry.RankThreeTimeDual
public import Gap.Geometry.RankThreeCurlNorm
public import Gap.Angular.TensorHeatDissipationActual

/-! # Actual smooth dual fields for the curl term of Lemma 6.4 -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Interval

namespace YauGap.Geometry

variable {n : ℕ}

theorem rankThreeGradientSq_const_smul (a : ℝ) {V : Amb n → RankThree n}
    (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    rankThreeGradientSq (fun y => a • V y) x = a^2 * rankThreeGradientSq V x := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have he (u : Amb n) : covDRankThree (fun y => a • V y) x u = a • covDRankThree V x u := by
    unfold covDRankThree
    rw [show (fun y => a • V y) = a • V from rfl, fderiv_const_smul (hV.differentiable (by simp) x) a]
    exact (rankThreePullback (proj x)).map_smul _ _
  change (∑ i, ‖covDRankThree (fun y => a • V y) x (e i)‖^2) =
    a^2 * ∑ i, ‖covDRankThree V x (e i)‖^2
  simp_rw [he,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← Finset.mul_sum]

theorem rankThreeHeat_actual_time_dual (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {R : Amb n → RankThree n} (hR : ContDiff ℝ ∞ R) (hT : TangentRankThree R) :
    ∃ Y : Amb n → RankThree n, ContDiff ℝ ∞ Y ∧ TangentRankThree Y ∧
      (∫ x, ‖Y x‖^2 ∂round n) ≤ t ∧ (∫ x, rankThreeGradientSq Y x ∂round n) ≤ 1/2 ∧
      roundRankThreePair n R Y =
        Real.sqrt (∫ r in 0..t, ∫ x, ‖rankThreeRotationHeat hn (Real.toNNReal r) R x‖^2 ∂round n) := by
  let A := ∫ r in 0..t, ∫ x, ‖rankThreeRotationHeat hn (Real.toNNReal r) R x‖^2 ∂round n
  let Z := rankThreeHeatPrimitive hn t R
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg ht.le fun _ _ => integral_nonneg fun _ => sq_nonneg _
  let a := (Real.sqrt A)⁻¹
  let Y := fun x => a • Z x
  have hZ : ContDiff ℝ ∞ Z := rankThreeHeatPrimitive_contDiff hn ht.le hR
  have hTanZ : TangentRankThree Z := rankThreeHeatPrimitive_tangent hn hR hT
  have hTanY : TangentRankThree Y := by
    intro x hx
    rcases hTanZ x hx with ⟨h₁,h₂,h₃⟩
    refine ⟨?_,?_,?_⟩
    · intro b c
      change rankThreePair (a • Z x) x b c = 0
      rw [rankThreePair_smul,h₁,smul_zero]
    · intro b c
      change rankThreePair (a • Z x) b x c = 0
      rw [rankThreePair_smul,h₂,smul_zero]
    · intro b c
      change rankThreePair (a • Z x) b c x = 0
      rw [rankThreePair_smul,h₃,smul_zero]
  have hL : (∫ x, ‖Y x‖^2 ∂round n) = a^2 * ∫ x, ‖Z x‖^2 ∂round n := by
    simp only [Y,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,integral_const_mul]
  have hG : (∫ x, rankThreeGradientSq Y x ∂round n) = a^2 * ∫ x, rankThreeGradientSq Z x ∂round n := by
    simp only [Y,rankThreeGradientSq_const_smul a hZ,integral_const_mul]
  have hp : roundRankThreePair n R Y = a*A := by
    have he : roundRankThreePair n R Z = A := rankThreeHeatPrimitive_pair hn ht.le hR
    unfold roundRankThreePair
    simp only [Y,real_inner_smul_right,integral_const_mul]
    change a * roundRankThreePair n R Z = a*A
    rw [he]
  have hM : (∫ x, ‖Z x‖^2 ∂round n) ≤ t*A := rankThreeHeatPrimitive_mass hn ht hR
  have hE : (∫ x, rankThreeGradientSq Z x ∂round n) ≤ (1/2)*A :=
    rankThreeHeatPrimitive_gradient hn ht.le hR hT
  refine ⟨Y,hZ.const_smul a,hTanY,?_,?_,?_⟩
  · rw [hL]
    refine (mul_le_mul_of_nonneg_left hM (sq_nonneg a)).trans ?_
    by_cases h : A = 0
    · rw [h,mul_zero,mul_zero]
      exact ht.le
    · have hS : (Real.sqrt A)^2 ≠ 0 := by rwa [Real.sq_sqrt hA]
      have he : a^2*A = 1 := by
        unfold a
        rw [inv_pow,Real.sq_sqrt hA,inv_mul_cancel₀ h]
      calc
        _ = (a^2*A)*t := by ring
        _ ≤ t := by rw [he,one_mul]
  · rw [hG]
    refine (mul_le_mul_of_nonneg_left hE (sq_nonneg a)).trans ?_
    by_cases h : A = 0
    · rw [h,mul_zero,mul_zero]
      norm_num
    · have he : a^2*A = 1 := by
        unfold a
        rw [inv_pow,Real.sq_sqrt hA,inv_mul_cancel₀ h]
      calc
        _ = (a^2*A)*(1/2) := by ring
        _ ≤ 1/2 := by rw [he,one_mul]
  · change roundRankThreePair n R Y = Real.sqrt A
    rw [hp]
    by_cases h : A = 0
    · rw [h,mul_zero,Real.sqrt_zero]
    · have hS : Real.sqrt A ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne hA (Ne.symm h))).ne'
      unfold a
      calc
        _ = (Real.sqrt A)⁻¹ * ((Real.sqrt A)^2) := congrArg _ (Real.sq_sqrt hA).symm
        _ = _ := by rw [pow_two,← mul_assoc,inv_mul_cancel₀ hS,one_mul]

/-- The literal smooth (L²)–gradient dual field for the tensor curl. -/
theorem round_tensor_curl_actual_dual (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) :
    ∃ Y : Amb n → RankThree n, ContDiff ℝ ∞ Y ∧ TangentRankThree Y ∧
      (∫ x, ‖Y x‖^2 ∂round n) ≤ t/2 ∧ (∫ x, rankThreeGradientSq Y x ∂round n) ≤ 1/2 ∧
      roundRankThreePair n (roundCurlRankThree V) Y =
        Real.sqrt (∫ r in 0..t/2, ∫ x,
          2 * roundTensorHalfCurlSq (tensorRotationHeat hn (Real.toNNReal r) V) x ∂round n) := by
  obtain ⟨Y,hY,hT,hMass,hGrad,hP⟩ := rankThreeHeat_actual_time_dual hn (by positivity : 0 < t/2)
    (roundCurlRankThree_contDiff hV) (roundCurlRankThree_tangent hn V)
  refine ⟨Y,hY,hT,hMass,hGrad,?_⟩
  simp_rw [← roundCurlRankThree_rotationHeat hn _ hV,roundCurlRankThree_normSq] at hP
  exact hP

end YauGap.Geometry
