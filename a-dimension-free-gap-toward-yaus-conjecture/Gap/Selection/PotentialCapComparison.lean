module

public import Gap.Selection.PotentialHeatedTest

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem potential_primitive_green {P ψ G : ℝ → ℝ} (hP : ContDiff ℝ ∞ P)
    (hD : ∀ x, deriv P x = ψ x) (hG : ∀ x, P x = x*G x)
    (hn : 0 < n) (hPair : SmoothPair ρ A) {s : ℝ} (hs : 0 < s)
    {a b : Amb n → ℝ} (ha : ContDiff ℝ ∞ a)
    (hab : ∀ x, ‖x‖ = Real.sqrt n → Xop s ρ a x = b x) :
    let v := Real.sqrt s • a
    (∫ x, ψ (v x)*‖gradS v x‖^2 ∂round n) =
      ∫ x, G (v x)*a x*b x ∂weighted ρ := by
  let v := Real.sqrt s • a
  have hv : ContDiff ℝ ∞ v := ha.const_smul (Real.sqrt s)
  have hGreen := round_green hn hv (hP.comp hv)
  have hL : (fun x => ⟪gradS v x,gradS (P ∘ v) x⟫_ℝ) =ᵐ[round n]
      fun x => ψ (v x)*‖gradS v x‖^2 := ae_of_all _ fun x => by
    change ⟪gradS v x,gradS (P ∘ v) x⟫_ℝ = _
    rw [gradS_comp_real hP hv,real_inner_smul_right,hD,real_inner_self_eq_norm_sq]
  rw [integral_congr_ae hL] at hGreen
  change (∫ x, ψ (v x)*‖gradS v x‖^2 ∂round n) = _
  rw [hGreen,← integral_neg,weighted_integral_eq_mul hPair]
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  change -(P (v x)*lapS v x) = ρ x*(G (v x)*a x*b x)
  have hS : lapS v x = Real.sqrt s * lapS a x := by
    change LinearMap.trace ℝ (Amb n) (hessS v x).toLinearMap =
      Real.sqrt s * LinearMap.trace ℝ (Amb n) (hessS a x).toLinearMap
    rw [show hessS v x = Real.sqrt s • hessS a x from congrFun (Moving.hessS_smul (Real.sqrt s) ha) x]
    rw [ContinuousLinearMap.toLinearMap_smul,map_smul,smul_eq_mul]
  rw [hS,hG]
  have hEq : v x = Real.sqrt s*a x := rfl
  rw [hEq]
  have h := potential_charge_of_chain hPair hab hx
  calc
    _ = -(Real.sqrt s)^2*lapS a x*(a x*G (Real.sqrt s*a x)) := by ring
    _ = _ := by rw [Real.sq_sqrt hs.le,← h]; ring

theorem commonPotential_smooth_cap_test (I : ℕ → Input) {C : ℝ} (hC : 0 ≤ C)
    (r : CommonTestResponses I C) {L : ℝ} (hL : 0 < L) :
    let v i := Real.sqrt (r.s i) • r.a i
    Tendsto (fun i => max 0 ((∫ x, smoothSquareCap L (v i x)*(r.a i x)^2 ∂weighted (I i).ρ) -
      2*(∫ x, smoothSquareCap L (v i x)*‖gradS (v i) x‖^2 ∂round (I i).dim))) atTop (𝓝 0) := by
  let v i := Real.sqrt (r.s i) • r.a i
  let φ i := smoothSquareCap L ∘ v i
  obtain ⟨B,hB,hB'⟩ := smoothSquareCap_deriv_bound
  obtain ⟨K,hK,hK'⟩ := commonPotential_uniform_bounds C hC
  let M := 4*L^2 + B*L*Real.sqrt K
  have hVL (i : ℕ) : ContDiff ℝ ∞ (v i) := (r.smooth i).2.1.const_smul (Real.sqrt (r.s i))
  have hφ (i : ℕ) : ContDiff ℝ ∞ (φ i) := (smoothSquareCap_smooth L).comp (hVL i)
  have hG (i : ℕ) : (∫ x, ‖gradS (v i) x‖^2 ∂round (I i).dim) ≤ K := by
    have hh := (hK' I r i).2
    have hMass : 0 ≤ massSq (round (I i).dim) (v i) := integral_nonneg fun _ => sq_nonneg _
    change massSq (round (I i).dim) (v i) + (∫ x, ‖gradS (v i) x‖^2 ∂round (I i).dim) ≤ K at hh
    linarith only [hh,hMass]
  have hN (i : ℕ) : Real.sqrt (∫ x, ‖gradS (φ i) x‖^2 ∂round (I i).dim) ≤ M := by
    have hSquare : (∫ x, ‖gradS (φ i) x‖^2 ∂round (I i).dim) ≤ (B*L)^2*K := by
      have hi : Integrable (fun x => ‖gradS (v i) x‖^2) (round (I i).dim) :=
        (Smoothing.round_param _).integrable ((contDiff_gradS (hVL i)).continuous.norm.pow 2)
      refine (integral_mono ((Smoothing.round_param _).integrable
        ((contDiff_gradS (hφ i)).continuous.norm.pow 2)) (hi.const_mul ((B*L)^2)) (fun x => ?_)).trans
          ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hG i) (sq_nonneg _)))
      change ‖gradS (φ i) x‖^2 ≤ (B*L)^2*‖gradS (v i) x‖^2
      rw [show gradS (φ i) x = deriv (smoothSquareCap L) (v i x) • gradS (v i) x
        from gradS_comp_real (smoothSquareCap_smooth L) (hVL i) x,norm_smul,mul_pow,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hB' L hL (v i x)) 2) (sq_nonneg _)
    apply (Real.sqrt_le_sqrt hSquare).trans
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0 ≤ B*L)]
    exact le_add_of_nonneg_left (by positivity)
  have hM : 0 ≤ M := by unfold M; positivity
  exact commonPotential_compare_positive_test I hC hM r hφ
    (fun i x _ => ⟨(smoothSquareCap_bounds hL (v i x)).1,
      (smoothSquareCap_bounds hL (v i x)).2.trans (le_add_of_nonneg_right (by positivity))⟩) hN

end YauGap.Selection
