module

public import Gap.Recovery.PerturbationVectorEnergy
public import Gap.Recovery.PerturbationSourceProduct
public import Gap.Angular.AngularIntegrals

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Moving InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Cauchy--Schwarz with a positive weighted stress law, keeping the
quadratic source cost and the same trace cost of the test. -/
theorem weighted_positive_extra_pair_sq
    (μ : Measure (Amb n)) [IsFiniteMeasure μ] (hSupp : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n)
    {V N : Amb n → ℝ} {W Y : Amb n → F}
    (hV : Continuous V) (hN : Continuous N) (hW : Continuous W) (hY : Continuous Y)
    (hV₀ : ∀ᵐ x ∂μ, 0 ≤ V x) (hN₀ : ∀ᵐ x ∂μ, 0 ≤ N x) {κ m : ℝ} (hm : 0 ≤ m) (hκ : 0 ≤ κ)
    (hW₀ : ∀ᵐ x ∂μ, ‖W x‖^2 ≤ m*N x) :
    (∫ x, κ*V x*⟪W x,Y x⟫_ℝ ∂μ)^2 ≤
      m*κ^2*(∫ x,V x*N x ∂μ)*(∫ x,V x*‖Y x‖^2 ∂μ) := by
  let a := Real.sqrt m*κ
  let f := fun x => Real.sqrt (V x*N x)
  let g := fun x => Real.sqrt (V x)*‖Y x‖
  let P := fun x => κ*V x*⟪W x,Y x⟫_ℝ
  let M := ∫ x,V x*N x ∂μ
  let E := ∫ x,V x*‖Y x‖^2 ∂μ
  have hf : MemLp f 2 μ := memLp_roundSupport hSupp (Real.continuous_sqrt.comp (hV.mul hN))
  have hg : MemLp g 2 μ := memLp_roundSupport hSupp ((Real.continuous_sqrt.comp hV).mul hY.norm)
  have hP : Integrable P μ := (memLp_roundSupport hSupp ((hV.const_mul κ).mul (hW.inner hY))).integrable (by norm_num)
  have ha : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg _) hκ
  have hpt : ∀ᵐ x ∂μ, |P x| ≤ a*(|f x| * |g x|) := by
    filter_upwards [hV₀,hN₀,hW₀] with x hVx hNx hWx
    have hf₀ : 0 ≤ f x := Real.sqrt_nonneg _
    have hg₀ : 0 ≤ g x := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have hW₂ : ‖W x‖ ≤ Real.sqrt m*Real.sqrt (N x) := by
      apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [mul_pow,Real.sq_sqrt hm,Real.sq_sqrt hNx]
      exact hWx
    change |(κ*V x)*⟪W x,Y x⟫_ℝ| ≤ _
    rw [abs_mul,abs_of_nonneg (mul_nonneg hκ hVx),abs_of_nonneg hf₀,abs_of_nonneg hg₀]
    refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (mul_nonneg hκ hVx)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW₂ (norm_nonneg _))
      (mul_nonneg hκ hVx)).trans_eq ?_
    dsimp only [a,f,g]
    rw [Real.sqrt_mul hVx]
    have he : Real.sqrt (V x)*Real.sqrt (V x) = V x := Real.mul_self_sqrt hVx
    calc
      _ = (Real.sqrt m*κ)*(Real.sqrt (V x)*Real.sqrt (V x)*Real.sqrt (N x)*‖Y x‖) := by rw [he]; ring
      _ = _ := by ring
  have hI : Integrable (fun x => |f x| * |g x|) μ :=
    (memLp_roundSupport hSupp (((Real.continuous_sqrt.comp (hV.mul hN)).abs).mul
      (((Real.continuous_sqrt.comp hV).mul hY.norm).abs))).integrable (by norm_num)
  have hAbs := (abs_integral_le_integral_abs (μ := μ) (f := P)).trans
    (integral_mono_ae hP.abs (hI.const_mul a) hpt)
  rw [integral_const_mul] at hAbs
  have hCS := integral_abs_mul_le_sqrt_mul_sqrt hf hg
  have hF₂ : (∫ x,f x^2 ∂μ) = M := integral_congr_ae <| (hV₀.and hN₀).mono fun x hx =>
    Real.sq_sqrt (mul_nonneg hx.1 hx.2)
  have hG₂ : (∫ x,g x^2 ∂μ) = E := integral_congr_ae <| hV₀.mono fun x hx => by
    change (Real.sqrt (V x)*‖Y x‖)^2 = V x*‖Y x‖^2
    rw [mul_pow,Real.sq_sqrt hx]
  rw [hF₂,hG₂] at hCS
  have hM : 0 ≤ M := integral_nonneg_of_ae ((hV₀.and hN₀).mono fun _ hx => mul_nonneg hx.1 hx.2)
  have hE : 0 ≤ E := integral_nonneg_of_ae (hV₀.mono fun _ hx => mul_nonneg hx (sq_nonneg _))
  have hS := pow_le_pow_left₀ (abs_nonneg _) (hAbs.trans (mul_le_mul_of_nonneg_left hCS ha)) 2
  dsimp only [a] at hS
  simp only [sq_abs,mul_pow,Real.sq_sqrt hm,Real.sq_sqrt hM,Real.sq_sqrt hE] at hS
  exact hS.trans_eq (by change _ = m*κ^2*M*E; ring)

/-- The additional vector source of the positive perturbation has the
original one-time divergence dual norm and the (s q \kappa^2) prefactor. -/
theorem actual_perturbation_current_extra_dual (hn : 0 < n)
    {ρ V U : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (hV : Continuous V) (hU : ContDiff ℝ ∞ U) {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0)
    {s l q κ : ℝ} (hs : 0 < s) (hl : 0 < l) (hq : 0 ≤ q) (hκ : 0 ≤ κ)
    (hVpos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t (fun y => ρ y*V y) x) ≤ s*q) :
    let N := fun x => ⟪A x (gradS U x),gradS U x⟫_ℝ
    let W := fun x => A x (gradS U x)
    (∫ x, ⟪(ρ x*κ*V x) • W x,Y x⟫_ℝ ∂round n)^2 ≤
      κ^2*(s*q/(1-Real.exp (-1)))*(∫ x,V x*N x ∂weighted ρ)*
        (∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n) := by
  let W := fun x => A x (gradS U x)
  let N := fun x => ⟪W x,gradS U x⟫_ℝ
  let τ := weighted ρ
  let _ : IsProbabilityMeasure τ := h.2.2.1.1
  have hτ : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt n := h.2.2.1.2.1
  have hu := (contDiff_gradS hU).continuous
  have hW : Continuous W := h.2.1.continuous.clm_apply hu
  have hN : Continuous N := hW.inner hu
  let M := ∫ x,V x*N x ∂τ
  let T := ∫ x,V x*‖Y x‖^2 ∂τ
  let Q := ∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n
  let D := s*q/(1-Real.exp (-1))
  have hn₀ : ∀ᵐ x ∂τ, 0 ≤ N x := hτ.mono fun x hx => (h.2.2.2 x hx).2.1.2.2.1 _
  have hP := weighted_positive_extra_pair_sq τ hτ hV hN hW hY.continuous
    (hτ.mono hVpos) hn₀ (m := 1) (by norm_num) hκ (hτ.mono fun x hx => by
      rw [one_mul]
      exact actual_stress_image_normSq_le (h.2.2.2 x hx).2.1)
  change (∫ x, κ*V x*⟪W x,Y x⟫_ℝ ∂τ)^2 ≤ 1*κ^2*M*T at hP
  rw [weighted_integral_eq_mul h (fun x => κ*V x*⟪W x,Y x⟫_ℝ),one_mul] at hP
  have hI : (∫ x,⟪(ρ x*κ*V x) • W x,Y x⟫_ℝ ∂round n) =
      ∫ x,ρ x*(κ*V x*⟪W x,Y x⟫_ℝ) ∂round n := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change ⟪(ρ x*κ*V x) • W x,Y x⟫_ℝ = _
      rw [real_inner_smul_left]
      ring
  have hρPos := (round_support n).mono fun x hx => (h.2.2.2 x hx).1.le
  have hTrace := actual_round_weighted_positive_trace_vector hn h.1.continuous hV hY hTan hl
    (mul_nonneg hs.le hq) hρPos ((round_support n).mono hVpos) hFirst
  have hTrace' : T ≤ D*Q := by simpa only [T,D,Q,mul_comm (V _)] using hTrace
  have hM : 0 ≤ M := integral_nonneg_of_ae ((hτ.and hn₀).mono fun x hx => mul_nonneg (hVpos x hx.1) hx.2)
  change _ ≤ κ^2*D*M*Q
  rw [hI]
  exact hP.trans ((mul_le_mul_of_nonneg_left hTrace' (mul_nonneg (sq_nonneg _) hM)).trans_eq (by ring))

end YauGap.Recovery
