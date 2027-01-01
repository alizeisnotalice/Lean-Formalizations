module

public import Gap.Recovery.ActualRecoveryM27LocalWedge
public import Gap.Angular.WeakHessianCurlBand
public import Gap.Recovery.WeakNormalCurlPairing

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal ContDiff InnerProductSpace

variable {n : ℕ}

/-- The actual normal correction primitive uses only the corrected
tensor energy on the literal support of the outer eta window. -/
theorem actual_recovery_localized_corrected_mass (hn : 0<n)
    {η : Amb n→ℝ} {Z : Amb n→End n} (hηm : Measurable η)
    (hηB : ∀ᵐ x ∂round n,η x∈Icc (0:ℝ) 1) (hZ : Continuous Z)
    {P : smoothTensorLTwoSpace n}
    (hP : (P : Lp (TensorCoordinates n) 2 (round n))=ᵐ[round n]
      fun x=>η x • Geometry.tensorCoordinates (Z x)) :
    ‖P‖≤Real.sqrt (∫ x in {x|η x≠0},hsSq (Z x) ∂round n) := by
  let S := {x|η x≠0}
  have hS : MeasurableSet S := (measurableSet_eq_fun hηm measurable_const).compl
  have hI : Integrable (fun x=>hsSq (Z x)) (round n) :=
    (isotropic_round_stress hn).integrable ((Geometry.tensorCoordinates.toContinuousLinearMap.continuous.comp hZ).norm.pow 2)
  have hN : ‖P‖^2≤∫ x in S,hsSq (Z x) ∂round n := by
    change ‖(P : Lp (TensorCoordinates n) 2 (round n))‖^2≤_
    rw [hilbert_Lp_normSq,← integral_indicator hS]
    apply integral_mono_ae ((Lp.memLp (P : Lp (TensorCoordinates n) 2 (round n))).integrable_norm_pow (by norm_num))
      (hI.indicator hS)
    filter_upwards [hP,hηB] with x hx hy
    change ‖(P : Lp (TensorCoordinates n) 2 (round n)) x‖^2≤S.indicator (fun x=>hsSq (Z x)) x
    rw [hx,norm_smul,mul_pow,Real.norm_eq_abs,abs_of_nonneg hy.1]
    by_cases hxs : x∈S
    · rw [indicator_of_mem hxs]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hy.1 hy.2)
    · have hz : η x=0 := not_ne_iff.mp hxs
      rw [hz,zero_pow (by norm_num),zero_mul,indicator_of_notMem hxs]
  calc
    ‖P‖=Real.sqrt (‖P‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _≤_ := Real.sqrt_le_sqrt hN

/-- Actual spherical curvature on eta's support, using only the local
gradient mass in the original M:27 overlap region. -/
theorem actual_recovery_M27_supported_curvature (hn : 2≤n)
    {η f : Amb n→ℝ} (hηm : Measurable η)
    (hηB : ∀ᵐ x ∂round n,η x∈Icc (0:ℝ) 1)
    (hf : ContDiff ℝ ∞ f)
    {Y : Amb n→RankThree n} (hY : Continuous Y) (s : ℝ) (hs : 0≤s) :
    |∫ x,s*η x*⟪Y x,(-(n:ℝ)⁻¹) • Geometry.wedgeRankThree (gradS f x) (proj x)⟫_ℝ ∂round n|≤
      2*s*Real.sqrt (∫ x in {x|η x≠0},‖gradS f x‖^2 ∂round n)*
      Real.sqrt (∫ x,‖Y x‖^2 ∂round n) := by
  let S := {x|η x≠0}
  let y := smoothGraphMap n ⟨f,hf⟩
  let μ := round n
  have hS : MeasurableSet S := (measurableSet_eq_fun hηm measurable_const).compl
  have hηB' : ∀ᵐ x ∂μ.restrict S, |η x|≤1 :=
    ae_restrict_of_ae (hηB.mono fun x hx=>by rw [abs_of_nonneg hx.1]; exact hx.2)
  have hA := round_weak_hessian_curl_local_cost hn y hY S
    hηm.aestronglyMeasurable (by norm_num : (0:ℝ)≤1) hηB'
  have hGrad : roundH2Gradient y=ᵐ[μ] gradS f :=
    (memLp_roundSupport (round_support n) (contDiff_gradS hf).continuous).coeFn_toLp
  let C x := (-(n:ℝ)⁻¹) • Geometry.wedgeRankThree (gradS f x) (proj x)
  have hLocal : (∫ x,η x*⟪Y x,C x⟫_ℝ ∂μ)=
      ∫ x in S,η x*⟪Y x,C x⟫_ℝ ∂μ := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [show η x=0 from not_ne_iff.mp hx,zero_mul]
  have hEq : (fun x=>η x*⟪Y x,C x⟫_ℝ)=ᵐ[μ.restrict S]
      (fun x=>η x*⟪(-(n:ℝ)⁻¹) • Geometry.wedgeRankThree (roundH2Gradient y x) (proj x),Y x⟫_ℝ) := by
    filter_upwards [ae_restrict_of_ae (s:=S) hGrad] with x hx
    unfold C; rw [hx,real_inner_comm]
  have hE : (∫ x in S,‖roundH2Gradient y x‖^2 ∂μ)=∫ x in S,‖gradS f x‖^2 ∂μ :=
    integral_congr_ae ((ae_restrict_of_ae (s:=S) hGrad).mono fun x hx=>congrArg (fun d : Amb n =>‖d‖^2) hx)
  have hMass : (∫ x in S,‖Y x‖^2 ∂μ)≤∫ x,‖Y x‖^2 ∂μ :=
    setIntegral_le_integral (memLp_roundSupport (round_support n) hY |>.integrable_norm_pow (p:=2) (by norm_num))
      (ae_of_all _ fun _=>sq_nonneg _)
  have h : |∫ x in S,η x*⟪Y x,C x⟫_ℝ ∂μ|≤
      2*Real.sqrt (∫ x in S,‖gradS f x‖^2 ∂μ)*Real.sqrt (∫ x,‖Y x‖^2 ∂μ) := by
    rw [integral_congr_ae hEq]
    change |∫ x in S,η x*⟪(-(n:ℝ)⁻¹) • Geometry.wedgeRankThree (roundH2Gradient y x) (proj x),Y x⟫_ℝ ∂μ|≤_
    rw [← hE]
    simpa only [one_mul,mul_one] using hA.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hMass) (by positivity : 0≤2*1*Real.sqrt (∫ x in S,‖roundH2Gradient y x‖^2 ∂μ)))
  change |∫ x,s*η x*⟪Y x,C x⟫_ℝ ∂μ|≤_
  simp_rw [mul_assoc s]
  rw [integral_const_mul,abs_mul,abs_of_nonneg hs,hLocal]
  exact (mul_le_mul_of_nonneg_left h hs).trans_eq (by ring)

end YauGap.Recovery
