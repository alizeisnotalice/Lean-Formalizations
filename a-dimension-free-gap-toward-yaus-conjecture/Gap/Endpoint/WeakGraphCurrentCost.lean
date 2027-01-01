module

public import Gap.Endpoint.WeakGraphCurrentMultiplier
public import Gap.Endpoint.ProjectionDual

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

private theorem supported_inner_cost {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] {μ : Measure X}
    (Z T : Lp V 2 μ) (S : Set X) (hS : MeasurableSet S)
    (hSupp : ∀ᵐ x ∂μ, x ∉ S → T x = 0) :
    |∫ x,⟪Z x,T x⟫_ℝ ∂μ| ≤ Real.sqrt (∫ x in S,‖Z x‖^2 ∂μ)*‖T‖ := by
  let ν := μ.restrict S
  let z := ((Lp.memLp Z).mono_measure (Measure.restrict_le_self (s := S))).toLp (Z : X → V)
  let t := ((Lp.memLp T).mono_measure (Measure.restrict_le_self (s := S))).toLp (T : X → V)
  have hz : z =ᵐ[ν] Z := MemLp.coeFn_toLp _
  have ht : t =ᵐ[ν] T := MemLp.coeFn_toLp _
  have he : (∫ x,⟪Z x,T x⟫_ℝ ∂μ) = ⟪z,t⟫_ℝ := by
    rw [L2.inner_def]
    calc
      _ = ∫ x,S.indicator (fun y => ⟪Z y,T y⟫_ℝ) x ∂μ := by
        apply integral_congr_ae
        filter_upwards [hSupp] with x hx
        by_cases hxS : x ∈ S
        · rw [Set.indicator_of_mem hxS]
        · rw [Set.indicator_of_notMem hxS,hx hxS,inner_zero_right]
      _ = ∫ x,⟪Z x,T x⟫_ℝ ∂ν := integral_indicator hS
      _ = _ := integral_congr_ae (by filter_upwards [hz,ht] with x hx hy; rw [hx,hy])
  have hzN : ‖z‖ = Real.sqrt (∫ x in S,‖Z x‖^2 ∂μ) := by
    rw [← lp_norm_sq_eq_of_ae _ _ hz,Real.sqrt_sq (norm_nonneg _)]
  have htN : ‖t‖ ≤ ‖T‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [lp_norm_sq_eq_of_ae _ _ ht,lp_norm_sq_eq_of_ae T T EventuallyEq.rfl]
    exact setIntegral_le_integral ((Lp.memLp T).integrable_norm_pow (by norm_num))
      (Eventually.of_forall fun _ => sq_nonneg _)
  rw [he,← hzN]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left htN (norm_nonneg _))

set_option maxHeartbeats 1100000 in
/-- The actual corrected current, tested through a weak multiplier
with a dimension-free gradient cost, has the required dual budget
in terms of its volume corrected tensor mass. -/
theorem weak_graph_current_multiplier_local_cost {n : ℕ} (hn : 0 < n)
    {ρ e m : Amb n → ℝ} {A : Amb n → End n} {de dm : Amb n → Amb n}
    (h : SmoothPair ρ A) {s t B C : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (y : RoundDomain n) (he : VolumeHOne e de)
    (heq : ∀ᵐ x ∂round n, s*roundH2D n y x = ρ x*e x)
    (hm : VolumeHOne m dm) (hmB : ∀ᵐ x ∂round n, |m x| ≤ B)
    (S : Set (Amb n)) (hS : MeasurableSet S)
    (hSupp : ∀ᵐ x ∂round n, x ∉ S → m x=0 ∧ dm x=0)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0)
    (hMul : (∫ x,‖dm x‖^2*‖Y x‖^2 ∂round n) ≤ C*roundFieldCost n t Y) :
    |∫ x, m x*⟪ρ x • A x (de x),Y x⟫_ℝ ∂round n| ≤
      (Real.sqrt (2*(C+B^2))*Real.sqrt (∫ x in S,‖roundGraphCorrectedTensor A h.2.1.continuous s y x‖^2 ∂round n)+
        s*B*Real.sqrt t*Real.sqrt (∫ x in S,‖roundH2Gradient y x‖^2 ∂round n))*
        Real.sqrt (roundFieldCost n t Y) := by
  let μ := round n
  let T x := Geometry.tensorCoordinates ((innerSL ℝ (dm x)).smulRight (Y x)+m x • covD Y x)
  let Y' x := m x • Y x
  let Z := roundGraphCorrectedTensor A h.2.1.continuous s y
  let G := roundH2Gradient y
  let H := roundFieldCost n t Y
  have hh := weak_graph_current_multiplier hn h s y he heq hm hY hTan
  change (∫ x,m x*⟪ρ x • A x (de x),Y x⟫_ℝ ∂μ) =
    (∫ x,⟪Z x,T x⟫_ℝ ∂μ)+s*∫ x,m x*⟪G x,Y x⟫_ℝ ∂μ at hh
  have hYc : Continuous (fun x => ‖Y x‖^2) := hY.continuous.norm.pow 2
  have hD : Continuous (fun x => hsSq (covD Y x)) :=
    ((tensorCoordinatesCLM n).continuous.comp (contDiff_covD hY).continuous).norm.pow 2
  have hD₀ (x : Amb n) : 0 ≤ hsSq (covD Y x) := sq_nonneg _
  have hYI := (isotropic_round_stress hn).integrable hYc
  have hDI := (isotropic_round_stress hn).integrable hD
  have hYE : (∫ x,‖Y x‖^2 ∂μ) ≤ t*H := by
    unfold H roundFieldCost
    rw [integral_add (hYI.const_mul t⁻¹) hDI,integral_const_mul,mul_add,← mul_assoc,
      mul_inv_cancel₀ ht.ne',one_mul]
    exact le_add_of_nonneg_right (mul_nonneg ht.le (integral_nonneg hD₀))
  have hDE : (∫ x,hsSq (covD Y x) ∂μ) ≤ H := by
    unfold H roundFieldCost
    rw [integral_add (hYI.const_mul t⁻¹) hDI,integral_const_mul]
    exact le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr ht.le) (integral_nonneg (fun _ => sq_nonneg _)))
  obtain ⟨M,hM⟩ := norm_ae_bounded_round (round_support n) hYc.continuousOn
  have hMY : Integrable (fun x => ‖dm x‖^2*‖Y x‖^2) μ :=
    (hm.2.1.integrable_norm_pow (p := 2) (by norm_num)).mul_bdd hYc.aestronglyMeasurable hM
  have hPoint : ∀ᵐ x ∂μ, ‖T x‖^2 ≤ 2*(‖dm x‖^2*‖Y x‖^2+B^2*hsSq (covD Y x)) := by
    filter_upwards [hmB] with x hx
    let R := (innerSL ℝ (dm x)).smulRight (Y x)
    let S := m x • covD Y x
    let U := Geometry.tensorCoordinates R
    let V := Geometry.tensorCoordinates S
    have hm' := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hm'
    have hU : ‖U‖^2 = ‖dm x‖^2*‖Y x‖^2 := rank_one_hs_sq (Y x) (dm x)
    have hV : ‖V‖^2 ≤ B^2*hsSq (covD Y x) := by
      change hsSq (m x • covD Y x) ≤ _
      rw [hsSq_smul]
      exact mul_le_mul_of_nonneg_right hm' (hD₀ x)
    have hi := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le U V) 2
    have hp : T x = U+V := map_add _ _ _
    rw [hp]
    nlinarith only [hi,hU,hV,sq_nonneg (‖U‖-‖V‖)]
  have hApp : Continuous (fun p : (Amb n →L[ℝ] TensorCoordinates n) × Amb n => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hRk : AEStronglyMeasurable (fun x => jetRankOne (Y x) (dm x)) μ :=
    hApp.comp_aestronglyMeasurable
      (((continuous_jetRankOne.comp hY.continuous).aestronglyMeasurable).prodMk hm.2.1.aestronglyMeasurable)
  have hSM : AEStronglyMeasurable (fun x => m x • Geometry.tensorCoordinates (covD Y x)) μ :=
    hm.1.aestronglyMeasurable.smul
      (((tensorCoordinatesCLM n).continuous.comp (contDiff_covD hY).continuous).aestronglyMeasurable)
  have hTM : AEStronglyMeasurable T μ := by
    have hEq : T = (fun x => jetRankOne (Y x) (dm x) + m x • Geometry.tensorCoordinates (covD Y x)) := by
      funext x
      dsimp [T,jetRankOne]
      rw [map_add,map_smul]
      rfl
    rw [hEq]
    exact hRk.add hSM
  have hTI : Integrable (fun x => ‖T x‖^2) μ :=
    ((hMY.add (hDI.const_mul (B^2))).const_mul 2).mono' (hTM.norm.pow 2)
      (hPoint.mono fun x hx => by change ‖‖T x‖^2‖ ≤ _; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx)
  have hTL : MemLp T 2 μ := (memLp_two_iff_integrable_sq_norm hTM).mpr hTI
  let TL := hTL.toLp T
  have hZSupp : ∀ᵐ x ∂μ, x ∉ S → TL x = 0 := by
    filter_upwards [hTL.coeFn_toLp,hSupp] with x hx hy hOut
    rw [show TL x=T x from hx]
    obtain ⟨h1,h2⟩ := hy hOut
    simp [T,h1,h2]
  have hZ := supported_inner_cost Z TL S hS hZSupp
  have hZe : (∫ x,⟪Z x,TL x⟫_ℝ ∂μ) = ∫ x,⟪Z x,T x⟫_ℝ ∂μ :=
    integral_congr_ae (hTL.coeFn_toLp.mono fun x hx =>
      congrArg (fun v : TensorCoordinates n => ⟪Z x,v⟫_ℝ) hx)
  rw [hZe] at hZ
  have hTN : ‖TL‖^2 ≤ 2*(C+B^2)*H := by
    rw [lp_norm_sq_eq_of_ae _ _ hTL.coeFn_toLp]
    have hI := integral_mono_ae hTI ((hMY.add (hDI.const_mul (B^2))).const_mul 2) hPoint
    change (∫ x,‖T x‖^2 ∂μ) ≤ ∫ x,2*(‖dm x‖^2*‖Y x‖^2+B^2*hsSq (covD Y x)) ∂μ at hI
    rw [integral_const_mul,integral_add hMY (hDI.const_mul _),integral_const_mul] at hI
    have hM := mul_le_mul_of_nonneg_left hDE (sq_nonneg B)
    change (∫ x,‖dm x‖^2*‖Y x‖^2 ∂μ) ≤ C*H at hMul
    nlinarith only [hI,hM,hMul]
  have hY₂ : MemLp Y 2 μ := memLp_roundSupport (round_support n) hY.continuous
  have hYL : MemLp Y' 2 μ := memLp_round_bdd_smul hm.1.aestronglyMeasurable hY₂ hmB
  let YL := hYL.toLp Y'
  have hGSupp : ∀ᵐ x ∂μ, x ∉ S → YL x = 0 := by
    filter_upwards [hYL.coeFn_toLp,hSupp] with x hx hy hOut
    rw [show YL x=m x • Y x from hx,(hy hOut).1,zero_smul]
  have hG := supported_inner_cost G YL S hS hGSupp
  have hGe : (∫ x,⟪G x,YL x⟫_ℝ ∂μ) = ∫ x,m x*⟪G x,Y x⟫_ℝ ∂μ :=
    integral_congr_ae (hYL.coeFn_toLp.mono fun x hx => by
      change ⟪G x,YL x⟫_ℝ = m x*⟪G x,Y x⟫_ℝ
      rw [show YL x = m x • Y x from hx,real_inner_smul_right])
  rw [hGe] at hG
  have hYN : ‖YL‖^2 ≤ B^2*(t*H) := by
    rw [lp_norm_sq_eq_of_ae _ _ hYL.coeFn_toLp]
    have hI := integral_mono_ae (hYL.integrable_norm_pow (p := 2) (by norm_num))
      (hYI.const_mul (B^2)) (hmB.mono fun x hx => by
        change ‖m x • Y x‖^2 ≤ _
        rw [norm_smul,mul_pow,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 2) (sq_nonneg _))
    change (∫ x,‖Y' x‖^2 ∂μ) ≤ ∫ x,B^2*‖Y x‖^2 ∂μ at hI
    exact (hI.trans_eq (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left hYE (sq_nonneg _))
  have hH : 0 ≤ H := by
    unfold H roundFieldCost
    exact integral_nonneg fun x => add_nonneg (by positivity) (hD₀ x)
  have hTN' := (Real.sqrt_le_sqrt hTN).trans_eq (Real.sqrt_mul (by positivity : 0 ≤ 2*(C+B^2)) _)
  rw [Real.sqrt_sq (norm_nonneg _)] at hTN'
  have hYN' := Real.sqrt_le_sqrt hYN
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hB,Real.sqrt_mul ht.le] at hYN'
  rw [hh]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hs]
  refine (add_le_add (hZ.trans (mul_le_mul_of_nonneg_left hTN' (Real.sqrt_nonneg _)))
    (mul_le_mul_of_nonneg_left (hG.trans
      (mul_le_mul_of_nonneg_left hYN' (Real.sqrt_nonneg _))) hs)).trans_eq ?_
  change _ = (Real.sqrt (2*(C+B^2))*Real.sqrt (∫ x in S,‖Z x‖^2 ∂μ)+
    s*B*Real.sqrt t*Real.sqrt (∫ x in S,‖G x‖^2 ∂μ))*Real.sqrt H
  ring

/-- The global version of the same corrected weak current estimate. -/
theorem weak_graph_current_multiplier_cost {n : ℕ} (hn : 0 < n)
    {ρ e m : Amb n → ℝ} {A : Amb n → End n} {de dm : Amb n → Amb n}
    (h : SmoothPair ρ A) {s t B C : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (y : RoundDomain n) (he : VolumeHOne e de)
    (heq : ∀ᵐ x ∂round n, s*roundH2D n y x = ρ x*e x)
    (hm : VolumeHOne m dm) (hmB : ∀ᵐ x ∂round n, |m x| ≤ B)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0)
    (hMul : (∫ x,‖dm x‖^2*‖Y x‖^2 ∂round n) ≤ C*roundFieldCost n t Y) :
    |∫ x, m x*⟪ρ x • A x (de x),Y x⟫_ℝ ∂round n| ≤
      (Real.sqrt (2*(C+B^2))*‖roundGraphCorrectedTensor A h.2.1.continuous s y‖+
        s*B*Real.sqrt t*‖roundH2Gradient y‖)*Real.sqrt (roundFieldCost n t Y) := by
  have he := weak_graph_current_multiplier_local_cost hn h hs ht hB hC y he heq hm hmB
    Set.univ MeasurableSet.univ (by simp) hY hTan hMul
  simpa only [Measure.restrict_univ,← lp_norm_sq_eq_of_ae _ _ EventuallyEq.rfl,
    Real.sqrt_sq (norm_nonneg _)] using he

end YauGap.Endpoint
