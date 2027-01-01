module

public import Gap.Angular.ActualCommonCurlW16
public import Gap.Geometry.CommonPrimitiveUniformM10
public import Gap.Angular.BorelVariableVector
public import Gap.Core.Comparison.LogTime

open MeasureTheory Filter Set InnerProductSpace
open scoped InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Endpoint YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  {Q : CommonPhysicalSources hn p h s ι}

theorem common_W16_logTime_map (hT : 0 < T) :
    logTime T = (volume.restrict {r : ℝ | Real.exp r ≤ T}).map Real.exp := by
  rw [Comparison.logTime_map hT]
  congr 1
  congr 1
  ext r
  exact Real.le_log_iff_exp_le hT

set_option maxHeartbeats 1800000 in
/-- The common central cutoff supplies the true spherical current
as a moving rank-one dual at scale exactly t. -/
theorem common_W16_central_vector (B : Transport.Range Q c C T)
    {g : ℝ → Amb n → ℝ} {d : ℝ → Amb n → Amb n} (hG : ∀ t ∈ Ioc 0 T, VolumeHOne (g t) (d t))
    (hd : Measurable (Function.uncurry d))
    (hS : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s Q.scale t → d t x = 0)
    (hJ : Integrable (fun t ↦ ∫ x,currentFisher A (d t) Q.weight x ∂weighted ρ) (logTime T))
    (hBound : ∀ t ∈ Ioc 0 T, RankOne.DualBound t (fun x ↦ ρ x • A x (d t x))
      (Real.sqrt (Components.traceConstant C*s*(∫ x,currentFisher A (d t) Q.weight x ∂weighted ρ)))) :
    let O := {r : ℝ | Real.exp r ≤ T}
    let ν := volume.restrict O
    ∃ Z : (r : ℝ) → rankThreeSobolevSpace n (Real.exp r),
      (∀ F : SmoothRankThreeFields n, Measurable (fun r ↦ ⟪Z r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ)) ∧
      (∀ r ∈ O, RankThreeDistributionSupported (Z r) {x | ‖x‖ = Real.sqrt n ∧
        |Real.log (Q.scale (Real.exp r) x)-Real.log s| ≤ Components.radius c C}) ∧
      (∀ r ∈ O, RankOne.IsWeakVector hn (Z r)) ∧
      (∀ r ∈ O, ∀ U : RankOne.SmoothTangent n, ⟪Z r,rankThreeSobolevJet n (Real.exp r) (RankOne.smoothEmbed n U)⟫_ℝ =
        ∫ x,⟪ρ x • A x (d (Real.exp r) x),U.val x⟫_ℝ ∂round n) ∧
      MemLp (fun r ↦ ‖Z r‖) 2 ν ∧
      (∫ r,‖Z r‖^2 ∂ν) ≤ 2*Components.traceConstant C*s*
        (∫ t,∫ x,currentFisher A (d t) Q.weight x ∂weighted ρ ∂logTime T) := by
  intro O ν
  let S r := {x : Amb n | ‖x‖ = Real.sqrt n ∧
    |Real.log (Q.scale (Real.exp r) x)-Real.log s| ≤ Components.radius c C}
  let τ := weighted ρ
  let R (r : ℝ) (x : Amb n) := if r ∈ O then ρ x • A x (d (Real.exp r) x) else 0
  let J t := ∫ x,currentFisher A (d t) Q.weight x ∂τ
  let D := Components.traceConstant C*s
  let N r := Real.sqrt (D*J (Real.exp r))
  have hOm : MeasurableSet O := measurableSet_le Real.measurable_exp measurable_const
  have hd' : Measurable (fun z : ℝ×Amb n ↦ d (Real.exp z.1) z.2) :=
    hd.comp ((Real.measurable_exp.comp measurable_fst).prodMk measurable_snd)
  have hev : Continuous (fun w : End n × Amb n ↦ w.1 w.2) := continuous_fst.clm_apply continuous_snd
  have hRm : Measurable (Function.uncurry R) :=
    ((h.1.continuous.measurable.comp measurable_snd).smul
      (hev.measurable.comp ((h.2.1.continuous.measurable.comp measurable_snd).prodMk hd'))).ite
      (hOm.preimage measurable_fst) measurable_const
  have hRi (r : ℝ) : MemLp (R r) 2 (round n) := by
    by_cases hr : r ∈ O
    · simpa only [R,ite_eq_left hr] using round_current_memLp h (hG (Real.exp r) ⟨Real.exp_pos _,hr⟩).2.1
    · have he : R r = 0 := funext fun x ↦ ite_eq_right hr
      rw [he]
      exact MemLp.zero
  have hSupport (r : ℝ) (hr : r ∈ O) : ∀ᵐ x ∂round n, x ∉ S r → (1:ℝ) = 0 ∨ R r x = 0 := by
    have hp := (Measure.absolutelyContinuous_of_le_smul p.le_weighted)
      (hS (Real.exp r) ⟨Real.exp_pos _,hr⟩)
    filter_upwards [round_support n,hp] with x hx hd hxS
    have hOut : x ∉ centralBand c C s Q.scale (Real.exp r) := by
      intro hb
      exact hxS ⟨hx,Components.support_radius B hb⟩
    right
    simp [R,hr,hd hOut]
  have hN (r : ℝ) (_hr : r ∈ O) : 0 ≤ N r := Real.sqrt_nonneg _
  have hBd (r : ℝ) (hr : r ∈ O) : RankOne.DualBound (Real.exp r) (fun x ↦ (1:ℝ) • R r x) (N r) := by
    simpa only [one_smul,R,ite_eq_left hr] using hBound (Real.exp r) ⟨Real.exp_pos _,hr⟩
  obtain ⟨Z,hZN,hZm,hSup,hP,_⟩ := variable_weighted_vector_trajectory hn hRm
    (χ := fun _ _ ↦ 1) measurable_const (fun _ _ ↦ by simp) Real.measurable_exp Real.exp_pos
    hOm hRi hSupport N hN hBd
  have hMeas := rankThree_variable_norm_measurable Real.measurable_exp Real.exp_pos Z hZm
  have hJ₁ : Integrable (fun r ↦ J (Real.exp r)) ν := by
    have hj : Integrable J (ν.map Real.exp) := common_W16_logTime_map B.hT ▸ hJ
    exact (Real.isOpenEmbedding_exp.measurableEmbedding.integrable_map_iff).1 hj
  have hD : 0 ≤ D := mul_nonneg (Components.traceConstant_nonneg (B.hc.le.trans B.hcc)) B.hs.le
  have hJ₀ (t : ℝ) : 0 ≤ J t := integral_nonneg_of_ae (h.2.2.1.2.1.mono fun x hx ↦
    div_nonneg ((h.2.2.2 x hx).2.1.2.2.1 _) ((Q.weight_bounded B.hs.le).1 x))
  have hSq : ∀ᵐ r ∂ν, ‖Z r‖^2 ≤ 2*D*J (Real.exp r) := by
    filter_upwards [ae_restrict_mem hOm] with r hr
    have hu := pow_le_pow_left₀ (norm_nonneg _) (hSup r hr).1 2
    change ‖Z r‖^2 ≤ (Real.sqrt (D*J (Real.exp r))*Real.sqrt 2)^2 at hu
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hD (hJ₀ _)),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hu
    exact hu.trans_eq (by ring)
  have hI := hJ₁.const_mul (2*D)
  have hNI : Integrable (fun r ↦ ‖Z r‖^2) ν := hI.mono' hZN.aestronglyMeasurable
    (hSq.mono fun r hr ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hr)
  refine ⟨Z,hZm,(fun r hr ↦ (hSup r hr).2.1.support_to_rankThree hn (hSup r hr).2.2),
    (fun r hr ↦ (hSup r hr).2.1),?_,(memLp_two_iff_integrable_sq hMeas.aestronglyMeasurable).2 hNI,?_⟩
  · intro r hr U
    simpa only [R,ite_eq_left hr,one_mul] using hP r hr U
  · have he := integral_mono_ae hNI hI hSq
    rw [integral_const_mul,← Real.isOpenEmbedding_exp.measurableEmbedding.integral_map,
      ← common_W16_logTime_map B.hT] at he
    simpa only [D,← mul_assoc] using he

end YauGap.Geometry
