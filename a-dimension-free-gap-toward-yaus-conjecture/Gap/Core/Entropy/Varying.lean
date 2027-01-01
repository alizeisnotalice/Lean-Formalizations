module
public import Gap.Core.Entropy.Powers

/-! # The Gross differential inequality for the spherical heat orbit -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Entropy
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Endpoint
variable {n : ℕ} {f : Amb n → ℝ} {x : Amb n} {t : ℝ}

variable {p₀ : ℝ}

theorem exponent_continuous (p₀ : ℝ) : Continuous (heatExponent p₀) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_heatExponent p₀ t).continuousAt

theorem moment_positive (hf : ContinuousOn f (shell n)) (hp : ∀ z ∈ shell n, 0 < f z) (p : ℝ) :
    0 < moment f p := by
  have hc : ContinuousOn (fun z => f z^p) (shell n) :=
    hf.rpow_const fun z hz => Or.inl (hp z hz).ne'
  obtain ⟨z,hz,hm⟩ := (compact_shell n).exists_isMinOn
    (show (shell n).Nonempty from (round_support n).exists) hc
  have hI : (∫ _x, f z ^ p ∂round n) ≤ moment f p :=
    integral_mono_ae (integrable_const _) (shell_integrable hc)
      ((round_support n).mono fun y hy => hm hy)
  simpa using (show 0 < f z^p from Real.rpow_pos_of_pos (hp z hz) p).trans_le
    (show f z ^ p ≤ moment f p from by simpa using hI)

theorem joint_power (hn : 0 < n) (hf : ContDiff ℝ ∞ f) (hp : ∀ z ∈ shell n, 0 < f z)
    {p : ℝ → ℝ} (hc : Continuous p) : Joint (fun r z => U f r z ^ p r) :=
  ContinuousOn.rpow (U_joint hn hf) (hc.comp continuous_fst).continuousOn
    (fun _ h => Or.inl (U_pos hn hf.continuous hp h.1 h.2).ne')

theorem moment_derivative (hn : 0 < n) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ z ∈ shell n, 0 < f z) (p₀ : ℝ) (ht : 0 < t) :
    let p := heatExponent p₀
    HasDerivAt (fun r => moment (U f r) (p r))
      (2*(p t-1)*logMoment (U f t) (p t) -
        p t*(p t-1)*weightedEnergy (U f t) (p t)) t := by
  let p := heatExponent p₀
  let V := U (lapS f)
  let L (r : ℝ) (z : Amb n) := U f r z ^ p r * Real.log (U f r z)
  let B (r : ℝ) (z : Amb n) := U f r z ^ (p r-1)*V r z
  let D (r : ℝ) (z : Amb n) := 2*(p r-1)*L r z + p r*B r z
  have hc : Continuous p := exponent_continuous _
  have hP := joint_power hn hf hp hc
  have hL : Joint L := ContinuousOn.mul hP (U_log_joint hn hf hp)
  have hB : Joint B := ContinuousOn.mul (joint_power hn hf hp (hc.sub continuous_const))
    (U_joint hn (contDiff_lapS hf))
  have hD : Joint D := ContinuousOn.add
    (ContinuousOn.mul ((continuous_const.mul (hc.sub continuous_const)).comp continuous_fst).continuousOn hL)
    (ContinuousOn.mul (hc.comp continuous_fst).continuousOn hB)
  have hd (r : ℝ) (hr : 0 < r) (z : Amb n) (hz : z ∈ shell n) :
      HasDerivAt (fun s => U f s z ^ p s) (D r z) r := by
    convert (U_deriv hn hf hr hz).rpow (hasDerivAt_heatExponent p₀ r)
        (U_pos hn hf.continuous hp hr.le hz) using 1
    unfold D L B p V
    ring
  have he : (∫ z, B t z ∂round n) = -((p t-1)*weightedEnergy (U f t) (p t)) := by
    refine Eq.trans ?_ (physical_power_estimates hn (U_smooth hn hf ht.le)
      (fun _ hz => U_pos hn hf.continuous hp ht.le hz) (p t)).2
    apply integral_congr_ae
    filter_upwards [round_support n] with z hz
    unfold B V
    rw [U_lap hn hf ht.le hz]
  have h := hP.derivative_integral hD hd ht
  have hI : (∫ z, D t z ∂round n) = 2*(p t-1)*logMoment (U f t) (p t) -
      p t*(p t-1)*weightedEnergy (U f t) (p t) := by
    unfold D
    rw [integral_add ((hL.integrable ht.le).const_mul _) ((hB.integrable ht.le).const_mul _),
      integral_const_mul,integral_const_mul,he]
    unfold logMoment L
    ring
  rw [hI] at h
  exact h

theorem smooth_hyper_moment (hn : 0 < n) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ z ∈ shell n, 0 < f z) (hp₀ : 1 < p₀) (ht : 0 ≤ t) :
    moment (U f t) (heatExponent p₀ t) ^ (heatExponent p₀ t)⁻¹ ≤ moment f p₀ ^ p₀⁻¹ := by
  let p := heatExponent p₀
  have h := heat_norm_le_of_log_sobolev hp₀ (fun r => moment (U f r) (p r))
    (fun r => logMoment (U f r) (p r)) (fun r => weightedEnergy (U f r) (p r))
    (fun _ hr => moment_positive ((U_joint hn hf).spatial hr)
      (fun _ hz => U_pos hn hf.continuous hp hr hz) _)
    (joint_power hn hf hp (exponent_continuous p₀)).continuous_integral
    (fun _ hr => moment_derivative hn hf hp p₀ hr)
    (fun r hr => (physical_power_estimates hn (U_smooth hn hf hr.le)
      (fun _ hz => U_pos hn hf.continuous hp hr.le hz) (p r)).1) t ht
  simpa only [U_zero,show p 0 = p₀ by simp [p,heatExponent],p] using! h

end YauGap.Entropy
