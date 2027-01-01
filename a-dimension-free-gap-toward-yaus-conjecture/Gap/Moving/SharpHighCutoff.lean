module

public import Gap.Moving.HighCutoff

@[expose] public noncomputable section

open Filter Set MeasureTheory Metric
open scoped ContDiff Topology NNReal

namespace YauGap.Moving

/-- The omitted part of the cutoff for the precise interval ([m,2m]). -/
def sharpHighScalarCutoff (m z : ℝ) : ℝ :=
  if 0 < z then Real.smoothTransition (Real.log (z/m)/Real.log 2) else 0

theorem sharpHighScalarCutoff_low {m z : ℝ} (hm : 0 < m) (hz : z ≤ m) :
    sharpHighScalarCutoff m z = 0 := by
  unfold sharpHighScalarCutoff
  split_ifs with hp
  · exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos (div_pos hp hm).le ((div_le_one hm).mpr hz)) (Real.log_pos (by norm_num : (1:ℝ)<2)).le)
  · rfl

theorem sharpHighScalarCutoff_high {m z : ℝ} (hm : 0 < m) (hz : 2*m ≤ z) :
    sharpHighScalarCutoff m z = 1 := by
  have hp : 0 < z := (mul_pos (by norm_num) hm).trans_le hz
  rw [sharpHighScalarCutoff,ite_eq_left hp]
  apply Real.smoothTransition.one_of_one_le
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr (by
    simpa only [one_mul] using Real.log_le_log (by norm_num : (0:ℝ)<2) ((le_div_iff₀ hm).mpr hz))

theorem sharpHighScalarCutoff_mem_Icc (m z : ℝ) : sharpHighScalarCutoff m z ∈ Icc (0:ℝ) 1 := by
  unfold sharpHighScalarCutoff
  split_ifs
  · exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem sharpHighScalarCutoff_smooth {m : ℝ} (hm : 0 < m) :
    ContDiff ℝ ∞ (sharpHighScalarCutoff m) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : 0 < z
  · have hL : ContDiffAt ℝ ∞ (fun r : ℝ => Real.log (r/m)/Real.log 2) z :=
      (((contDiff_id.div_const m).contDiffAt.log (div_ne_zero hz.ne' hm.ne')).div_const _)
    apply (Real.smoothTransition.contDiff.contDiffAt.comp z hL).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hz] with r hr
    exact ite_eq_left hr
  · have hz' := (le_of_not_gt hz).trans_lt hm
    have h : ContDiffAt ℝ ∞ (fun _ : ℝ => (0:ℝ)) z := contDiff_const.contDiffAt
    apply h.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hz'] with r hr
    exact sharpHighScalarCutoff_low hm hr.le

/-- Ambient-smooth cutoff with the exact thresholds in §7. -/
def sharpHighMovingCutoff {n : ℕ} (s t : ℝ) (v : Amb n → ℝ) : Amb n → ℝ :=
  sharpHighScalarCutoff (s/(t^18)) ∘ v

theorem sharpHighMovingCutoff_smooth {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {v : Amb n → ℝ} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (sharpHighMovingCutoff s t v) :=
  (sharpHighScalarCutoff_smooth (div_pos hs (pow_pos ht _))).comp hv

theorem sharpHighMovingCutoff_low {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {v : Amb n → ℝ} {x : Amb n} (h : v x/s ≤ (t^18)⁻¹) :
    sharpHighMovingCutoff s t v x = 0 :=
  sharpHighScalarCutoff_low (div_pos hs (pow_pos ht _))
    (((div_le_iff₀ hs).mp h).trans_eq (by ring))

theorem sharpHighMovingCutoff_high {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {v : Amb n → ℝ} {x : Amb n} (h : 2*(t^18)⁻¹ ≤ v x/s) :
    sharpHighMovingCutoff s t v x = 1 :=
  sharpHighScalarCutoff_high (div_pos hs (pow_pos ht _))
    (((le_div_iff₀ hs).mp h).trans_eq' (by ring))

/-- The actual cutoff gradient carries only the fixed (log 2) factor
from the chosen transition interval. -/
theorem actual_sharpHighMovingCutoff_grad {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32)
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q) t
    ‖gradS (sharpHighMovingCutoff s t v) x‖ ≤ (68*(D:ℝ)/Real.log 2)/Real.sqrt t := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q) t
  let m := s/t^18
  let g := fun y => (Real.log (v y)-Real.log m)/Real.log 2
  let F := Real.smoothTransition ∘ g
  have hm : 0 < m := div_pos hs (pow_pos ht _)
  have hlog := actual_moving_log_scale hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx
  have hV := (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht
    (by linarith only [ht,htU]) hx).2.2.1
  have hF : sharpHighMovingCutoff s t v =ᶠ[𝓝 x] F := by
    filter_upwards [hV.continuous.continuousAt.eventually (lt_mem_nhds hlog.1)] with y hy
    change (if 0 < v y then Real.smoothTransition (Real.log (v y/m)/Real.log 2) else 0) = _
    rw [ite_eq_left hy, Real.log_div hy.ne' hm.ne']
    rfl
  have hL : DifferentiableAt ℝ (Real.log ∘ v) x :=
    ((hV x).log hlog.1.ne')
  have hg : HasFDerivAt g ((Real.log 2)⁻¹ • fderiv ℝ (Real.log ∘ v) x) x := by
    have hd := (hL.hasFDerivAt.sub_const (Real.log m)).const_smul (Real.log 2)⁻¹
    have he : g = (Real.log 2)⁻¹ • (fun y => (Real.log ∘ v) y-Real.log m) := by
      funext y
      change (Real.log (v y)-Real.log m)/Real.log 2 = (Real.log 2)⁻¹*(Real.log (v y)-Real.log m)
      ring
    rw [he]
    exact hd
  have hS : DifferentiableAt ℝ Real.smoothTransition (g x) :=
    (show ContDiff ℝ 1 Real.smoothTransition from Real.smoothTransition.contDiff).differentiable one_ne_zero _
  have hD' := (hS.hasDerivAt.comp_hasFDerivAt x hg).congr_of_eventuallyEq hF
  have hEq : gradS (sharpHighMovingCutoff s t v) x =
      (deriv Real.smoothTransition (g x)*(Real.log 2)⁻¹) • gradS (Real.log ∘ v) x := by
    unfold gradS gradient
    rw [hD'.fderiv,smul_smul,map_smul,map_smul]
  change ‖gradS (sharpHighMovingCutoff s t v) x‖ ≤ _
  rw [hEq,norm_smul,norm_mul,Real.norm_eq_abs (deriv _ _),Real.norm_eq_abs ((Real.log 2)⁻¹),abs_of_nonneg (inv_nonneg.mpr (Real.log_pos (by norm_num)).le)]
  have hB : |deriv Real.smoothTransition (g x)| ≤ D := by
    simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀ := g x) hD
  have hL₁ := mul_le_mul_of_nonneg_right hB (inv_nonneg.mpr (Real.log_pos (by norm_num : (1:ℝ)<2)).le)
  exact (mul_le_mul hL₁ hlog.2.2.1 (norm_nonneg _) (by positivity)).trans_eq (by ring)

end YauGap.Moving
