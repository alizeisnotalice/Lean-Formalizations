module
public import Gap.Core.Heat.Flow
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Uniform initial convergence from the exact squared displacement -/

@[expose] public noncomputable section
open MeasureTheory Metric Filter Set
open scoped ContDiff Topology NNReal
namespace YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {x : Amb n} {t : ℝ} {f : Amb n → ℝ}

theorem initial_error_sq (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) (ht : 0 < t)
    (hf : Continuous f) {L : ℝ≥0}
    (hL : LipschitzOnWith L f (closedBall (0 : Amb n) (Real.sqrt n))) :
    (heatApply (kernel n) t f x - f x) ^ 2 ≤
      (L:ℝ)^2 * (2*n * (1 - wave n 1 t)) := by
  let K := kernel n t x
  let D := (∫ y, K y * f y ∂round n) - f x
  have hh := isotropic_round_stress hn
  have hk : Continuous K := (kernel_slice hn ht x).continuous
  have hi : Integrable (fun y => K y * f y) (round n) := hh.integrable (hk.mul hf)
  have hj : Integrable (fun y => K y * dist x y ^ 2) (round n) :=
    hh.integrable (hk.mul ((continuous_const.dist continuous_id).pow 2))
  have hm : (∫ y, 2*D * (K y * f y) - (2*D*f x+D^2) * K y ∂round n) ≤
      ∫ y, (L:ℝ)^2 * (K y * dist x y ^ 2) ∂round n := by
    refine integral_mono_ae ((hi.const_mul _).sub ((hh.integrable hk).const_mul _))
      (hj.const_mul _) ?_
    filter_upwards [round_support n] with y hy
    have hl := hL.dist_le_mul y (by simp [mem_closedBall,hy]) x (by simp [mem_closedBall,hx])
    rw [Real.dist_eq,dist_comm y x] at hl
    have hs := pow_le_pow_left₀ (abs_nonneg _) hl 2
    rw [sq_abs,mul_pow] at hs
    have he : 2*D*f y - (2*D*f x+D^2) ≤ (L:ℝ)^2 * dist x y ^ 2 := by
      linarith only [hs,sq_nonneg (f y - f x - D)]
    change 2*D * (K y * f y) - (2*D*f x+D^2) * K y ≤ (L:ℝ)^2 * (K y * dist x y ^ 2)
    have hp : 0 < K y := kernel_positive hn ht hx hy
    linear_combination (K y) * he
  rw [integral_sub (hi.const_mul _) ((hh.integrable hk).const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, show (∫ y, K y ∂round n) = 1 from kernel_mass hn ht hx,
    kernel_displacement hn ht hx] at hm
  rw [heatApply,ite_eq_right ht.ne']
  change D^2 ≤ _
  unfold D at hm ⊢
  linarith only [hm]

def err (n : ℕ) (L : ℝ≥0) (t : ℝ) := Real.sqrt ((L:ℝ)^2 * (2*n*(1-wave n 1 t)))

theorem initial_error (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) (ht : 0 ≤ t)
    (hf : Continuous f) {L : ℝ≥0}
    (hL : LipschitzOnWith L f (closedBall (0 : Amb n) (Real.sqrt n))) :
    dist (f x) (heatApply (kernel n) t f x) ≤ err n L t := by
  rcases ht.eq_or_lt with he|he
  · subst t
    simp [heatApply,err,wave]
  · rw [dist_comm,Real.dist_eq,err,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (initial_error_sq hn hx he hf hL)

theorem initial_continuous (hn : 0 < n) (hf : ContDiff ℝ ∞ f) (x : Amb n) :
    ContinuousWithinAt (fun q : ℝ × Amb n => heatApply (kernel n) q.1 f q.2)
      (Ici (0:ℝ) ×ˢ {y | ‖y‖ = Real.sqrt n}) (0,x) := by
  let S := Ici (0:ℝ) ×ˢ {y : Amb n | ‖y‖ = Real.sqrt n}
  obtain ⟨L,hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Amb n) (Real.sqrt n)) (isCompact_closedBall _ _)
  have hw : Continuous (wave n 1) :=
    continuous_iff_continuousAt.mpr (fun v => (wave_deriv n 1 v).continuousAt)
  have hc : Continuous (err n L) :=
    (continuous_const.mul (continuous_const.mul (continuous_const.sub hw))).sqrt
  have he : Tendsto (fun q : ℝ × Amb n => err n L q.1) (𝓝[S] (0,x)) (𝓝 0) := by
    have ht : Tendsto (fun q : ℝ × Amb n => err n L q.1) (𝓝[S] (0,x)) (𝓝 (err n L 0)) :=
      (hc.comp continuous_fst).continuousWithinAt
    simpa only [err,wave,mul_zero,Real.exp_zero,sub_self,Real.sqrt_zero] using ht
  have hf' : Tendsto (fun q : ℝ × Amb n => f q.2) (𝓝[S] (0,x)) (𝓝 (f x)) :=
    (hf.continuous.comp continuous_snd).continuousWithinAt
  change Tendsto _ (𝓝[S] (0,x)) (𝓝 (heatApply (kernel n) 0 f x))
  rw [show heatApply (kernel n) 0 f x = f x by simp [heatApply]]
  refine hf'.congr_dist (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds he (.of_forall fun _ => dist_nonneg) ?_)
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact initial_error hn hq.2 hq.1 hf.continuous hL

theorem heat_continuous (hn : 0 < n) (hf : ContDiff ℝ ∞ f) :
    ContinuousOn (fun q : ℝ × Amb n => heatApply (kernel n) q.1 f q.2)
      (Ici (0:ℝ) ×ˢ {y | ‖y‖ = Real.sqrt n}) := by
  rintro ⟨t,x⟩ ⟨ht,_⟩
  change 0 ≤ t at ht
  rcases ht.eq_or_lt with he|he
  · subst t
    exact initial_continuous hn hf x
  · apply ContinuousAt.continuousWithinAt
    refine (flow_continuousAt hn 0 he hf.continuous x).congr ?_
    have ht' : ∀ᶠ q : ℝ × Amb n in 𝓝 (t,x), 0 < q.1 :=
      continuous_fst.continuousAt.eventually (lt_mem_nhds he)
    filter_upwards [ht'] with q hq
    exact congrFun (heatApply_eq hq f).symm _

end YauGap.Heat
