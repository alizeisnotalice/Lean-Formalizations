module

public import Gap.Selection.MovingHeatLevel
public import Gap.Angular.ActualSingleCurlTrajectory
public import Gap.Moving.ActualLogTimeDrift
public import Gap.Moving.LogBandLength
public import Gap.Moving.SmoothLogApprox

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Endpoint YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
private theorem single_scale_log_certificate (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {r : ℝ} (hr : 0 < r) (hrU : 2*r ≤ ε^2/32) :
    ∃ g : Amb n → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, ‖x‖ = Real.sqrt n →
      |(Real.log (movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q) r x)-Real.log s)-g x| ≤ 1 ∧ ‖gradS g x‖ ≤ 174/Real.sqrt r := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q) r
  let S := sphere (0 : Amb n) (Real.sqrt n)
  have hrU' : r ≤ ε^2/32 := by linarith only [hr,hrU]
  have hSp (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :=
    actual_spatial_moving_scale hn p h hs hε hb hM u q hq hq₀ hu hr hrU' hy
  obtain ⟨x,hx⟩ := (round_support n).exists
  have hS : S.Nonempty := ⟨x,(mem_sphere_zero_iff_norm).2 hx⟩
  have hv : Continuous v := (hSp x hx).2.2.1.continuous
  obtain ⟨y₀,hy₀,hmin⟩ := (isCompact_sphere (0 : Amb n) _).exists_isMinOn hS hv.continuousOn
  let m := v y₀
  have hm : 0 < m := (actual_temporal_moving_scale hn p h hs hε hb hM u q hq hq₀ hu hr hrU
    (show ‖y₀‖ = Real.sqrt n by simpa only [S,mem_sphere,dist_zero_right] using hy₀)).1
  have hmp (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : m ≤ v y := hmin
    (by simpa only [S,mem_sphere,dist_zero_right] using hy)
  obtain ⟨G,hG,hjg⟩ := exists_smooth_log_approx hn hr hm (v := v) hmp
    (fun y hy => (hSp y hy).1) (fun y hy => (hSp y hy).2.1)
    (fun _ hd => actual_scale_smooth_approx hn p h (b := b) hs hε hM u q hq hu hr hrU' hd) zero_lt_one
  refine ⟨fun x => G x - Real.log s,hG.sub contDiff_const,fun y hy => ⟨?_,?_⟩⟩
  · convert (hjg y hy).1 using 2
    ring
  · have he : gradS (fun x => G x - Real.log s) y = gradS G y := by
      unfold gradS gradient
      rw [show (fun x => G x - Real.log s) = G - (fun _ => Real.log s) by rfl]
      rw [fderiv_sub (hG.differentiable (by simp) y) (differentiableAt_const (Real.log s)),fderiv_const_apply]
      simp
    rw [he]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [div_pow,Real.sq_sqrt hr.le]
    exact (hjg y hy).2.1.trans (div_le_div_of_nonneg_right (by norm_num) hr.le)

private theorem single_scale_log_occupation (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {T : ℝ} (hTU : 2*T ≤ ε^2/32) (j : ℤ) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
    volume {r : ℝ | Real.exp r ≤ T ∧
      (j:ℝ)*Real.log 2 ≤ Real.log (movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q) (Real.exp r) x)-Real.log s ∧
      Real.log (movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q) (Real.exp r) x)-Real.log s < ((j:ℝ)+1)*Real.log 2} ≤
    ENNReal.ofReal (8*Real.log 2+Real.log (2^53)/48) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let c₀ := Real.exp ((j:ℝ)*Real.log 2)
  let C₀ := Real.exp (((j:ℝ)+1)*Real.log 2)
  have hc : 0 < c₀ := Real.exp_pos _
  have hC : 0 < C₀ := Real.exp_pos _
  have hCC : C₀ = 2*c₀ := by
    unfold C₀ c₀
    rw [add_mul,one_mul,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2),mul_comm]
  have hCC' : c₀ ≤ C₀ := by
    rw [hCC]
    linarith only [hc]
  have hh := actual_log_band_length hn p h hs hε hb hM u q hq hq₀ hu hc hCC' hTU hx
  let S := {a : ℝ | Real.exp a ≤ T ∧
      (j:ℝ)*Real.log 2 ≤ Real.log (v (Real.exp a) x)-Real.log s ∧
      Real.log (v (Real.exp a) x)-Real.log s < ((j:ℝ)+1)*Real.log 2}
  change volume S ≤ _
  have hSub : S ⊆ {a : ℝ | Real.exp a ≤ T ∧ c₀*s ≤ v (Real.exp a) x ∧ v (Real.exp a) x ≤ C₀*s} := by
    intro a ha
    have ht : 0 < Real.exp a := Real.exp_pos _
    have htU : 2*Real.exp a ≤ ε^2/32 := by linarith only [ha.1,hTU]
    have hv : 0 < v (Real.exp a) x :=
      (actual_temporal_moving_scale hn p h hs hε hb hM u q hq hq₀ hu ht htU hx).1
    have hV := Real.exp_log hv
    have hS := Real.exp_log hs
    have h₁ := Real.exp_le_exp.mpr ha.2.1
    have h₂ := Real.exp_le_exp.mpr ha.2.2.le
    rw [Real.exp_sub,hV,hS] at h₁ h₂
    exact ⟨ha.1,(le_div_iff₀ hs).1 h₁,(div_le_iff₀ hs).1 h₂⟩
  change volume {a : ℝ | Real.exp a ≤ T ∧ c₀*s ≤ v (Real.exp a) x ∧ v (Real.exp a) x ≤ C₀*s}
    ≤ ENNReal.ofReal (8*Real.log (C₀/c₀)+Real.log ((2^52)*C₀/c₀)/48) at hh
  rw [hCC,show 2*c₀/c₀ = 2 by field_simp [hc.ne'],
    show (2:ℝ)^52*(2*c₀)/c₀ = 2^53 by rw [pow_succ]; field_simp [hc.ne']] at hh
  rw [hCC] at hSub
  exact (measure_mono hSub).trans hh

/-- The physical logarithmic level for the original single-obstacle
scale. It agrees with the actual scale throughout the heat range. -/
def actualSingleMovingHeatLevel (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0) : MovingHeatLevel n where
  limit := ε^2/32
  level t x := Real.log (if t ∈ Ioo 0 (ε^2/32) then
    movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q) t x else 0)-Real.log s
  measurable_level := (Real.measurable_log.comp (actual_single_scale_strip_borel hn p h (b := b) hs hε hM u q hq hu)).sub measurable_const
  approx := fun r hr hrU ↦ by
    have hI : r ∈ Ioo 0 (ε^2/32) := ⟨hr,by linarith only [hr,hrU]⟩
    simp only [if_pos hI]
    exact single_scale_log_certificate hn p h hs hε hb hM u q hq hq₀ hu hr hrU
  drift := fun t ht r htr hrU x hx ↦ by
    have hr := ht.trans_le htr
    have htI : t ∈ Ioo 0 (ε^2/32) := ⟨ht,by linarith only [ht,htr,hrU]⟩
    have hrI : r ∈ Ioo 0 (ε^2/32) := ⟨hr,by linarith only [hr,hrU]⟩
    simp only [if_pos htI,if_pos hrI]
    obtain ⟨h₁,h₂⟩ := actual_log_scale_time_drift hn p h hs hε hb hM u q hq hq₀ hu ht htr hrU hx
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  occupation := fun T hT j x hx ↦ by
    refine (measure_mono (t := {r : ℝ | Real.exp r ≤ T ∧ _}) ?_).trans
      (single_scale_log_occupation hn p h hs hε hb hM u q hq hq₀ hu hT j x hx)
    intro r hr
    have hr' : Real.exp r ≤ T := hr.1
    have ht := Real.exp_pos r
    have hI : Real.exp r ∈ Ioo 0 (ε^2/32) := ⟨ht,by linarith only [ht,hr',hT]⟩
    simpa only [Set.mem_setOf_eq,if_pos hI] using hr

end YauGap.Selection
