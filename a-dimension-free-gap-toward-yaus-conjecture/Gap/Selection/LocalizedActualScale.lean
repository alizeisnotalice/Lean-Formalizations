module

public import Gap.Moving.ActualLogDisplacement
public import Gap.Moving.ActualLogTimeDrift

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

/-- Smooth level certificate for the actual positive scale, with a fixed
dimension-independent derivative bound and arbitrary approximation error. -/
theorem actual_scale_log_certificate {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {T : ℝ} (hT : 0 < T) (hTU : 2*T ≤ ε^2/32) {e : ℝ} (he : 0 < e) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q) T
    ∃ g : Amb n → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, ‖x‖ = Real.sqrt n →
      |Real.log (v x)-g x| ≤ e ∧ ‖gradS g x‖ ≤ 174/Real.sqrt T := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q) T
  let S := sphere (0 : Amb n) (Real.sqrt n)
  have hTU' : T ≤ ε^2/32 := by linarith only [hT,hTU]
  have hSp (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :=
    actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu hT hTU' hy
  obtain ⟨x,hx'⟩ := (round_support n).exists
  have hS : S.Nonempty := ⟨x, (mem_sphere_zero_iff_norm).2 hx'⟩
  have hv : Continuous v := (hSp x hx').2.2.1.continuous
  obtain ⟨y₀,hy₀,hmin⟩ := (isCompact_sphere (0 : Amb n) _).exists_isMinOn hS hv.continuousOn
  let m := v y₀
  have hm : 0 < m := (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu hT hTU
    (show ‖y₀‖ = Real.sqrt n by simpa only [S,mem_sphere,dist_zero_right] using hy₀)).1
  have hmp (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : m ≤ v y := hmin
    (by simpa only [S,mem_sphere,dist_zero_right] using hy)
  obtain ⟨g,hg,hjg⟩ := exists_smooth_log_approx hn hT hm (v := v) hmp
    (fun y hy => (hSp y hy).1) (fun y hy => (hSp y hy).2.1)
    (fun d hd => actual_scale_smooth_approx hn p pair (b := b) hs hε hM u q hq hu hT hTU' hd) he
  refine ⟨g,hg,fun y hy => ⟨(hjg y hy).1,?_⟩⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [div_pow,Real.sq_sqrt hT.le]
  exact (hjg y hy).2.1.trans (div_le_div_of_nonneg_right (by norm_num) hT.le)

/-- Explicit signed movement of the two band edges. This is where the
same (48+96) log-time padding enters for either band orientation. -/
theorem log_level_separation {low high low' high' u v B e : ℝ}
    (hlo : low' - low ≤ 96*u) (hhi : -48*u ≤ high' - high)
    (h₁ : low ≤ B) (h₂ : v-B ≤ high)
    {x y : ℝ} (hx : |high'-x| ≤ e) (hy : |low'-y| ≤ e) :
    y ≤ B+96*u+e ∧ B+96*u+e+(v-2*B-144*u-2*e) ≤ x := by
  have hx' := (abs_le.mp hx).2
  have hy' := (abs_le.mp hy).1
  constructor <;> linarith only [hlo,hhi,h₁,h₂,hx',hy']

theorem gradS_neg_level {n : ℕ} (g : Amb n → ℝ) (x : Amb n) :
    gradS (fun y => -g y) x = -gradS g x := by
  have hd : fderiv ℝ (fun y => -g y) x = -fderiv ℝ g x := fderiv_neg (f := g) (x := x)
  unfold gradS gradient
  rw [hd,map_neg,map_neg]

/-- Transfer central and shifted dyadic levels to a later time, including
both signs of the shifted level and the error in the smooth certificate. -/
theorem actual_moving_level_separation {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {t r : ℝ} (ht : 0 < t) (htr : t ≤ r) (hrU : 2*r ≤ ε^2/32)
    (B j : ℝ) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let p₀ := Real.log s
    let d := |j|-2*B-144*Real.log (r/t)-2
    ∃ (g : Amb n → ℝ) (a : ℝ), ContDiff ℝ ∞ g ∧
      (∀ x, ‖x‖ = Real.sqrt n → ‖gradS g x‖ ≤ 174/Real.sqrt r) ∧
      (∀ x, ‖x‖ = Real.sqrt n → |Real.log (v t x)-p₀| ≤ B → g x ≤ a) ∧
      (∀ x, ‖x‖ = Real.sqrt n → |Real.log (v t x)-p₀-j| ≤ B → a+d ≤ g x) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let p₀ := Real.log s
  let L := Real.log (r/t)
  let d := |j|-2*B-144*L-2
  have hr : 0 < r := ht.trans_le htr
  obtain ⟨g,hg,hD⟩ := actual_scale_log_certificate hn p pair hs hε hb hM u q hq hq₀ hu hr hrU
    (show 0 < (1:ℝ) by norm_num)
  have hDrift (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      -48*L ≤ Real.log (v r x)-Real.log (v t x) ∧ Real.log (v r x)-Real.log (v t x) ≤ 96*L :=
    actual_log_scale_time_drift hn p pair hs hε hb hM u q hq hq₀ hu ht htr hrU hx
  by_cases hj : 0 ≤ j
  · refine ⟨g,p₀+B+96*L+1,hg,fun x hx => (hD x hx).2,?_,?_⟩
    · intro x hx hB
      have h₁ := (abs_le.mp hB).2
      have h₂ := (abs_le.mp (hD x hx).1).1
      exact (show g x ≤ p₀+B+96*L+1 by linarith only [h₁,h₂,(hDrift x hx).2])
    · intro x hx hB
      have h₁ := (abs_le.mp hB).1
      have h₂ := (abs_le.mp (hD x hx).1).2
      change p₀+B+96*L+1+d ≤ g x
      dsimp only [d]
      rw [abs_of_nonneg hj]
      linarith only [h₁,h₂,(hDrift x hx).1]
  · refine ⟨fun x => -g x,-p₀+B+48*L+1,hg.neg,?_,?_,?_⟩
    · intro x hx
      rw [gradS_neg_level,norm_neg]
      exact (hD x hx).2
    · intro x hx hB
      have h₁ := (abs_le.mp hB).1
      have h₂ := (abs_le.mp (hD x hx).1).2
      exact (show -g x ≤ -p₀+B+48*L+1 by linarith only [h₁,h₂,(hDrift x hx).1])
    · intro x hx hB
      have h₁ := (abs_le.mp hB).2
      have h₂ := (abs_le.mp (hD x hx).1).1
      change -p₀+B+48*L+1+d ≤ -g x
      dsimp only [d]
      rw [abs_of_neg (lt_of_not_ge hj)]
      linarith only [h₁,h₂,(hDrift x hx).2]

end YauGap.Selection
