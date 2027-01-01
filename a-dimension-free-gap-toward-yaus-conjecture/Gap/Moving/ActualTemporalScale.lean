module

public import Gap.Moving.ActualScaleInput

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace YauGap.Moving

open YauGap.Heat

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

def actualScaleInput (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {ε : ℝ} (hε : 0 < ε) (b : ℝ) (u q : RoundDomain n) (r : ℝ) (x : Amb n) : ℝ :=
  if 0 < r ∧ r ≤ ε^2/32 then actualMovingDensity hn p h hε b u q r x else 0

theorem actualScaleInput_eq (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {ε : ℝ} (hε : 0 < ε) (b : ℝ) (u q : RoundDomain n) {r : ℝ} {x : Amb n}
    (hr : r ∈ Ioc 0 (ε^2/32)) :
    actualScaleInput hn p h hε b u q r x = actualMovingDensity hn p h hε b u q r x := by
  rw [actualScaleInput, ite_eq_left (show 0 < r ∧ r ≤ ε^2/32 from hr)]

/-- Time bounds in the original saturated scale. The input is the
actual Bellman weight and the weakly differentiable positive correction. -/
theorem actual_temporal_moving_scale (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := fun r => movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h b u q (hε := hε)) r x
    0 < v t ∧
      (-48 ≤ t * deriv (fun r => Real.log (v r)) t ∧
        t * deriv (fun r => Real.log (v r)) t ≤ 96) ∧
      (v t ≤ scaleCeiling s t / (2^52 : ℝ) →
        (1/4 ≤ t * deriv (fun r => Real.log (v r)) t) ∧
        ∀ l ∈ Ioc 0 t,
          stressHeatApply (weighted ρ) (obstacleWeight b (weightedH2Value p u)) l x ≤
            (3/2) * v t / t * (t/l)^(3/4 : ℝ)) := by
  dsimp only
  let U := ε^2/32
  let H := fun r => actualMovingDensity hn p h hε b u q r x
  let d := actualScaleInput hn p h hε b u q
  have htU' : t < U := by dsimp [U]; linarith
  have hHpos (r : ℝ) (hr : 0 < r) : 0 < H r :=
    actualMovingDensity_positive hn p h hs.le hε hM u q hq hq₀ hu hr hx
  have hHder (r : ℝ) (hr : r ∈ Ioc 0 U) :
      DifferentiableAt ℝ H r ∧ -(5/8)*H r/r ≤ deriv H r :=
    (actual_moving_normal_score hn p h hs.le hε hb hM u q hq hu hr.1 hr.2 hx).1
  have hdH (r : ℝ) (hr : r ∈ Ioc 0 U) : d r x = H r :=
    actualScaleInput_eq hn p h hε b u q hr
  have hdpos (r : ℝ) (_hr : 0 < r) : 0 ≤ d r x := by
    by_cases hr : r ∈ Ioc 0 U
    · rw [hdH r hr]
      exact (hHpos r hr.1).le
    · exact le_of_eq (ite_eq_right hr).symm
  have hmc : ContinuousOn H (Ioc 0 U) :=
    fun r hr => (hHder r hr).1.continuousAt.continuousWithinAt
  have hdM : Measurable (fun r => d r x) := by
    have hm := hmc.measurable_piecewise
      (continuous_const (y := (0 : ℝ))).continuousOn measurableSet_Ioc
    exact hm
  have hdC : ContinuousAt (fun r => d r x) t := by
    apply ((hHder t ⟨ht,htU'.le⟩).1.continuousAt).congr
    filter_upwards [lt_mem_nhds ht,gt_mem_nhds htU'] with r hrt hrU
    exact (hdH r ⟨hrt,hrU.le⟩).symm
  have hGrow (a l : ℝ) (ha : 0 < a) (hal : a ≤ l) (hlU : l ≤ U) :
      (l/a)^(3/8 : ℝ) * (a*d a x) ≤ l*d l x := by
    rw [hdH a ⟨ha,hal.trans hlU⟩,hdH l ⟨ha.trans_le hal,hlU⟩]
    exact density_rpow_growth ha hal (fun r hr => hHder r ⟨ha.trans_le hr.1,hr.2.trans hlU⟩)
  have hmono (l : ℝ) (hl : l ∈ Icc t U) : t*d t x ≤ l*d l x := by
    have h₁ : 1 ≤ (l/t)^(3/8 : ℝ) := Real.one_le_rpow ((one_le_div ht).mpr hl.1) (by norm_num)
    exact (le_mul_of_one_le_left (mul_nonneg ht.le (hdpos t ht)) h₁).trans (hGrow t l ht hl.1 hl.2)
  have hgr (z : ℝ) (hz : z ∈ Ioc (1 : ℝ) 2) :
      z^(3/8 : ℝ) * (t*d t x) ≤ (z*t)*d (z*t) x := by
    have he := hGrow t (z*t) ht (by nlinarith only [hz.1,ht])
      ((mul_le_mul_of_nonneg_right hz.2 ht.le).trans htU)
    rwa [mul_div_cancel_right₀ _ ht.ne'] at he
  have hv := movingScale_pos_of_raw hs hdpos hdM ht htU'.le hmono
    (show 0 < d t x from (hdH t ⟨ht,htU'.le⟩).symm ▸ hHpos t ht)
  refine ⟨hv,movingScale_log_speed hs hdpos hdM ht htU' hdC hmono hv, fun he => ⟨?_,?_⟩⟩
  · exact movingScale_active_log_speed hs hdpos hdM ht htU hdC hmono hgr hv he
  · intro l hl
    let v := movingScale s U heatCutoff d t x
    let W := obstacleWeight b (weightedH2Value p u)
    let G := intrinsicAuxiliaryGraph hn p h (pow_pos hε 2) |weightedH2Value p q| l
    let R := auxiliaryQuartic (auxiliaryCorrectionCoeff ε) l p G
    have hV : 0 < v := hv
    have hM₁ : ∀ᵐ y ∂weighted ρ, weightedH2Value p u y ≤ M := by
      filter_upwards [obstacle_solution_below hn p h hs.le hε.le hu,hq] with y huy hqy
      exact huy.trans ((le_abs_self _).trans hqy)
    have hM₂ : ∀ᵐ y ∂weighted ρ, weightedH2Value p G y ≤ M := by
      apply intrinsicAuxiliaryGraph_le_const
      filter_upwards [hq,Lp.coeFn_abs (weightedH2Value p q)] with y hqy hy
      exact hy.trans_le hqy
    have hWi := obstacleWeight_integrable p h u b M hM₁
    have hRi : Integrable R (weighted ρ) :=
      (obstacleWeight_integrable p h G 0 M hM₂).const_mul (auxiliaryCorrectionCoeff ε*l^4)
    have hP : stressHeatApply (weighted ρ) W l x ≤ d l x := by
      rw [hdH l ⟨hl.1,hl.2.trans htU'.le⟩]
      apply stressHeatApply_mono hn hl.1 hx h.2.2.1.2.1 hWi (hWi.add hRi)
      exact ae_of_all _ fun y => le_add_of_nonneg_right
        (mul_nonneg (by unfold auxiliaryCorrectionCoeff; positivity : 0 ≤ auxiliaryCorrectionCoeff ε*l^4)
          (obstacleWeight_nonneg _ _ _))
    have hpre := hGrow l t hl.1 hl.2 htU'.le
    have hupper := movingScale_raw_le_of_small_ceiling hs hdpos hdM ht htU'.le hmono he
    have hP₀ : (t/l)^(3/8 : ℝ) * (l * stressHeatApply (weighted ρ) W l x) ≤ (3/2)*v :=
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP hl.1.le)
        (Real.rpow_nonneg (div_nonneg ht.le hl.1.le) _)).trans hpre).trans hupper
    have hz := div_pos ht hl.1
    have hExp : (t/l)^(3/8 : ℝ) * (t/l)^(5/8 : ℝ) = t/l := by
      rw [← Real.rpow_add hz, show (3/8:ℝ)+5/8 = 1 by norm_num, Real.rpow_one]
    have heq : (t/l)^(3/8 : ℝ) * (l*((3/2)*v/t*(t/l)^(5/8 : ℝ))) = (3/2)*v := by
      calc
        _ = (l*((3/2)*v/t))*((t/l)^(3/8 : ℝ) * (t/l)^(5/8 : ℝ)) := by ring
        _ = _ := by rw [hExp]; field_simp [ht.ne', hl.1.ne']
    have hP₁ : stressHeatApply (weighted ρ) W l x ≤ (3/2)*v/t*(t/l)^(5/8 : ℝ) := by
      rw [← heq] at hP₀
      exact le_of_mul_le_mul_left (le_of_mul_le_mul_left hP₀ (Real.rpow_pos_of_pos hz _)) hl.1
    have hz₁ := (one_le_div hl.1).mpr hl.2
    exact hP₁.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hz₁ (by norm_num))
      (by positivity : 0 ≤ (3/2)*v/t))

end YauGap.Moving
