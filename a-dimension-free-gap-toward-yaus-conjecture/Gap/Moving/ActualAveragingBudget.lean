module

public import Gap.Moving.ActualSaturation
public import Gap.Moving.SpatialAveragingBudget

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Both positive derivative budgets for the original moving scale.
Their proof allows the prescribed positive jump at the cutoff time. -/
theorem actual_spatial_averaging_budget (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : t ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let H := actualMovingDensity hn p h hε b u q
    let U := ε^2/32
    let v := movingScale s U heatCutoff (actualScaleInput hn p h hε b u q) t x
    ∀ a ∈ ({(fun l => activeSaturation s H l x),
      (fun l => activeSaturationRemainder s H l x)} : Set (ℝ → ℝ)),
      let K := fun l => (l*deriv a l + 48*a l)/l^97
      IntervalIntegrable K volume t U ∧
      (∀ l ∈ Icc t U, 0 ≤ K l) ∧ 96*t^96*(∫ l in t..U, K l) ≤ 144*v := by
  dsimp only
  let H := actualMovingDensity hn p h hε b u q
  let U := ε^2/32
  let D := actualScaleInput hn p h hε b u q
  let m₀ := fun l => saturatedScale s U heatCutoff D l x
  let c := scaleCeiling s
  let w := fun l => movingRawWeight H l x
  let m := fun l => activeSaturation s H l x
  let a := fun l => activeSaturationRemainder s H l x
  have hH (l : ℝ) (hl : 0 < l) : 0 < H l x :=
    actualMovingDensity_positive hn p h (b := b) hs.le hε hM u q hq hq₀ hu hl hx
  have hH' (l : ℝ) (hl : l ∈ Ioc 0 U) :
      DifferentiableAt ℝ (fun r => H r x) l ∧ -(5/8)*H l x/l ≤ deriv (fun r => H r x) l :=
    (actual_moving_normal_score hn p h hs.le hε hb hM u q hq hu hl.1 hl.2 hx).1
  have hDEq (l : ℝ) (hl : l ∈ Ioc 0 U) : D l x = H l x :=
    actualScaleInput_eq hn p h hε b u q hl
  have hDm : Measurable (fun l => D l x) := by
    have hc : ContinuousOn (fun l => H l x) (Ioc 0 U) :=
      fun l hl => (hH' l hl).1.continuousAt.continuousWithinAt
    exact hc.measurable_piecewise continuous_const.continuousOn measurableSet_Ioc
  have hDP (l : ℝ) (hl : 0 < l) : 0 ≤ D l x := by
    by_cases hi : l ∈ Ioc 0 U
    · rw [hDEq l hi]
      exact (hH l hl).le
    · change 0 ≤ if l ∈ Ioc 0 U then H l x else 0
      rw [ite_eq_right hi]
  have hMi : IntegrableOn (fun l => m₀ l/l^97) (Ioi t) := saturatedScale_integrable hs hDP hDm ht
  have hTail (l : ℝ) (hl : U < l) : m₀ l = c l := by
    change saturatedScale s U heatCutoff D l x = c l
    rw [saturatedScale,ite_eq_right hl.not_ge]
  have hm (l : ℝ) (hl : l ∈ Icc t U) : m₀ l = m l := by
    change saturatedScale s U heatCutoff D l x = m l
    rw [saturatedScale,ite_eq_left hl.2,hDEq l ⟨ht.trans_le hl.1,hl.2⟩]
    rfl
  have hCeil (l : ℝ) (hl : l ∈ Icc t U) : m l ≤ c l :=
    mul_le_of_le_one_right (scaleCeiling_pos hs (ht.trans_le hl.1)).le (heatCutoff_le_one _)
  have hMA (l : ℝ) (hl : l ∈ Icc t U) : 0 < m l ∧ 0 ≤ a l ∧ a l ≤ m l := by
    have hP := actual_spatial_saturation hn p h hs hε hb hM u q hq hq₀ hu (ht.trans_le hl.1) hl.2 hx
    exact ⟨hP.1,hP.2.1,hP.2.2.1⟩
  have hDer (l : ℝ) (hl : l ∈ Icc t U) :
      HasDerivAt m (deriv m l) l ∧ HasDerivAt a (deriv a l) l ∧
      0 ≤ l*deriv m l+48*m l ∧ 0 ≤ l*deriv a l+48*a l := by
    have hl₀ := ht.trans_le hl.1
    have hdH := hH' l ⟨hl₀,hl.2⟩
    have hwl := (hasDerivAt_id l).mul hdH.1.hasDerivAt
    change HasDerivAt w (1*H l x + l*deriv (fun r => H r x) l) l at hwl
    have hcD := hasDerivAt_scaleCeiling s hl₀
    have hcp := scaleCeiling_pos hs hl₀
    have hQ := hwl.div hcD hcp.ne'
    have hdM := hcD.mul ((hasDerivAt_heatCutoff (w l/c l)).comp l hQ)
    have hdA := hcD.mul ((hasDerivAt_cutoffRemainder (w l/c l)).comp l hQ)
    change HasDerivAt m _ l at hdM
    change HasDerivAt a _ l at hdA
    refine ⟨hdM.deriv.symm ▸ hdM,hdA.deriv.symm ▸ hdA,?_⟩
    have he := scaled_cutoff_time_derivative hl₀ hcp hcD hwl
    change (l*deriv m l+48*m l = _) ∧ (l*deriv a l+48*a l = _) at he
    have hHp := hH l hl₀
    have hE : 0 ≤ l*(1*H l x+l*deriv (fun r => H r x) l)+48*w l := by
      have hder : 0 ≤ deriv (fun r => H r x) l + (5/8)*H l x/l :=
        neg_le_iff_add_nonneg.mp (by simpa only [neg_mul,neg_div] using hdH.2)
      have heq : l*(1*H l x+l*deriv (fun r => H r x) l)+48*w l =
          l^2*(deriv (fun r => H r x) l + (5/8)*H l x/l) + (387/8)*(l*H l x) := by
        dsimp [w,movingRawWeight]
        field_simp [hl₀.ne']
        <;> ring
      rw [heq]
      positivity
    rw [he.1,he.2]
    refine ⟨mul_nonneg (saturationSlope_nonneg _) hE,?_⟩
    exact mul_nonneg (mul_nonneg (neg_nonneg.mpr (saturationSlope_deriv_nonpos _))
      (div_nonneg (mul_nonneg hl₀.le hHp.le) hcp.le)) hE
  have derive (g : ℝ → ℝ) (hg : ∀ l ∈ Icc t U, g l ≤ m l)
      (hg₀ : 0 ≤ g t) (hgD : ∀ l ∈ Icc t U, HasDerivAt g (deriv g l) l)
      (hgP : ∀ l ∈ Icc t U, 0 ≤ l*deriv g l+48*g l) :
      IntervalIntegrable (fun l => (l*deriv g l+48*g l)/l^97) volume t U ∧
      (∀ l ∈ Icc t U, 0 ≤ (l*deriv g l+48*g l)/l^97) ∧
      96*t^96*(∫ l in t..U, (l*deriv g l+48*g l)/l^97) ≤ 144*scaleAverage m₀ t := by
    have hB := spatial_averaging_budget ht htU hgD hgP hg₀
      ((hg U ⟨htU,le_rfl⟩).trans (hCeil U ⟨htU,le_rfl⟩))
      (fun l hl => (hg l hl).trans_eq (hm l hl).symm) hMi hTail
    exact ⟨hB.1,fun l hl => div_nonneg (hgP l hl) (pow_nonneg (ht.trans_le hl.1).le _),hB.2⟩
  intro g hg
  rcases (Set.mem_insert_iff.mp hg) with hgm | hga
  · change g = m at hgm
    subst g
    exact derive m (fun _ _ => le_rfl) (hMA t ⟨le_rfl,htU⟩).1.le
      (fun l hl => (hDer l hl).1) (fun l hl => (hDer l hl).2.2.1)
  · have he := Set.mem_singleton_iff.mp hga
    change g = a at he
    subst g
    exact derive a (fun l hl => (hMA l hl).2.2) (hMA t ⟨le_rfl,htU⟩).2.1
      (fun l hl => (hDer l hl).2.1) (fun l hl => (hDer l hl).2.2.2)

end YauGap.Moving
