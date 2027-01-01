module

public import Gap.Moving.ActualCentralProfileBand

@[expose] public noncomputable section

open MeasureTheory Set Filter

namespace YauGap.Moving

open YauGap.Endpoint

/-- For each fixed admissible input the true central bump vanishes on a
single initial logarithmic-time interval for every point of the sphere. -/
theorem actual_primitive_profile_uniform_zero {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {T c₀ C₀ : ℝ} (hT : 0 < T) (hTU : 2*T ≤ ε^2/32) (hc : 0 < c₀) (hcc : c₀ ≤ C₀) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    ∃ a ≤ Real.log T, ∀ w ≤ a, ∀ x, ‖x‖ = Real.sqrt n →
      actualCentralProfile c₀ C₀ (scalePrimitive v (Real.exp w) x/s) = 0 := by
  let U := ε^2/32
  let d := actualScaleInput hn p pair hε b u q
  let v := movingScale s U heatCutoff d
  let H := actualMovingDensity hn p pair hε b u q
  have hU : 0 < U := by dsimp only [U]; positivity
  obtain ⟨B,hB,hF⟩ := actual_raw_activation_density_bounded hn p pair hs hε hb hM u q hq hu
  let K := (96/95 : ℝ)*max (2*B) (s/U^49)
  have hK : 0 ≤ K := mul_nonneg (by norm_num) ((mul_nonneg (by norm_num) hB).trans (le_max_left _ _))
  have hVL (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (l : ℝ) (hl : 0 < l) : v l x ≤ K*l := by
    have hHd (l : ℝ) (hl : l ∈ Ioc 0 U) : d l x = H l x := actualScaleInput_eq hn p pair hε b u q hl
    have hP (l : ℝ) (hl : 0 < l) : 0 ≤ d l x := by
      by_cases he : l ∈ Ioc 0 U
      · rw [hHd l he]
        exact (actualMovingDensity_positive hn p pair (b := b) hs.le hε hM u q hq hq₀ hu hl hx).le
      · exact le_of_eq (ite_eq_right he).symm
    have hD : Measurable (fun l => d l x) := by
      have hd : ContinuousOn (fun l => H l x) (Ioc 0 U) := fun l hl =>
        (actual_moving_normal_score hn p pair hs.le hε hb hM u q hq hu hl.1 hl.2 hx).1.1.continuousAt.continuousWithinAt
      exact hd.measurable_piecewise continuous_const.continuousOn measurableSet_Ioc
    exact movingScale_linear_bound_of_bounded_density hs hU hB hl hD hP (fun r hr => hF r hr x hx)
  let t₀ := min T (c₀*s/(192*(K+1)))
  have ht₀ : 0 < t₀ := lt_min hT (by positivity)
  refine ⟨Real.log t₀,Real.log_le_log ht₀ (min_le_left _ _),?_⟩
  intro w hw x hx
  let t := Real.exp w
  have ht : 0 < t := Real.exp_pos _
  have ht₀' : t ≤ t₀ := (Real.le_log_iff_exp_le ht₀).mp hw
  have htT := ht₀'.trans (min_le_left T (c₀*s/(192*(K+1))))
  have htU : 2*t ≤ ε^2/32 := by linarith only [htT,hTU]
  have hi := (actual_primitive_value_budget hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx).1
  have hUpper : scalePrimitive v t x ≤ K*t := by
    have hConst : IntegrableOn (fun _ : ℝ => K) (Ioo 0 t) := integrableOn_const measure_Ioo_lt_top.ne
    have hM := setIntegral_mono_on hi hConst measurableSet_Ioo
      (fun l hl => (div_le_iff₀ hl.1).mpr (hVL x hx l hl.1))
    rw [setIntegral_const,Measure.real,Real.volume_Ioo] at hM
    simp only [sub_zero,ENNReal.toReal_ofReal ht.le,smul_eq_mul] at hM
    exact hM.trans_eq (mul_comm _ _)
  have ht' := ht₀'.trans (min_le_right T (c₀*s/(192*(K+1))))
  have hR : scalePrimitive v t x/s ≤ c₀/192 := by
    apply (div_le_iff₀ hs).mpr
    refine hUpper.trans ?_
    have h := (le_div_iff₀ (by positivity : 0 < (192:ℝ)*(K+1))).mp ht'
    nlinarith only [h,ht.le]
  exact movingCentralProfile_zero (by linarith only [hc]) (by have := hc.trans_le hcc; linarith) (Or.inl hR)

end YauGap.Moving
