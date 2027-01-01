module

public import Gap.Moving.ActualScalePrimitive
public import Gap.Moving.ActualLogTimeDrift
public import Gap.Moving.ActualSaturation

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The raw heat scale is linear in the active regime of the actual
averaged scale. The strict margin leaves spatial derivatives unchanged. -/
theorem actual_raw_scale_small_ceiling_with_budget (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {l : ℝ} (hl : 0 < l) (hlU : l ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let U := ε^2/32
    let d := actualScaleInput hn p pair hε b u q
    let v := movingScale s U heatCutoff d
    let m := saturatedScale s U heatCutoff d
    let w := movingRawWeight (actualMovingDensity hn p pair hε b u q)
    v l x ≤ scaleCeiling s l/(2^52 : ℝ) →
      (w l x / scaleCeiling s l < 1/2 ∧ m l x = w l x) ∧ w l x ≤ (3/2)*v l x := by
  let U := ε^2/32
  let H := fun r => actualMovingDensity hn p pair hε b u q r x
  let d := actualScaleInput hn p pair hε b u q
  let v := movingScale s U heatCutoff d
  let m := saturatedScale s U heatCutoff d
  let w := movingRawWeight (actualMovingDensity hn p pair hε b u q)
  let c := scaleCeiling s l
  change v l x ≤ c/(2^52 : ℝ) → (w l x/c < 1/2 ∧ m l x = w l x) ∧ w l x ≤ (3/2)*v l x
  intro hsmall
  have hc : 0 < c := scaleCeiling_pos hs hl
  have hHpos (r : ℝ) (hr : 0 < r) : 0 < H r :=
    actualMovingDensity_positive hn p pair (b := b) hs.le hε hM u q hq hq₀ hu hr hx
  have hHder (r : ℝ) (hr : r ∈ Ioc 0 U) :
      DifferentiableAt ℝ H r ∧ -(5/8)*H r/r ≤ deriv H r :=
    (actual_moving_normal_score hn p pair hs.le hε hb hM u q hq hu hr.1 hr.2 hx).1
  have hdH (r : ℝ) (hr : r ∈ Ioc 0 U) : d r x = H r :=
    actualScaleInput_eq hn p pair hε b u q hr
  have hdpos (r : ℝ) (_hr : 0 < r) : 0 ≤ d r x := by
    by_cases hr : r ∈ Ioc 0 U
    · rw [hdH r hr]
      exact (hHpos r hr.1).le
    · exact le_of_eq (ite_eq_right hr).symm
  have hdM : Measurable (fun r => d r x) :=
    (show ContinuousOn H (Ioc 0 U) from
      fun r hr => (hHder r hr).1.continuousAt.continuousWithinAt).measurable_piecewise
        continuous_const.continuousOn measurableSet_Ioc
  have hmono (r : ℝ) (hr : r ∈ Icc l U) : l*d l x ≤ r*d r x := by
    rw [hdH l ⟨hl,hlU⟩,hdH r ⟨hl.trans_le hr.1,hr.2⟩]
    have he := density_rpow_growth hl hr.1 (fun z hz => hHder z ⟨hl.trans_le hz.1,hz.2.trans hr.2⟩)
    exact (le_mul_of_one_le_left (mul_nonneg hl.le (hHpos l hl).le)
      (Real.one_le_rpow ((one_le_div hl).mpr hr.1) (by norm_num))).trans he
  have hraw := movingScale_raw_le_of_small_ceiling hs hdpos hdM hl hlU hmono hsmall
  rw [hdH l ⟨hl,hlU⟩] at hraw
  have he : w l x ≤ (3/2)*v l x := hraw
  have hB : w l x/c < 1/2 := by
    apply (div_lt_iff₀ hc).mpr
    have h := he.trans (mul_le_mul_of_nonneg_left hsmall (by norm_num : (0:ℝ)≤3/2))
    norm_num at h
    linarith only [h,hc]
  refine ⟨⟨hB,?_⟩,he⟩
  change (if l ≤ U then c*heatCutoff (l*d l x/c) else c) = _
  rw [ite_eq_left hlU,hdH l ⟨hl,hlU⟩]
  change c*heatCutoff (w l x/c) = _
  have hp : 0 ≤ w l x/c := div_nonneg (mul_nonneg hl.le (hHpos l hl).le) hc.le
  rw [heatCutoff_eq_id hp hB.le,
    mul_div_cancel₀ _ hc.ne']

/-- The raw heat scale is linear below the true small ceiling. -/
theorem actual_raw_scale_small_ceiling (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {l : ℝ} (hl : 0 < l) (hlU : l ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let U := ε^2/32
    let d := actualScaleInput hn p pair hε b u q
    let v := movingScale s U heatCutoff d
    let m := saturatedScale s U heatCutoff d
    let w := movingRawWeight (actualMovingDensity hn p pair hε b u q)
    v l x ≤ scaleCeiling s l/(2^52 : ℝ) →
      w l x / scaleCeiling s l < 1/2 ∧ m l x = w l x := by
  dsimp only
  intro hv
  exact (actual_raw_scale_small_ceiling_with_budget hn p pair hs hε hb hM u q hq hq₀ hu hl hlU hx hv).1

/-- The entire early heat interval of a central point is unsaturated, with
a time cutoff that depends on the band and the obstacle parameter alone. -/
theorem actual_central_early_linear (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {t C₀ : ℝ} (ht : 0 < t) (hC : 0 < C₀) (htU : 2*t ≤ ε^2/32)
    (hCut : 4*cutoffTime t ≤ ε^2/32) (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1)
    (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let U := ε^2/32
    let d := actualScaleInput hn p pair hε b u q
    let v := movingScale s U heatCutoff d
    let m := saturatedScale s U heatCutoff d
    v t x ≤ C₀*s → ∀ l ∈ Ioc 0 (2*cutoffTime t),
      v l x ≤ scaleCeiling s l/(2^52 : ℝ) ∧
      m l x = movingRawWeight (actualMovingDensity hn p pair hε b u q) l x := by
  let U := ε^2/32
  let d := actualScaleInput hn p pair hε b u q
  let v := movingScale s U heatCutoff d
  let m := saturatedScale s U heatCutoff d
  change v t x ≤ C₀*s → ∀ l ∈ Ioc 0 (2*cutoffTime t),
    v l x ≤ scaleCeiling s l/(2^52 : ℝ) ∧
    m l x = movingRawWeight (actualMovingDensity hn p pair hε b u q) l x
  intro hv l hl
  have hlU : 2*l ≤ U := by change 4*cutoffTime t ≤ U at hCut; linarith only [hl.2,hCut]
  have hvt : v t x ≤ scaleCeiling s t/(2^52 : ℝ) := by
    apply hv.trans
    unfold scaleCeiling
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2^52)).mpr
    apply (le_div_iff₀ (pow_pos ht 48)).mpr
    have h := mul_le_mul_of_nonneg_right htSmall hs.le
    nlinarith only [h]
  have hvl : v l x ≤ scaleCeiling s l/(2^52 : ℝ) := by
    rcases le_total l t with hlt | htl
    · exact (actual_scale_primitive_active hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx hvt).1 l ⟨hl.1,hlt⟩
    · have hdr := (actual_log_scale_time_drift hn p pair hs hε hb hM u q hq hq₀ hu ht htl hlU hx).2
      change Real.log (v l x)-Real.log (v t x) ≤ 96*Real.log (l/t) at hdr
      have hVt := (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx).1
      have hVl := (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu hl.1 hlU hx).1
      have hZ := div_pos hl.1 ht
      have hE : v l x ≤ v t x*(l/t)^96 := by
        apply (Real.log_le_log_iff hVl (mul_pos hVt (pow_pos hZ 96))).mp
        rw [Real.log_mul hVt.ne' (pow_pos hZ 96).ne',Real.log_pow]
        norm_num only [Nat.cast_ofNat]
        linarith only [hdr]
      apply (hE.trans (mul_le_mul_of_nonneg_right hv (pow_nonneg hZ.le 96))).trans
      unfold scaleCeiling
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<2^52)).mpr
      apply (le_div_iff₀ (pow_pos hl.1 48)).mpr
      have hP := pow_le_pow_left₀ hl.1.le hl.2 144
      have hT : (cutoffTime t)^144 = t^132 := by
        rw [cutoffTime,← Real.rpow_natCast,← Real.rpow_mul ht.le]
        norm_num
      rw [mul_pow,hT] at hP
      have hp' : l^144/t^96 ≤ (2^144 : ℝ)*t^36 := by
        apply (div_le_iff₀ (pow_pos ht 96)).mpr
        rwa [mul_assoc,← pow_add]
      have he : (C₀*s*(l/t)^96)*(2^52 : ℝ)*l^48 = C₀*s*(2^52 : ℝ)*(l^144/t^96) := by
        rw [div_pow]
        field_simp [ht.ne']
      rw [he]
      refine (mul_le_mul_of_nonneg_left hp' (by positivity)).trans ?_
      have h := mul_le_mul_of_nonneg_right hSmall hs.le
      have he' : C₀*s*(2^52 : ℝ)*((2^144 : ℝ)*t^36) = (C₀*(2^196 : ℝ)*t^36)*s := by ring
      rw [he']
      simpa only [one_mul] using h
  exact ⟨hvl,(actual_raw_scale_small_ceiling hn p pair hs hε hb hM u q hq hq₀ hu hl.1
    (by dsimp only [U] at hlU; linarith only [hl.1,hlU]) hx hvl).2⟩

end YauGap.Moving
