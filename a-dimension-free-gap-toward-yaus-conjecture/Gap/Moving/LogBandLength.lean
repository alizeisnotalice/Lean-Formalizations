module

public import Gap.Moving.ActualScalePrimitive
public import Gap.Moving.ActualScaleCeiling
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace YauGap.Moving

private theorem volume_le_of_log_diameter {S : Set ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → y-x ≤ M) :
    volume S ≤ ENNReal.ofReal (2*M) := by
  obtain h | ⟨z,hz⟩ := S.eq_empty_or_nonempty
  · simp [h]
  have hs : S ⊆ Icc (z-M) (z+M) := by
    intro x hx
    rcases le_total x z with hxz | hzx
    · have hb := hS x hx z hz hxz
      exact ⟨by linarith only [hb],by linarith only [hxz,hM]⟩
    · have hb := hS z hz x hx hzx
      exact ⟨by linarith only [hzx,hM],by linarith only [hb]⟩
  apply (measure_mono hs).trans
  rw [Real.volume_Icc,show z+M-(z-M) = 2*M by ring]

/-- A spatial point spends at most a numerical logarithmic duration in an
active band of the actual moving scale. -/
theorem actual_active_log_band_length {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {c₀ C₀ T : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (hT : 2*T ≤ ε^2/32)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    let S := {a : ℝ | Real.exp a ≤ T ∧ c₀*s ≤ v (Real.exp a) x ∧ v (Real.exp a) x ≤ C₀*s ∧
      v (Real.exp a) x ≤ scaleCeiling s (Real.exp a)/(2^52 : ℝ)}
    volume S ≤ ENNReal.ofReal (8*Real.log (C₀/c₀)) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let S := {a : ℝ | Real.exp a ≤ T ∧ c₀*s ≤ v (Real.exp a) x ∧ v (Real.exp a) x ≤ C₀*s ∧
      v (Real.exp a) x ≤ scaleCeiling s (Real.exp a)/(2^52 : ℝ)}
  have hC := hc.trans_le hcc
  have hCs : 0 < C₀*s := mul_pos hC hs
  have hcS : 0 < c₀*s := mul_pos hc hs
  have hlog := Real.log_nonneg ((one_le_div hc).mpr hcc)
  change volume S ≤ _
  rw [show (8 : ℝ)*Real.log (C₀/c₀) = 2*(4*Real.log (C₀/c₀)) by ring]
  apply volume_le_of_log_diameter (by positivity)
  intro a ha b' hb' hab
  let l := Real.exp a
  let t := Real.exp b'
  let f := fun r => v r x
  have hl : 0 < l := Real.exp_pos _
  have ht : 0 < t := Real.exp_pos _
  have hlt : l ≤ t := Real.exp_le_exp.mpr hab
  have htU : 2*t ≤ ε^2/32 := (mul_le_mul_of_nonneg_left hb'.1 (by norm_num)).trans hT
  have hactive := (actual_scale_primitive_active hn p h hs hε hb hM
    u q hq hq₀ hu ht htU hx hb'.2.2.2).1
  have hpow := scale_power_upper (v := f) (a := 1/4) hl hlt (fun r hr => by
    have hr' : r ∈ Ioc 0 t := ⟨hl.trans_le hr.1,hr.2⟩
    have hrt : 2*r ≤ ε^2/32 := (mul_le_mul_of_nonneg_left hr.2 (by norm_num)).trans htU
    have htemp := actual_temporal_moving_scale hn p h hs hε hb hM u q hq hq₀ hu hr'.1 hrt hx
    have hrU : r < ε^2/32 := by linarith only [hr'.1,hrt]
    have hder := actual_moving_scale_hasDerivAt hn p h hs hε hb hM u q hq hu hr'.1 hrU hx
    change HasDerivAt f _ r at hder
    exact ⟨htemp.1,(hder.log htemp.1.ne').differentiableAt,(htemp.2.2 (hactive r hr')).1⟩)
  have he : c₀*s ≤ C₀*s*(l/t)^(1/4 : ℝ) :=
    ha.2.1.trans (hpow.trans (mul_le_mul_of_nonneg_right hb'.2.2.1
      (Real.rpow_nonneg (div_nonneg hl.le ht.le) _)))
  have he' : c₀/C₀ ≤ (l/t)^(1/4 : ℝ) := by
    rw [div_le_iff₀ hC]
    apply le_of_mul_le_mul_right _ hs
    nlinarith only [he]
  have helog := (Real.log_le_log_iff (div_pos hc hC) (Real.rpow_pos_of_pos (div_pos hl ht) _)).mpr he'
  rw [Real.log_rpow (div_pos hl ht),Real.log_div hc.ne' hC.ne',Real.log_div hl.ne' ht.ne',
    show Real.log l = a from Real.log_exp _,show Real.log t = b' from Real.log_exp _] at helog
  rw [Real.log_div hC.ne' hc.ne']
  linarith only [helog]

/-- The logarithmic occupancy of an entire fixed band, including its
ceiling-dominated portion. -/
theorem actual_log_band_length {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {c₀ C₀ T : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (hT : 2*T ≤ ε^2/32)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    let S := {a : ℝ | Real.exp a ≤ T ∧ c₀*s ≤ v (Real.exp a) x ∧ v (Real.exp a) x ≤ C₀*s}
    volume S ≤ ENNReal.ofReal (8*Real.log (C₀/c₀)+Real.log ((2^52 : ℝ)*C₀/c₀)/48) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let S := {a : ℝ | Real.exp a ≤ T ∧ c₀*s ≤ v (Real.exp a) x ∧ v (Real.exp a) x ≤ C₀*s}
  let A₀ := {a : ℝ | Real.exp a ≤ T ∧ c₀*s ≤ v (Real.exp a) x ∧ v (Real.exp a) x ≤ C₀*s ∧
    v (Real.exp a) x ≤ scaleCeiling s (Real.exp a)/(2^52 : ℝ)}
  let K := Icc (-(Real.log ((2^52 : ℝ)*C₀))/48) (-(Real.log c₀)/48)
  have hC := hc.trans_le hcc
  have hL : 0 ≤ Real.log (C₀/c₀) := Real.log_nonneg ((one_le_div hc).mpr hcc)
  have hCC : c₀ ≤ (2^52 : ℝ)*C₀ := hcc.trans
    (le_mul_of_one_le_left hC.le (by norm_num))
  have hL' : 0 ≤ Real.log ((2^52 : ℝ)*C₀/c₀) := Real.log_nonneg ((one_le_div hc).mpr hCC)
  have hSub : S ⊆ A₀ ∪ K := by
    intro a ha
    let t := Real.exp a
    have ht : 0 < t := Real.exp_pos _
    by_cases hsmall : v t x ≤ scaleCeiling s t/(2^52 : ℝ)
    · exact Or.inl ⟨ha.1,ha.2.1,ha.2.2,hsmall⟩
    · have htU : t ≤ ε^2/32 := by linarith only [ha.1,hT,ht]
      have hv := actual_moving_scale_le_ceiling hn p h (b := b) hs hε hM u q hq hu ht htU x
      have hce : v t x ≤ scaleCeiling s t := hv.trans
        (mul_le_of_le_one_left (scaleCeiling_pos hs ht).le (by norm_num))
      have hce' : scaleCeiling s t/(2^52 : ℝ) ≤ C₀*s := (le_of_not_ge hsmall).trans ha.2.2
      have hc₁ : c₀ ≤ (t^48)⁻¹ := by
        have h := ha.2.1.trans hce
        change c₀*s ≤ s/t^48 at h
        rw [div_eq_mul_inv,mul_comm s] at h
        exact le_of_mul_le_mul_right h hs
      have hc₂ : (t^48)⁻¹ ≤ (2^52 : ℝ)*C₀ := by
        have heq : scaleCeiling s t/(2^52 : ℝ) = ((t^48)⁻¹/(2^52 : ℝ))*s := by
          dsimp [scaleCeiling]
          ring
        rw [heq] at hce'
        exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2^52)).mp
          (le_of_mul_le_mul_right hce' hs) |>.trans_eq (mul_comm _ _)
      have hc₁' := (Real.log_le_log_iff hc (inv_pos.mpr (pow_pos ht _))).mpr hc₁
      have hc₂' := (Real.log_le_log_iff (inv_pos.mpr (pow_pos ht _))
        (mul_pos (by norm_num : (0 : ℝ) < 2^52) hC)).mpr hc₂
      rw [Real.log_inv,Real.log_pow, show Real.log t = a from Real.log_exp _] at hc₁' hc₂'
      norm_num only [Nat.cast_ofNat] at hc₁' hc₂'
      exact Or.inr ⟨by linarith only [hc₂'],by linarith only [hc₁']⟩
  have hA₀ := actual_active_log_band_length hn p h hs hε hb hM u q hq hq₀ hu hc hcc hT hx
  have hK : volume K = ENNReal.ofReal (Real.log ((2^52 : ℝ)*C₀/c₀)/48) := by
    have hpos : 0 < (2^52 : ℝ)*C₀ := mul_pos (by norm_num) hC
    dsimp only [K]
    rw [Real.volume_Icc,Real.log_div hpos.ne' hc.ne']
    congr 1
    ring
  change volume S ≤ _
  exact (measure_mono hSub).trans ((measure_union_le A₀ K).trans (by
    rw [hK,ENNReal.ofReal_add (mul_nonneg (by norm_num) hL) (div_nonneg hL' (by norm_num))]
    exact add_le_add hA₀ le_rfl))

end YauGap.Moving
