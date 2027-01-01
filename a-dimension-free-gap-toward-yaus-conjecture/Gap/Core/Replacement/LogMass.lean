module
public import Gap.Core.Replacement.LogRate

/-! # Uniform logarithmic moment from the unit-time Sobolev inequality -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Replacement
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Entropy
variable {n : ℕ} {p : ℝ → Amb n → ℝ} {φ : Amb n → ℝ} {x : Amb n} {K t : ℝ}

def logBudget (K : ℝ) := K/2 + K^2 + 1 + 2*K

theorem log_le_at_one {P : ℝ} (h : 0 < P) :
    P * marker 1 P ≤ P * Real.log P + 1 := by
  have hp : 0 < (1+P)/P := by positivity
  have he := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) h.le
  rw [Real.log_div (by positivity) h.ne',mul_sub,mul_sub,mul_div_cancel₀ _ h.ne'] at he
  rw [marker,scale,Real.one_rpow,one_mul]
  linarith

theorem restricted_entropy (hn : 0 < n) {u : Amb n → ℝ}
    (hu : ContDiff ℝ ∞ u) (hp : ∀ x ∈ shell n, 0 < u x) :
    entropy (round n) u ≤ (∫ x, ‖gradS u x‖^2/u x ∂round n)/2 := by
  obtain ⟨g,hg,hp',hh⟩ := positive_extension hu hp
  have h : ∀ᵐ x ∂round n, g x = u x := (round_support n).mono fun z hz => (hh z hz).eq_of_nhds
  have he : entropy (round n) g = entropy (round n) u := by
    unfold entropy
    rw [integral_congr_ae h]
    congr 1
    apply integral_congr_ae
    filter_upwards [h] with z hz
    rw [hz]
  have hi : (∫ x, ‖gradS g x‖^2/g x ∂round n) = ∫ x, ‖gradS u x‖^2/u x ∂round n := by
    apply integral_congr_ae
    filter_upwards [h,round_support n] with z hz hs
    rw [(grad_local (hh z hs)).eq_of_nhds,hz]
  rw [← he,← hi]
  exact entropy_of_positive hn hg hp'

theorem Bounds.log_unit (hn : 0 < n) (h : Bounds p K) :
    logMass p 1 ≤ K/2 + K^2 + 1 := by
  have hc := (h.smooth 1 zero_lt_one).continuous
  have hp := h.positive 1 zero_lt_one
  have hi := round_int hn (Real.continuous_mul_log.comp hc)
  have hi' : Integrable (fun z => p 1 z * marker 1 (p 1 z)) (round n) :=
    (show PositiveJoint (fun r z => p r z * marker r (p r z)) from
      ContinuousOn.mul h.joint h.marked).integrable zero_lt_one
  have hm : logMass p 1 ≤ (∫ z, p 1 z * Real.log (p 1 z) ∂round n) + 1 := by
    have he := integral_mono_ae hi' (hi.add (integrable_const (1:ℝ)))
      ((round_support n).mono fun z hz => log_le_at_one (hp z hz))
    erw [integral_add hi (integrable_const (1:ℝ))] at he
    simpa only [integral_const,probReal_univ,one_smul] using! he
  have ha := restricted_entropy hn (h.smooth 1 zero_lt_one) hp
  have hF := (h.budget 1 zero_lt_one le_rfl).1
  let M := ∫ z, p 1 z ∂round n
  have hml : 0 ≤ M := integral_nonneg_of_ae ((round_support n).mono fun z hz => (hp z hz).le)
  have hs : M*Real.log M ≤ K^2 := by
    rcases hml.eq_or_lt with he|he
    · rw [← he,zero_mul]; exact sq_nonneg _
    · exact (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos he) hml).trans
        (by nlinarith only [hml,pow_le_pow_left₀ hml (show M ≤ K from h.mass_le) 2])
  unfold entropy at ha
  unfold M at hs
  linarith only [hm,ha,hF,hs]

theorem Bounds.log_upper (hn : 0 < n) (h : Bounds p K) (ht : 0 < t) (ht1 : t ≤ 1) :
    logMass p t ≤ logBudget K := by
  have hm := h.log_monotone hn ⟨ht,ht1⟩ ⟨zero_lt_one,le_rfl⟩ ht1
  simp only [Real.sqrt_one] at hm
  unfold logBudget
  linarith only [hm,h.log_unit hn,mul_nonneg h.nonneg (Real.sqrt_nonneg t)]

end YauGap.Replacement
