module
public import Gap.Core.Entropy.LogSobolev

/-! # Moment identities and entropy of a positive real power -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Entropy
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Endpoint
variable {n : ℕ} {f : Amb n → ℝ} {x : Amb n} {t : ℝ}

def moment (f : Amb n → ℝ) (p : ℝ) := ∫ x, f x ^ p ∂round n
def logMoment (f : Amb n → ℝ) (p : ℝ) := ∫ x, f x ^ p * Real.log (f x) ∂round n
def weightedEnergy (f : Amb n → ℝ) (p : ℝ) :=
  ∫ x, f x ^ (p-2)*‖gradS f x‖^2 ∂round n

theorem log_power_eq (hp : ∀ x, 0 < f x) (p : ℝ) :
    entropy (round n) (fun z => f z ^ p) =
      p*logMoment f p - moment f p*Real.log (moment f p) := by
  unfold entropy logMoment moment
  rw [← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [Real.log_rpow (hp z)]
  ring

theorem power_sobolev (hn : 0 < n) (hf : ContDiff ℝ ∞ f) (hp : ∀ z, 0 < f z) (p : ℝ) :
    p*logMoment f p - moment f p*Real.log (moment f p) ≤ (p^2/2)*weightedEnergy f p := by
  rw [← log_power_eq hp]
  have h := entropy_of_positive hn (hf.rpow_const_of_ne (p := p) (fun z => (hp z).ne'))
    (fun z => Real.rpow_pos_of_pos (hp z) p)
  apply h.trans
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_right_comm,div_mul_cancel₀ _ (by norm_num : (2:ℝ)≠0),
    weightedEnergy,← integral_const_mul]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with z
  rw [grad_power hf (hp z),norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow]
  have he : (f z ^ (p-1))^2 / f z ^ p = f z^(p-2) := by
    rw [← Real.rpow_mul_natCast (hp z).le,← Real.rpow_sub (hp z)]
    congr 1
    push_cast
    ring
  rw [← he]
  ring

theorem moment_green (hn : 0 < n) (hf : ContDiff ℝ ∞ f) (hp : ∀ z, 0 < f z) (p : ℝ) :
    (∫ z, f z ^ (p-1)*lapS f z ∂round n) = -((p-1)*weightedEnergy f p) := by
  have hg := round_green hn hf (hf.rpow_const_of_ne (p := p-1) (fun z => (hp z).ne'))
  apply neg_injective
  rw [neg_neg,← hg,weightedEnergy,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [grad_power hf (hp z),real_inner_smul_right,real_inner_self_eq_norm_sq,
    show p-1-1 = p-2 by ring]
  ring

theorem physical_power_estimates (hn : 0 < n) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ z ∈ shell n, 0 < f z) (p : ℝ) :
    p*logMoment f p - moment f p*Real.log (moment f p) ≤ (p^2/2)*weightedEnergy f p ∧
    (∫ z, f z ^ (p-1)*lapS f z ∂round n) = -((p-1)*weightedEnergy f p) := by
  obtain ⟨g,hg,hgp,h⟩ := positive_extension hf hp
  have he : ∀ᵐ z ∂round n, g z = f z :=
    (round_support n).mono fun z hz => (h z hz).eq_of_nhds
  have hM : moment g p = moment f p := by
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [hz]
  have hL : logMoment g p = logMoment f p := by
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [hz]
  have hE : weightedEnergy g p = weightedEnergy f p := by
    apply integral_congr_ae
    filter_upwards [he,round_support n] with z hz hs
    rw [hz,(grad_local (h z hs)).eq_of_nhds]
  have hD : (∫ z, g z ^ (p-1)*lapS g z ∂round n) = ∫ z, f z ^ (p-1)*lapS f z ∂round n := by
    apply integral_congr_ae
    filter_upwards [he,round_support n] with z hz hs
    rw [hz,lap_local (h z hs)]
  rw [← hM,← hL,← hE,← hD]
  exact ⟨power_sobolev hn hg hgp p,moment_green hn hg hgp p⟩

end YauGap.Entropy
