module
public import Gap.Core.Replacement.LogMass

/-! # The soft tail at scale t to the three quarters -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Replacement
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Entropy
variable {n : ℕ} {p : ℝ → Amb n → ℝ} {φ : Amb n → ℝ} {x : Amb n} {K t : ℝ}

def tailBudget (K : ℝ) := 5*K + 4*logBudget K

theorem frac_negative_log {r : ℝ} (hr : 0 < r) :
    fraction r * (-Real.log r) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at h
  apply le_trans (mul_le_mul_of_nonneg_left
    (h.trans (sub_le_self _ zero_le_one)) (frac_mem hr.le).1)
  unfold fraction
  rw [div_mul_eq_mul_div,mul_inv_cancel₀ hr.ne']
  exact (div_le_one (by positivity : 0 < 1+r)).mpr (by linarith)

theorem soft_tail {P : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hp : 0 < P) :
    (1+|Real.log t|)*tail t P ≤ 5*P + 4*(P * marker t P) := by
  let r := scale (3/4) t P
  let z := scale (1/2) t P
  have hr : 0 < r := pos_scale _ ht hp
  have hz : 0 < z := pos_scale _ ht hp
  have he : |Real.log t| = 4*(Real.log z - Real.log r) := by
    rw [abs_of_nonpos (Real.log_nonpos ht.le ht1)]
    unfold r z scale
    rw [Real.log_mul (by positivity) hp.ne',Real.log_mul (by positivity) hp.ne',
      Real.log_rpow ht,Real.log_rpow ht]
    ring
  have hm : 0 ≤ marker t P :=
    Real.log_nonneg (le_add_of_nonneg_right hz.le)
  have hle : Real.log z ≤ marker t P := Real.log_le_log hz (by change z ≤ 1+z; linarith)
  have hb := frac_mem hr.le
  have hc : fraction r*Real.log z ≤ marker t P :=
    (mul_le_mul_of_nonneg_left hle hb.1).trans (mul_le_of_le_one_left hm hb.2)
  have hi : (1+|Real.log t|)*fraction r ≤ 5+4*marker t P := by
    rw [he]
    linarith only [hb.2,hc,frac_negative_log hr]
  change (1+|Real.log t|)*(P*fraction r) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hi hp.le]

theorem Bounds.tail_integrable (h : Bounds p K) (ht : 0 < t) :
    Integrable (fun z => tail t (p t z)) (round n) :=
  (show PositiveJoint (fun r z => tail r (p r z)) from
    ContinuousOn.mul h.joint (h.share (3/4))).integrable ht

theorem Bounds.tail_le (hn : 0 < n) (h : Bounds p K) (ht : 0 < t) (ht1 : t ≤ 1) :
    (∫ z, tail t (p t z) ∂round n) ≤ tailBudget K/(1+|Real.log t|) := by
  have hl := (show PositiveJoint (fun r z => p r z*marker r (p r z)) from
    ContinuousOn.mul h.joint h.marked).integrable ht
  have hi := (h.joint.integrable ht).const_mul (5:ℝ)
  have hj := hl.const_mul (4:ℝ)
  have hx := integral_mono_ae ((h.tail_integrable ht).const_mul (1+|Real.log t|)) (hi.add hj)
    ((round_support n).mono fun z hz => soft_tail ht ht1 (h.positive t ht z hz))
  erw [integral_const_mul,integral_add hi hj,integral_const_mul,integral_const_mul] at hx
  rw [le_div_iff₀ (by positivity : 0 < 1+|Real.log t|),mul_comm]
  unfold tailBudget
  have hb := h.log_upper hn ht ht1
  unfold logMass at hb
  linarith only [hx,h.total ht,hb]

end YauGap.Replacement
