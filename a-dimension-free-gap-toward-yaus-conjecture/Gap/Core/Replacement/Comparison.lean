module
public import Gap.Core.Replacement.Gradient
public import Gap.Core.Replacement.Tail

/-! # Monotonicity and one-sided heat replacement for nonnegative tests -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Replacement
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Entropy
variable {n : ℕ} {p : ℝ → Amb n → ℝ} {φ : Amb n → ℝ} {x : Amb n} {K t : ℝ}

variable {s B : ℝ}

def pair (p : ℝ → Amb n → ℝ) (φ : Amb n → ℝ) (t : ℝ) :=
  ∫ z, φ z * p t z ∂round n

theorem Bounds.pair_integrable (h : Bounds p K) (hφ : Continuous φ) (ht : 0 < t) :
    Integrable (fun z => φ z * p t z) (round n) :=
  shell_integrable (hφ.continuousOn.mul (h.joint.spatial ht))

theorem Bounds.test_monotone (hn : 0 < n) (h : Bounds p K) (hB : 0 ≤ B)
    (hφ : ContDiff ℝ ∞ φ) (hφB : ∀ z ∈ shell n, φ z ∈ Icc 0 B) :
    MonotoneOn (fun t => testMass p B φ t + 6*B*K*Real.sqrt t +
      8*(Real.sqrt K*dir φ)*t^(1/8:ℝ)) (Ioc 0 1) := by
  apply time_compare (D := fun r => (∫ z, testRate p B φ r z ∂round n) +
    3*B*(K/Real.sqrt r) + Real.sqrt K*dir φ*r^(-(7/8):ℝ))
  · intro r hr
    convert ((h.test_mass_deriv B hφ.continuous hr).add
      ((sqrt_dt hr).const_mul (6*B*K))).add
      ((power_deriv (1/8) hr).const_mul (8*(Real.sqrt K*dir φ))) using 1
    rw [show (-(7/8):ℝ) = 1/8-1 by norm_num,Real.rpow_sub_one hr.ne']
    ring
  · intro r hr hr1
    linarith only [h.test_rate_lower hn hB hφ hφB hr hr1,h.gradient_loss hφ hr hr1]

theorem Bounds.pair_test (h : Bounds p K) (hφ : Continuous φ)
    (hφB : ∀ z ∈ shell n, φ z ∈ Icc 0 B) (ht : 0 < t) :
    pair p φ t ≤ testMass p B φ t ∧
    testMass p B φ t ≤ pair p φ t + 3*B*(∫ z, tail t (p t z) ∂round n) := by
  have hi := h.pair_integrable hφ ht
  have hj := (h.testMass_joint B hφ).integrable ht
  have hk := (h.tail_integrable ht).const_mul (3*B)
  have hp (z) (hz : z ∈ shell n) : 0 ≤ tail t (p t z) :=
    mul_nonneg (h.positive _ ht z hz).le (frac_mem (h.scale_pos (3/4) (t,z) ⟨ht,hz⟩).le).1
  unfold testMass pair
  constructor
  · apply integral_mono_ae hi hj
    filter_upwards [round_support n] with z hz
    exact le_add_of_nonneg_right (mul_nonneg (by linarith [(hφB z hz).1,(hφB z hz).2]) (hp z hz))
  · rw [← integral_const_mul,← integral_add hi hk]
    apply integral_mono_ae hj (hi.add hk)
    filter_upwards [round_support n] with z hz
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (sub_le_self _ (hφB z hz).1) (hp z hz))

def prefactor (K : ℝ) := 3*tailBudget K+12*K

theorem Bounds.one_sided (hn : 0 < n) (h : Bounds p K) (hB : 0 ≤ B)
    (hφ : ContDiff ℝ ∞ φ) (hφB : ∀ z ∈ shell n, φ z ∈ Icc 0 B)
    (hs : 0 < s) (hst : s ≤ t) (ht1 : t ≤ 1) :
    pair p φ s - pair p φ t ≤ prefactor K * (B/(1+|Real.log t|)) +
      8*Real.sqrt K * (t^(1/8:ℝ) * dir φ) := by
  have hK := h.nonneg
  have ht := hs.trans_le hst
  have he := h.test_monotone hn hB hφ hφB ⟨hs,hst.trans ht1⟩ ⟨ht,ht1⟩ hst
  have hl := (h.pair_test hφ.continuous hφB hs).1
  have hu := (h.pair_test hφ.continuous hφB ht).2
  have ha := mul_le_mul_of_nonneg_left (h.tail_le hn ht ht1) (show 0 ≤ 3*B by positivity)
  have hb := mul_le_mul_of_nonneg_left (sqrt_le_log_bound ht ht1)
    (show 0 ≤ 6*B*K by positivity)
  have hd : 0 ≤ dir φ := Real.sqrt_nonneg _
  have hc : 0 ≤ 6*B*K*Real.sqrt s := by positivity
  have hf : 0 ≤ 8*(Real.sqrt K*dir φ)*s^(1/8:ℝ) := by positivity
  unfold prefactor
  simp only [div_eq_mul_inv] at ha hb he hf ⊢
  linarith only [he,hl,hu,ha,hb,hc,hf]

end YauGap.Replacement
