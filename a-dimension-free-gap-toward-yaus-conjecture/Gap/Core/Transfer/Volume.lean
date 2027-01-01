module
public import Gap.Core.Transfer.Young

/-! # Volume cross terms in the two-stress identity -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

def Bounded (M : ℝ) (F : Amb n → ℝ) : Prop :=
  ∀ x, ‖x‖ = Real.sqrt n → |F x| ≤ M

theorem tensor_skew (hn : 0 < n) {Z V : Amb n → End n}
    (hZ : Continuous Z) (hV : Continuous V) (hF : Bounded M F) (hL : Bounded M L) :
    |∫ x, ⟪Geometry.tensorCoordinates (F x • V x - L x • Z x),
      Geometry.tensorCoordinates (Z x)⟫_ℝ ∂round n| ≤ 2*M*(tensE V + tensE Z) := by
  have hω := isotropic_round_stress hn
  apply two_costs (hω.integrable (cont_tensE hV)) (hω.integrable (cont_tensE hZ))
  filter_upwards [round_support n] with x hx
  simp only [map_sub,map_smul,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  exact skew_le (sq_nonneg _) (sq_nonneg _) (abs_pair _ _) (hF x hx) (hL x hx)

theorem gradient_skew (hn : 0 < n) (hf : ContDiff ℝ ∞ F) (hl : ContDiff ℝ ∞ L)
    (hF : Bounded M F) (hL : Bounded M L) :
    |∫ x, ⟪gradS F x, F x • gradS L x - L x • gradS F x⟫_ℝ ∂round n| ≤
      2*M*(volE L + volE F) := by
  have hω := isotropic_round_stress hn
  apply two_costs (hω.integrable ((contDiff_gradS hl).continuous.norm.pow 2))
    (hω.integrable ((contDiff_gradS hf).continuous.norm.pow 2))
  filter_upwards [round_support n] with x hx
  rw [real_inner_comm,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  exact skew_le (sq_nonneg _) (sq_nonneg _) (abs_pair _ _) (hF x hx) (hL x hx)

theorem normal_integrable (hn : 0 < n) (h : SmoothPair ρ A) (hg : ContDiff ℝ ∞ g) :
    Integrable (fun x => (ρ x * g x)^2 * (1 - hsSq (complement A x))) (round n) :=
  (isotropic_round_stress hn).integrable (((h.1.continuous.mul hg.continuous).pow 2).mul
    (continuous_const.sub (cont_tensE (U := complement A) (contDiff_proj.continuous.sub
      h.2.1.continuous))))

theorem scalar_skew {w b r f l d : ℝ} (hd : 0 ≤ d) (hf : |f| ≤ M) (hl : |l| ≤ M) :
    |r^2*b*(f*w-l*b)*d| ≤ 2*M*((r*w)^2*d+(r*b)^2*d) := by
  have h1 := skew_le (sq_nonneg w) (sq_nonneg b)
    (show 2*|w*b| ≤ w^2+b^2 from by
      rw [abs_mul]
      nlinarith only [sq_nonneg (|w|-|b|),sq_abs w,sq_abs b]) hf hl
  rw [show r^2*b*(f*w-l*b)*d = (r^2*d)*(f*(w*b)-l*b^2) by ring,
    abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg r) hd)]
  linarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg r) hd)]

theorem normal_skew (hn : 0 < n) (h : SmoothPair ρ A) (hw : ContDiff ℝ ∞ w)
    (hb : ContDiff ℝ ∞ b) (hF : Bounded M F) (hL : Bounded M L) :
    |∫ x, ρ x ^ 2 * b x * (F x * w x - L x * b x) *
      (1 - hsSq (complement A x)) ∂round n| ≤
        2*M*(normalDefect ρ A w + normalDefect ρ A b) := by
  apply two_costs (normal_integrable hn h hw) (normal_integrable hn h hb)
  filter_upwards [round_support n] with x hx
  exact scalar_skew (sub_nonneg.mpr (complement_hsSq_le_one hn hx
    (h.2.2.2 x hx).2.1)) (hF x hx) (hL x hx)

end YauGap.Transfer
