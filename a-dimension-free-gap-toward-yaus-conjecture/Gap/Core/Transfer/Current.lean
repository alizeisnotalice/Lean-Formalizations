module
public import Gap.Core.Transfer.Costs

/-! # Projection absorption from the actual divergence current -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

def projected (U : Amb n → End n) (p : Amb n → ℝ) (x : Amb n) : End n :=
  p x • proj x - U x

theorem smooth_projected (hU : IsRoundSymmetricTensor U) (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (projected U p) := (hp.smul contDiff_proj).sub hU.smooth

def projection (U : Amb n → End n) (p F : Amb n → ℝ) : ℝ :=
  ∫ x, e (projected U p) F x ∂round n

/-- A bound on the entire first variation, with no marker in its definition. -/
structure Fisher (T : Amb n → End n) (J : Amb n → ℝ) : Prop where
  positive : ∀ᵐ x ∂round n, ∀ v, 0 ≤ ⟪T x v,v⟫_ℝ
  nonneg : ∀ᵐ x ∂round n, 0 ≤ J x
  bound : ∀ᵐ x ∂round n, ∀ v, ⟪divTensor T x,v⟫_ℝ^2 ≤ ⟪T x v,v⟫_ℝ * J x

theorem rotate_young {a b f q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q)
    (ha : a^2 ≤ q*b) (hf : |f| ≤ M) :
    -f*a + 1/2*q ≤ q + (M^2/2)*b := by
  have hm := (abs_nonneg _).trans hf
  have hsq : |a| ≤ Real.sqrt q * Real.sqrt b := by
    rw [← Real.sqrt_mul hq,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ha
  have h1 : -f*a ≤ M * (Real.sqrt q * Real.sqrt b) := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_neg]
    exact mul_le_mul hf hsq (abs_nonneg _) hm
  have h2 := sq_nonneg (Real.sqrt q - M * Real.sqrt b)
  rw [sub_sq,mul_pow,Real.sq_sqrt hq,Real.sq_sqrt hb] at h2
  linarith only [h1,h2]

theorem current_le (hn : 0 < n) (h : SmoothPair ρ A)
    (hU : IsRoundSymmetricTensor U) (hp : ContDiff ℝ ∞ p) (hw : ContDiff ℝ ∞ w)
    (hF : Bounded M F) (hW : Bounded M w)
    {J : Amb n → ℝ} (hJ : Fisher (projected U p) J) :
    let R := twoStressR ρ A U w p
    ∀ᵐ x ∂round n, F x * ⟪divTensor R x,gradS F x⟫_ℝ + ⟪R x (gradS F x),gradS F x⟫_ℝ +
      1/2*e (projected U p) F x ≤
      2*M*(ρ x*e A w x + ρ x*e A F x) + (M^2/2)*J x := by
  dsimp only
  filter_upwards [round_support n,hJ.positive,hJ.nonneg,hJ.bound] with x hx hq hj hb
  have hr := (h.2.2.2 x hx).1.le
  have hA := (h.2.2.2 x hx).2.1
  have hf := hF x hx
  have hv := hW x hx
  have hcross := (le_abs_self _).trans (skew_le
    (hA.2.2.1 (gradS w x)) (hA.2.2.1 (gradS F x)) (quadratic_pair hA _ _) hf
    (show |-w x| ≤ M from by rwa [abs_neg]))
  have hrot := rotate_young hj (hq _) (hb (gradS F x)) hf
  have he : divTensor (twoStressR ρ A U w p) x =
      ρ x • A x (gradS w x) - divTensor (projected U p) x :=
    (divTensor_sub_smooth ((h.1.mul hw).smul h.2.1) (smooth_projected hU hp) x).trans
      (congrArg (fun v => v - divTensor (projected U p) x) (round_div_weighted_chargeStress hn h hw hx))
  rw [he]
  change _ + ⟪(ρ x*w x) • A x (gradS F x) - projected U p x (gradS F x),gradS F x⟫_ℝ + _ ≤ _
  simp only [e,inner_sub_left,
    real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left hcross hr,hrot]

end YauGap.Transfer
