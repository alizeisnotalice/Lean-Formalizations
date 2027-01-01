module
public import Gap.Core.Transfer.Zero
public import Gap.Moving.KernelSpatialTransport

/-! # The initial Fisher cost with the true zero-set convention -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

def fisherDensity (A : Amb n → End n) (w : Amb n → ℝ) (x : Amb n) :=
  e A w x / w x

def stressSource (ρ : Amb n → ℝ) (A : Amb n → End n) (w : Amb n → ℝ) (x : Amb n) :=
  (ρ x*w x) • A x

theorem fisher_source (hn : 0 < n) (h : SmoothPair ρ A)
    (hw : ContDiff ℝ ∞ w) (h0 : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ w x) :
    Fisher (stressSource ρ A w) (ρ * fisherDensity A w) := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [round_support n] with x hx
    intro v
    obtain ⟨hr,ha,_⟩ := h.2.2.2 x hx
    change 0 ≤ ⟪(ρ x*w x) • A x v,v⟫_ℝ
    rw [real_inner_smul_left]
    exact mul_nonneg (mul_nonneg hr.le (h0 x hx)) (ha.2.2.1 _)
  · filter_upwards [round_support n] with x hx
    obtain ⟨hr,ha,_⟩ := h.2.2.2 x hx
    exact mul_nonneg hr.le (div_nonneg (ha.2.2.1 _) (h0 x hx))
  · filter_upwards [round_support n] with x hx
    intro v
    obtain ⟨hr,ha,_⟩ := h.2.2.2 x hx
    have hd : divTensor (stressSource ρ A w) x = ρ x • A x (gradS w x) :=
      round_div_weighted_chargeStress hn h hw hx
    change _ ≤ ⟪(ρ x*w x) • A x v,v⟫_ℝ * (ρ x*(e A w x/w x))
    rw [hd,real_inner_smul_left,real_inner_smul_left,mul_pow]
    rcases (h0 x hx).eq_or_lt with hz|hp
    · simp [← hz,grad_zero hn hw h0 hx hz.symm]
    · have hi := positiveSymmetric_CS (A x) ha.2.1 ha.2.2.1 (gradS w x) v
      apply (mul_le_mul_of_nonneg_left hi (sq_nonneg (ρ x))).trans
      unfold e
      exact le_of_eq (by field_simp)

theorem fisher_heat (hn : 0 < n) (t : NNReal) (h : SmoothPair ρ A)
    (hw : ContDiff ℝ ∞ w) (h0 : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ w x)
    (hc : Cost (weighted ρ) (fisherDensity A w) K) :
    let J := scalarRotationHeat hn t (ρ * fisherDensity A w)
    Fisher (tensorRotationHeat hn t (stressSource ρ A w)) J ∧ Cost (round n) J K := by
  have hT : ContDiff ℝ ∞ (stressSource ρ A w) := (h.1.mul hw).smul h.2.1
  have hi : Cost (round n) (ρ * fisherDensity A w) K := by
    refine ⟨integrable_densityTimes h hc.int,?_⟩
    exact (weighted_integral_eq_mul h _).ge.trans hc.le
  exact ⟨(fisher_source hn h hw h0).rotate hn t hT hi.int,scalar_cost hn t hi⟩

end YauGap.Transfer
