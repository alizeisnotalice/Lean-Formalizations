module
public import Gap.Core.Transfer.Volume

/-! # Positive integral estimates for stresses and rotated currents -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

structure Cost {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (K : ℝ) : Prop where
  int : Integrable f μ
  le : (∫ x, f x ∂μ) ≤ K

namespace Cost
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b : X → ℝ} {c : ℝ}

theorem add (ha : Cost μ a K) (hb : Cost μ b H) :
    Cost μ (fun x => a x + b x) (K+H) := by
  refine ⟨ha.int.add hb.int,?_⟩
  rw [integral_add ha.int hb.int]
  exact add_le_add ha.le hb.le

theorem mul (ha : Cost μ a K) (hc : 0 ≤ c) :
    Cost μ (fun x => c*a x) (c*K) := by
  refine ⟨ha.int.const_mul c,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ha.le hc

theorem upper (ha : Cost μ a K) (hb : Integrable b μ) (hle : ∀ᵐ x ∂μ, b x ≤ a x) :
    (∫ x, b x ∂μ) ≤ K :=
  (integral_mono_ae hb ha.int hle).trans ha.le

theorem lower (ha : Cost μ a K) (hb : Integrable b μ) (hle : ∀ᵐ x ∂μ, |b x| ≤ a x) :
    |∫ x, b x ∂μ| ≤ K :=
  (abs_integral_le_integral_abs).trans (ha.upper hb.abs hle)

theorem absorb (ha : Cost μ a K) {d : X → ℝ} (hb : Integrable b μ)
    (hd : Integrable d μ) (hle : ∀ᵐ x ∂μ, b x + (1/2 : ℝ)*d x ≤ a x) :
    (∫ x, b x ∂μ) + 1/2*(∫ x, d x ∂μ) ≤ K := by
  rw [← integral_const_mul,← integral_add hb (hd.const_mul _)]
  exact ha.upper (hb.add (hd.const_mul _)) hle
end Cost

def e (A : Amb n → End n) (f : Amb n → ℝ) (x : Amb n) : ℝ :=
  ⟪A x (gradS f x),gradS f x⟫_ℝ

theorem cont_e (h : SmoothPair ρ A) (hf : ContDiff ℝ ∞ f) : Continuous (e A f) :=
  (h.2.1.continuous.clm_apply (contDiff_gradS hf).continuous).inner (contDiff_gradS hf).continuous

theorem cost_energy (h : SmoothPair ρ A) (hf : ContDiff ℝ ∞ f)
    (he : energy (weighted ρ) A f ≤ H) : Cost (weighted ρ) (e A f) H :=
  ⟨h.2.2.1.integrable (cont_e h hf),(Mixed.intrinsic_grad h f f).le.trans he⟩

theorem cost_volume (hn : 0 < n) (h : SmoothPair ρ A) (hf : ContDiff ℝ ∞ f)
    (he : energy (weighted ρ) A f ≤ H) : Cost (round n) (fun x => ρ x * e A f x) H := by
  refine ⟨(isotropic_round_stress hn).integrable (h.1.continuous.mul (cont_e h hf)),?_⟩
  rw [← weighted_integral_eq_mul h]
  exact (cost_energy h hf he).le

end YauGap.Transfer
