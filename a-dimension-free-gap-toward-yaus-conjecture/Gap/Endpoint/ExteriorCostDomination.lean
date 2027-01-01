module

public import Gap.Endpoint.SkewIntrinsicProducts

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery Mixed InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Squared bounded physical values preserve the integrability of
fixed nonnegative energy densities and bound their product cost. -/
theorem integral_squared_multiplier_le
    {f d : Ω → ℝ} {M : ℝ}
    (hf : AEStronglyMeasurable f μ) (hM : ∀ᵐ x ∂μ, |f x| ≤ M)
    (hd : Integrable d μ) (hd₀ : ∀ᵐ x ∂μ, 0 ≤ d x) :
    Integrable (fun x => (f x)^2*d x) μ ∧
      (∫ x,(f x)^2*d x ∂μ) ≤ M^2*(∫ x,d x ∂μ) := by
  have hM₂ : ∀ᵐ x ∂μ, ‖(f x)^2‖ ≤ M^2 := hM.mono fun x hx => by
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h := (hd.bdd_mul (hf.pow 2) hM₂)
  refine ⟨h,?_⟩
  rw [← integral_const_mul]
  apply integral_mono_ae h (hd.const_mul _)
  filter_upwards [hM₂,hd₀] with x hx hy
  rw [Real.norm_of_nonneg (sq_nonneg _)] at hx
  exact mul_le_mul_of_nonneg_right hx hy

/-- A pointwise upper bound on the squared multiplier can be used on
a whole time section. This keeps the actual bounding function in the
integral so that its log-time overlap can be applied afterwards. -/
theorem integral_squared_multiplier_of_bound
    {f g d : Ω → ℝ} {M N K : ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hM : ∀ᵐ x ∂μ, |f x| ≤ M) (hN : ∀ᵐ x ∂μ, ‖g x‖ ≤ N)
    (hd : Integrable d μ) (hd₀ : ∀ᵐ x ∂μ, 0 ≤ d x)
    (hPt : ∀ᵐ x ∂μ, (f x)^2 ≤ K*g x) :
    (∫ x,(f x)^2*d x ∂μ) ≤ K*(∫ x,g x*d x ∂μ) := by
  rw [← integral_const_mul]
  refine integral_mono_ae (integral_squared_multiplier_le hf hM hd hd₀).1
    ((hd.bdd_mul hg hN).const_mul K) ?_
  filter_upwards [hPt,hd₀] with x hx hy
  exact (mul_le_mul_of_nonneg_right hx hy).trans_eq (by ring)

/-- Group volume derivative, corrected Hessian and complementary
defect in the same fixed spatial density, without a Sobolev norm
containing any separate approximation. -/
def exteriorVolumeDensity {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (pair : SmoothPair ρ A) (s : ℝ) (u : RoundDomain n) (x : Amb n) : ℝ :=
  (2/s)*(‖roundGraphCorrectedTensor A pair.2.1.continuous s u x‖^2+
    ‖roundGraphNormalDefect A pair.2.1.continuous s u x‖^2)+2*s*‖roundH2Gradient u x‖^2

theorem exteriorVolumeDensity_nonneg {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (pair : SmoothPair ρ A) {s : ℝ} (hs : 0 ≤ s) (u : RoundDomain n) (x : Amb n) :
    0 ≤ exteriorVolumeDensity pair s u x := by unfold exteriorVolumeDensity; positivity

theorem exteriorVolumeDensity_integrable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (pair : SmoothPair ρ A) (s : ℝ) (u : RoundDomain n) :
    Integrable (exteriorVolumeDensity pair s u) (round n) :=
  (((Lp.memLp (roundGraphCorrectedTensor A pair.2.1.continuous s u)).integrable_norm_pow (by norm_num)).add
    ((Lp.memLp (roundGraphNormalDefect A pair.2.1.continuous s u)).integrable_norm_pow (by norm_num))).const_mul
    (2/s) |>.add (((Lp.memLp (roundH2Gradient u)).integrable_norm_pow (by norm_num)).const_mul (2*s))

end YauGap.Endpoint
