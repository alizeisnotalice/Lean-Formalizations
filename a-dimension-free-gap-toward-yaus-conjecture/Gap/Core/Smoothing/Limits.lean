module
public import Gap.Core.Smoothing.Mixture
public import Gap.Core.Smoothing.Concentration
public import Gap.Core.Normalization

/-! # Smooth positive approximation with one joint sequence for all moments -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Smoothing
variable {n : ℕ} {τ : Measure (Amb n)} {A : Amb n → End n}

def mixing (n k : ℕ) : ℝ := (1 / ((k : ℝ) + 1)) * total n k

theorem mixing_pos (hn : 0 < n) (k : ℕ) : 0 < mixing n k :=
  mul_pos (by positivity) (total_pos hn k)

theorem mix_divide {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (J w d : ℝ) :
    (a * J + d * (a * b) * w) / (a * b + d * (a * b)) = (J / b + d * w) / (1 + d) := by
  rw [show a*b+d*(a*b) = (a*b)*(1+d) by ring,
    show a * J + d * (a * b) * w = (a*b)*(J/b + d*w) by field_simp]
  exact mul_div_mul_left _ _ (mul_pos ha hb).ne'

theorem mixed_limit (hn : 0 < n) {g : Orth n → ℝ} (hg : Continuous g) (w : ℝ) :
    Tendsto (fun k : ℕ =>
      (orbitMass n (2*k+2) * (∫ U, peak U ^ k * g U ∂H n) + mixing n k * w) /
        (total n k + mixing n k)) atTop (𝓝 (g 1)) := by
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hl := ((peak_concentrates hg).add (ht.mul_const w)).div
    (ht.const_add 1) (by norm_num)
  simp only [zero_mul, add_zero, div_one] at hl
  simp only [mixing, total, mix_divide (orbitMass_pos hn _) (peakMass_pos _ _)]
  exact hl

def approxLaw (τ : Measure (Amb n)) (k : ℕ) : Measure (Amb n) :=
  weighted (density τ k (mixing n k))

def approxField (τ : Measure (Amb n)) (A : Amb n → End n) (k : ℕ) :=
  field τ A k (mixing n k)

theorem approxPair (hn : 0 < n) (h : IsStress τ A) (k : ℕ) :
    SmoothPair (density τ k (mixing n k)) (approxField τ A k) :=
  smoothPair hn h k (mixing_pos hn k)

theorem approxStress (hn : 0 < n) (h : IsStress τ A) (k : ℕ) :
    IsStress (approxLaw τ k) (approxField τ A k) := (approxPair hn h k).2.2.1

theorem mass_limit (hn : 0 < n) (h : IsStress τ A) {f : Amb n → ℝ} (hf : Continuous f) :
    Tendsto (fun k => ∫ x, f x ∂approxLaw τ k) atTop (𝓝 (∫ x, f x ∂τ)) := by
  have he : alongMass τ f 1 = ∫ x, f x ∂τ := rfl
  rw [← he]
  refine (mixed_limit hn (continuous_alongMass h hf) (∫ x, f x ∂round n)).congr' ?_
  filter_upwards with k
  rw [approxLaw, mass_formula hn h k (mixing_pos hn k) hf, rawMass_test hn h k hf]

theorem push_one (T : End n) : push (op (1 : Orth n)) T = T := by
  ext1 u
  rw [push_apply, inv_one, op_one]
  rfl

theorem tensor_limit (hn : 0 < n) (h : IsStress τ A)
    {f : Amb n → End n →L[ℝ] ℝ} (hf : Continuous f) :
    Tendsto (fun k => ∫ x, f x (approxField τ A k x) ∂approxLaw τ k)
      atTop (𝓝 (∫ x, f x (A x) ∂τ)) := by
  have he : alongTensor τ A f 1 = ∫ x, f x (A x) ∂τ := by
    simp only [alongTensor, push_one]
    rfl
  rw [← he]
  refine (mixed_limit hn (continuous_alongTensor h hf)
    (∫ x, f x (Geometry.isotropicStress x) ∂round n)).congr' ?_
  filter_upwards with k
  rw [approxLaw, approxField, field_formula hn h k (mixing_pos hn k) hf, rawTensor_test hn h k hf]

theorem energy_limit (hn : 0 < n) (h : IsStress τ A) {v : Amb n → ℝ} (hv : ContDiff ℝ ∞ v) :
    Tendsto (fun k => energy (approxLaw τ k) (approxField τ A k) v) atTop (𝓝 (energy τ A v)) := by
  have hg : Continuous (gradient v) :=
    (InnerProductSpace.toDual ℝ (Amb n)).symm.continuous.comp (hv.continuous_fderiv (by simp))
  simpa only [energy, slot_apply] using tensor_limit hn h (continuous_slot hg hg)

theorem variance_limit (hn : 0 < n) (h : IsStress τ A) {v : Amb n → ℝ} (hv : Continuous v) :
    Tendsto (fun k => variance (approxLaw τ k) v) atTop (𝓝 (variance τ v)) := by
  simp only [h.variance_eq hv, (approxStress hn h _).variance_eq hv]
  exact (mass_limit hn h (hv.pow 2)).sub ((mass_limit hn h hv).pow 2)

end YauGap.Smoothing
