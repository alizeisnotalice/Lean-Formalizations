module

public import Gap.Endpoint.LocalizedWeakProduct

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ}

/-- A genuine spatial cutoff with values in [0,1] and first jet supported on
its nonzero set. The value, gradient and Laplacian have the round weak
interpretation of the common activation. -/
structure PhysicalCutoff (n : ℕ) where
  value : Amb n → ℝ
  gradient : Amb n → Amb n
  laplacian : Amb n → ℝ
  weak : BoundedWeakRound value gradient laplacian 1
  measurable : Measurable value
  nonnegative : ∀ᵐ y ∂round n, 0 ≤ value y
  gradient_zero : ∀ᵐ y ∂round n, value y = 0 → gradient y = 0

def PhysicalCutoff.derivativeSource (q : PhysicalCutoff n) : Amb n → ℝ :=
  fun y => |q.laplacian y|+‖q.gradient y‖^2

theorem PhysicalCutoff.derivativeSource_integrable (q : PhysicalCutoff n) :
    Integrable q.derivativeSource (round n) :=
  q.weak.integrable.abs.add (q.weak.jet.2.1.integrable_norm_pow (p := 2) (by norm_num))

theorem PhysicalCutoff.nonnegative_le_one (q : PhysicalCutoff n) :
    ∀ᵐ y ∂round n, q.value y ∈ Icc 0 1 := by
  filter_upwards [q.nonnegative,q.weak.abs_bound] with y hy hb
  exact ⟨hy,(le_abs_self _).trans hb⟩

theorem nonnegative_cutoff_deriv_zero {φ : ℝ → ℝ} (hφ : ∀ y, 0 ≤ φ y)
    {x : ℝ} (hx : φ x = 0) : deriv φ x = 0 := by
  have hm : IsLocalMin φ x := Eventually.of_forall fun y => hx ▸ hφ y
  exact hm.deriv_eq_zero

def PhysicalCutoff.ofGraphProfile (hn : 0 < n) (u : RoundDomain n)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφC : HasCompactSupport φ)
    (hφB : ∀ y, φ y ∈ Icc 0 1) : PhysicalCutoff n where
  value := weakProfile u φ
  gradient := weakProfileGradient u φ
  laplacian := weakProfileLaplacian u φ
  weak := BoundedWeakRound.profile (hn := hn) u hφ hφC
    (Eventually.of_forall fun y => by
      change |φ (roundH2Value u y)| ≤ 1
      rw [abs_of_nonneg (hφB _).1]
      exact (hφB _).2)
  measurable := hφ.continuous.measurable.comp (Lp.stronglyMeasurable (roundH2Value u)).measurable
  nonnegative := Eventually.of_forall fun _ => (hφB _).1
  gradient_zero := Eventually.of_forall fun y hy => by
    change φ (roundH2Value u y) = 0 at hy
    change deriv φ (roundH2Value u y) • roundH2Gradient u y = 0
    rw [nonnegative_cutoff_deriv_zero (fun y => (hφB y).1) hy,zero_smul]

def PhysicalCutoff.mul (hn : 0 < n) (a b : PhysicalCutoff n) : PhysicalCutoff n where
  value := a.value*b.value
  gradient y := b.value y • a.gradient y+a.value y • b.gradient y
  laplacian y := a.laplacian y*b.value y+b.laplacian y*a.value y+2*⟪a.gradient y,b.gradient y⟫_ℝ
  weak := by simpa only [one_mul] using a.weak.mul (hn := hn) b.weak (by norm_num) (by norm_num)
  measurable := a.measurable.mul b.measurable
  nonnegative := (a.nonnegative.and b.nonnegative).mono fun _ hy => mul_nonneg hy.1 hy.2
  gradient_zero := by
    filter_upwards [a.gradient_zero,b.gradient_zero] with y hga hgb hy
    change a.value y*b.value y = 0 at hy
    rcases mul_eq_zero.mp hy with hz|hz
    · simp only [hga hz,hz,smul_zero,zero_smul,zero_add]
    · simp only [hgb hz,hz,smul_zero,zero_smul,zero_add]

theorem PhysicalCutoff.mul_inner_support (hn : 0 < n) (a b : PhysicalCutoff n)
    {S : Set (Amb n)} (hSupp : ∀ᵐ y ∂round n, a.value y ≠ 0 → y ∈ S) :
    ∀ᵐ y ∂round n, (a.mul hn b).value y ≠ 0 → y ∈ S := by
  filter_upwards [hSupp] with y hy hyN
  exact hy (by rintro hz; exact hyN (by change a.value y*b.value y = 0; rw [hz,zero_mul]))

/-- The next factor uses only its multiplied derivative budget on
the preceding cutoff's support. -/
theorem PhysicalCutoff.mul_heat_budget (hn : 0 < n) (a b : PhysicalCutoff n)
    {t A B : ℝ} {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {S : Set (Amb n)} (hS : MeasurableSet S)
    (hSupp : ∀ᵐ y ∂round n, a.value y ≠ 0 → y ∈ S)
    (hOld : positiveHeatPrimitive n t a.derivativeSource x ≤ ENNReal.ofReal A)
    (hNew : positiveHeatPrimitive n t (S.indicator b.derivativeSource) x ≤ ENNReal.ofReal B) :
    positiveHeatPrimitive n t (a.mul hn b).derivativeSource x ≤ ENNReal.ofReal (3*(A+B)) := by
  have hSupport : ∀ᵐ y ∂round n, y ∉ S → a.value y = 0 ∧ a.gradient y = 0 := by
    filter_upwards [hSupp,a.gradient_zero] with y hy hg hNot
    have hz : a.value y = 0 := by by_contra he; exact hNot (hy he)
    exact ⟨hz,hg hz⟩
  exact localized_weak_product_budget hn a.weak b.weak hx hA hB hS hSupport hOld hNew

/-- The budget takes the exact positive source required by the next
square absorption step, with a fixed factor. -/
theorem PhysicalCutoff.square_cutoff_budget (hn : 0 < n) (a : PhysicalCutoff n)
    {t A : ℝ} {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (h : positiveHeatPrimitive n t a.derivativeSource x ≤ ENNReal.ofReal A) :
    positiveHeatPrimitive n t (fun y => 2*|a.laplacian y|+14*‖a.gradient y‖^2) x ≤ ENNReal.ofReal (14*A) := by
  have hF := (a.weak.integrable.abs.const_mul 2).add
    ((a.weak.jet.2.1.integrable_norm_pow (p := 2) (by norm_num)).const_mul 14)
  have hP : (fun y => 2*|a.laplacian y|+14*‖a.gradient y‖^2) ≤ᵐ[round n]
      (14:ℝ) • a.derivativeSource := Eventually.of_forall fun y => by
    change 2*|a.laplacian y|+14*‖a.gradient y‖^2 ≤ 14*(|a.laplacian y|+‖a.gradient y‖^2)
    linarith only [abs_nonneg (a.laplacian y)]
  apply (positiveHeatPrimitive_mono_source hn hx hF (a.derivativeSource_integrable.const_mul 14) hP).trans
  change positiveHeatPrimitive n t ((14:ℝ) • a.derivativeSource) x ≤ _
  rw [positiveHeatPrimitive_smul n (by norm_num : (0:ℝ) ≤ 14),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 14)]
  exact mul_le_mul' le_rfl h

end YauGap.Endpoint
