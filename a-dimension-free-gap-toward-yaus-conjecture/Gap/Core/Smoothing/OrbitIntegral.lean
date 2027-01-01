module

public import Gap.Core.Smoothing.Reflection
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Eliminating the auxiliary Haar variable -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped InnerProductSpace
namespace YauGap.Smoothing

variable {n : ℕ}

theorem continuous_average {X Y F : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Y} [IsFiniteMeasure μ] {f : X → Y → F} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => ∫ y, f x y ∂μ) := by
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := μ) hf isCompact_univ)

theorem integrate_compact {X F : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup F]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → F} (hf : Continuous f) :
    Integrable f μ := by
  simpa only [IntegrableOn, Measure.restrict_univ] using
    hf.continuousOn.integrableOn_compact (μ := μ) isCompact_univ

theorem orbit_integral (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {F : Amb n → Orth n → ℝ} (hf : Continuous (Function.uncurry F))
    (g : Orth n → ℝ) (w : Orth n → ℝ) (R : Orth n → Orth n)
    (he : ∀ V U, F (op V x) (V * U) = w U * g (V * R U)) :
    (∫ y, ∫ U, F y U ∂H n ∂round n) =
      (∫ U, w U ∂H n) * ∫ V, g V ∂H n := by
  have heval : Continuous (fun V : Orth n => op V x) :=
    (continuous_op n).clm_apply continuous_const
  have hi : Continuous (fun y => ∫ U, F y U ∂H n) := continuous_average hf
  have hprod : Integrable (Function.uncurry
      (fun V U : Orth n => F (op V x) (V * U))) ((H n).prod (H n)) := by
    apply integrate_compact
    exact hf.comp ((heval.comp continuous_fst).prodMk (continuous_fst.mul continuous_snd))
  rw [← orbit_eq_round hn hx, integral_map heval.measurable.aemeasurable hi.aestronglyMeasurable]
  calc
    _ = ∫ V, ∫ U, F (op V x) (V * U) ∂H n ∂H n := by
      congr 1
      funext V
      exact (integral_mul_left_eq_self (F (op V x)) V).symm
    _ = ∫ U, ∫ V, F (op V x) (V * U) ∂H n ∂H n := integral_integral_swap hprod
    _ = _ := by simp_rw [he, integral_const_mul, integral_mul_right_eq_self, integral_mul_const]

/-- A reference point to record scalar normalizations, independent of the input stress. -/
def pole (n : ℕ) : Amb n := Real.sqrt n • EuclideanSpace.basisFun (Fin (n+2)) ℝ 0

theorem pole_norm (n : ℕ) : ‖pole n‖ = Real.sqrt n := by
  rw [pole, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    (EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one, mul_one]

def orbitMass (n p : ℕ) : ℝ :=
  ∫ U, weight (pole n) (pole n) (op U) ^ p ∂H n

theorem orbitMass_eq {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (p : ℕ) :
    (∫ U, weight x x (op U) ^ p ∂H n) = orbitMass n p := by
  obtain ⟨V,hV⟩ := transitive (hx.trans (pole_norm n).symm)
  rw [orbitMass, ← hV]
  have h1 := integral_mul_left_eq_self (μ := H n)
    (fun U => weight (op V x) (op V x) (op U) ^ p) V
  have h2 := integral_mul_right_eq_self (μ := H n)
    (fun U => weight (op V x) (op V x) (op (V*U)) ^ p) V⁻¹
  rw [← h1, ← h2]
  congr 1
  funext U
  have he : (op (V * (U * V⁻¹))) (op V x) = op V (op U x) := by
    change op ((V * (U * V⁻¹)) * V) x = _
    rw [mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
    rfl
  simp only [weight, he, ← map_sub, op_inner]

theorem orbitMass_pos (hn : 0 < n) (p : ℕ) : 0 < orbitMass n p := by
  let x := pole n
  obtain ⟨V,hV⟩ := transitive (norm_neg x).symm
  have hw : Continuous (fun U : Orth n => weight x x (op U) ^ p) := by
    simp only [weight_eq]
    exact (((continuous_op n).clm_apply continuous_const).sub continuous_const).norm.pow 2 |>.pow p
  have hp : 0 < ‖x‖ := by rw [show x = _ from rfl, pole_norm]; positivity
  apply integral_pos_of_integrable_nonneg_ne_zero (x := V) hw (integrate_compact hw)
    (fun U => pow_nonneg (weight_nonneg _ _ _) _)
  rw [weight_eq, hV]
  apply pow_ne_zero
  apply pow_ne_zero
  apply norm_ne_zero_iff.mpr
  intro he
  have eq := congrArg (fun v => ⟪v, x⟫_ℝ) he
  simp only [inner_sub_left, inner_neg_left, inner_zero_left, real_inner_self_eq_norm_sq] at eq
  nlinarith [sq_pos_of_pos hp]

end YauGap.Smoothing
