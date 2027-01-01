module
public import Gap.Core.Poisson.Pairing

/-! # The classical Poisson solution with a global ambient representative -/

@[expose] public noncomputable section
open MeasureTheory Filter Metric Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Poisson
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Hodge YauGap.Limit
open YauGap.Moving YauGap.Endpoint YauGap.Entropy
variable {n : ℕ}

def pull (n : ℕ) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) : SmoothSphereTests n :=
  ⟨fun z => f (Real.sqrt n • z), hf.comp ((Real.sqrt n) • ContinuousLinearMap.id ℝ (Amb n)).contDiff⟩

theorem undo_pull (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    physicalSmoothTest n (pull n hf) = f := by
  funext x
  change f (Real.sqrt n • (Real.sqrt n)⁻¹ • x) = f x
  rw [smul_inv_smul₀ (Real.sqrt_pos.mpr (show (0:ℝ) < n by exact_mod_cast hn)).ne']

theorem weak_sol (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hm : (∫ x, f x ∂round n) = 0) :
    ∃ u : Amb n → ℝ, ContDiff ℝ ∞ u ∧ (∫ x, u x ∂round n) = 0 ∧
      ∀ v : Amb n → ℝ, ContDiff ℝ ∞ v →
        (∫ y, lapS u y * v y ∂round n) = -(∫ y, f y * v y ∂round n) := by
  let g := fun x => -(n:ℝ)*f x
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul hf
  let G := unitPhysicalCoefficient n g hg.continuous
  have hG : roundAverage n G = 0 := by
    rw [show G = unitPhysicalCoefficient n g hg.continuous from rfl,average_dilation]
    unfold g
    rw [integral_const_mul,hm,mul_zero]
  obtain ⟨U,hU⟩ := smooth_image (inverse n) (fun e => inverse_rotate e hn)
    (SmoothSphereTests.smooth (pull n hg))
  change smoothUnitRestrict n U = inverse n G at hU
  refine ⟨physicalSmoothTest n U,smooth_physicalSmoothTest n U,?_,?_⟩
  · rw [← average_restrict hn,hU,inverse_centered hn]
  intro v hv
  have he := lap_eq_of_inverse hn hG hU (pull n hv)
  rw [avg_pair hn,undo_pull hn hv] at he
  have hprod : G * smoothUnitRestrict n (pull n hv) =
      unitPhysicalCoefficient n (fun x => g x*v x) (hg.continuous.mul hv.continuous) := rfl
  rw [hprod,average_dilation] at he
  unfold g at he
  simp only [mul_assoc,integral_neg,integral_const_mul,neg_mul] at he
  apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by positivity)
  rw [he,mul_neg]

theorem unique_by_tests (hn : 0 < n) {u f : Amb n → ℝ} (hu : ContDiff ℝ ∞ u)
    (hf : ContDiff ℝ ∞ f) (he : ∀ v : Amb n → ℝ, ContDiff ℝ ∞ v →
      (∫ y, lapS u y * v y ∂round n) = -(∫ y, f y * v y ∂round n)) :
    ∀ x, ‖x‖ = Real.sqrt n → -lapS u x = f x := by
  let w := fun y => lapS u y + f y
  have hd := Geometry.contDiff_lapS hu
  have hw : ContDiff ℝ ∞ w := hd.add hf
  have h := isotropic_round_stress hn
  have hz : (∫ y, w y ^ 2 ∂round n) = 0 := by
    have hi : Integrable (fun z => lapS u z * w z) (round n) :=
      h.integrable (hd.continuous.mul hw.continuous)
    have hj : Integrable (fun z => f z * w z) (round n) :=
      h.integrable (hf.continuous.mul hw.continuous)
    have hp (z) : w z ^ 2 = lapS u z*w z + f z*w z := by rw [← add_mul,sq]
    simp only [hp]
    rw [integral_add hi hj,he w hw,neg_add_cancel]
  have ha := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg (w z))
    (h.integrable (hw.continuous.pow 2))).mp hz
  intro x hx
  have ho : w x ^ 2 = 0 := round_eq_on_sphere_of_ae hn (hw.continuous.pow 2) continuous_const ha hx
  exact neg_eq_iff_add_eq_zero.mpr (sq_eq_zero_iff.mp ho)

end YauGap.Poisson

namespace YauGap

theorem smooth_poisson_centered {n : ℕ} (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hm : (∫ x, f x ∂round n) = 0) :
    ∃ u : Amb n → ℝ, ContDiff ℝ ∞ u ∧ (∫ x, u x ∂round n) = 0 ∧
      ∀ x, ‖x‖ = Real.sqrt n → -lapS u x = f x := by
  obtain ⟨u,hu,h0,he⟩ := Poisson.weak_sol hn hf hm
  exact ⟨u,hu,h0,Poisson.unique_by_tests hn hu hf he⟩

theorem smooth_poisson {n : ℕ} (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hm : (∫ x, f x ∂round n) = 0) :
    ∃ u : Amb n → ℝ, ContDiff ℝ ∞ u ∧ ∀ x, ‖x‖ = Real.sqrt n → -lapS u x = f x := by
  obtain ⟨u,hu,_,he⟩ := smooth_poisson_centered hn hf hm
  exact ⟨u,hu,he⟩

end YauGap
