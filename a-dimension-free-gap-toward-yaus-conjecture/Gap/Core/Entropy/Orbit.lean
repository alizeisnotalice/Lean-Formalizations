module
public import Gap.Core.Entropy.Joint
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # The heat orbit and its iterated Laplacians through time zero -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Entropy
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Endpoint
variable {n : ℕ} {f : Amb n → ℝ} {x : Amb n} {t : ℝ}

def U (f : Amb n → ℝ) (t : ℝ) := heatApply (kernel n) t f

@[simp] theorem U_zero (f : Amb n → ℝ) : U f 0 = f := by funext x; simp [U,heatApply]

theorem U_smooth (hn : 0 < n) (hf : ContDiff ℝ ∞ f) (ht : 0 ≤ t) : ContDiff ℝ ∞ (U f t) :=
  round_heat_slices_contDiff (actual_heat_kernel hn) hf ht

theorem U_joint (hn : 0 < n) (hf : ContDiff ℝ ∞ f) : Joint (U f) :=
  (heat_solves hn hf).1

theorem U_pos (hn : 0 < n) (hf : Continuous f) (hp : ∀ z ∈ shell n, 0 < f z)
    (ht : 0 ≤ t) (hx : x ∈ shell n) : 0 < U f t x := by
  obtain ⟨a,ha,h⟩ := positive_floor hf hp
  have hc := round_heat_apply_mono hn ht (continuous_const (y := a)) hf (fun y hy => (h y hy).le) hx
  rw [round_heat_apply_const hn ht hx] at hc
  exact ha.trans_le hc

theorem U_lap (hn : 0 < n) (hf : ContDiff ℝ ∞ f) (ht : 0 ≤ t) (hx : x ∈ shell n) :
    U (lapS f) t x = lapS (U f t) x := by
  rcases ht.eq_or_lt with rfl|ht
  · simp
  · exact (round_heat_laplacian_commute hn ht hf hx).symm

theorem U_deriv (hn : 0 < n) (hf : ContDiff ℝ ∞ f) (ht : 0 < t) (hx : x ∈ shell n) :
    HasDerivAt (fun r => U f r x) (U (lapS f) t x) t := by
  rw [U_lap hn hf ht.le hx]
  exact (heat_solves hn hf).2.2.2 t ht x hx

theorem U_mass (hn : 0 < n) (hf : Continuous f) (ht : 0 ≤ t) :
    (∫ x, U f t x ∂round n) = ∫ x, f x ∂round n := by
  rcases ht.eq_or_lt with rfl|ht
  · simp
  rw [U,integral_heatApply_eq_density (isotropic_round_stress hn) (actual_heat_kernel hn) hf ht]
  apply integral_congr_ae
  filter_upwards [round_support n] with y hy
  have he : (∫ x, kernel n t x y ∂round n) = 1 := by
    simp_rw [kernel_symm t _ y]
    exact kernel_mass hn ht hy
  rw [he,one_mul]

theorem U_log_joint (hn : 0 < n) (hf : ContDiff ℝ ∞ f) (hp : ∀ z ∈ shell n, 0 < f z) :
    Joint (fun t x => Real.log (U f t x)) := by
  have h := U_joint hn hf
  unfold Joint at *
  exact h.log (fun p hq => (U_pos hn hf.continuous hp hq.1 hq.2).ne')

theorem U_entropy_continuous (hn : 0 < n) (hf : ContDiff ℝ ∞ f) :
    ContinuousOn (fun t => entropy (round n) (U f t)) (Ici 0) := by
  have h := U_joint hn hf
  have hj : Joint (fun t x => U f t x * Real.log (U f t x)) :=
    Real.continuous_mul_log.comp_continuousOn h
  exact hj.continuous_integral.sub
    (Real.continuous_mul_log.comp_continuousOn h.continuous_integral)

end YauGap.Entropy
