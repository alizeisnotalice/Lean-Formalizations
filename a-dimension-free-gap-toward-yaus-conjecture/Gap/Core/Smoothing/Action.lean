module

public import Gap.Core.RoundVolume
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Orthogonal action, orbital probability and normalized Haar averages -/

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Metric Set
open scoped InnerProductSpace ENNReal Topology
namespace YauGap.Smoothing

open Rotation
variable {n : ℕ}

abbrev H (n : ℕ) : Measure (Orth n) := stabilizerLaw (0 : Amb n)

def op (U : Orth n) : End n := stabilizerValue 0 U

theorem op_apply (U : Orth n) (x : Amb n) : op U x = act U x := rfl

theorem op_isometry (n : ℕ) : Isometry (op (n := n)) := isometry_stabilizerValue _

theorem continuous_op (n : ℕ) : Continuous (op (n := n)) := (op_isometry n).continuous

theorem op_inj (n : ℕ) : Function.Injective (op (n := n)) := (op_isometry n).injective

@[simp] theorem op_one : op (1 : Orth n) = ContinuousLinearMap.id ℝ _ := rfl
@[simp] theorem op_mul (U V : Orth n) : op (U * V) = (op U).comp (op V) := rfl

theorem op_norm (U : Orth n) (x : Amb n) : ‖op U x‖ = ‖x‖ := (act U).norm_map x

theorem op_inner (U : Orth n) (x y : Amb n) :
    ⟪op U x, op U y⟫_ℝ = ⟪x,y⟫_ℝ := (act U).inner_map_map x y

def liftIso (e : Amb n ≃ₗᵢ[ℝ] Amb n) : Orth n :=
  ⟨Unitary.linearIsometryEquiv.symm e, map_zero _⟩

theorem liftIso_apply (e : Amb n ≃ₗᵢ[ℝ] Amb n) (x : Amb n) : op (liftIso e) x = e x := by
  change Unitary.linearIsometryEquiv (Unitary.linearIsometryEquiv.symm e) x = _
  rw [Unitary.linearIsometryEquiv.apply_symm_apply]

theorem transitive {x y : Amb n} (h : ‖x‖ = ‖y‖) : ∃ U : Orth n, op U x = y :=
  ⟨liftIso (ℝ ∙ (x - y))ᗮ.reflection, by rw [liftIso_apply, Submodule.reflection_sub h]⟩

theorem round_invariant (U : Orth n) :
    MeasurePreserving (op U) (round n) (round n) := by
  have h := measurePreserving_sphereIsometryMap_probability (act U)
  refine ⟨(op U).continuous.measurable, ?_⟩
  rw [round, Measure.map_map (op U).continuous.measurable (continuous_radial n).measurable]
  have he : op U ∘ radial n = radial n ∘ sphereIsometryMap (act U) := by
    funext x
    simp only [Function.comp_apply, radial, map_smul]
    rfl
  rw [he, ← Measure.map_map (continuous_radial n).measurable h.measurable, h.map_eq]

theorem orbit_eq_round (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (H n).map (fun U => op U x) = round n := by
  let r := Real.sqrt (n:ℝ)
  have hr : 0 < r := Real.sqrt_pos.2 (by exact_mod_cast hn)
  let u := r⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [show u = _ from rfl, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, hx]
    exact inv_mul_cancel₀ hr.ne'
  have he : (fun U : Orth n => op U x) =
      (fun z => r • z) ∘ (fun U => act U u) := by
    funext U
    simp only [Function.comp_apply, u, map_smul, smul_inv_smul₀ hr.ne', op_apply]
  have hm : Measurable (fun z : Amb n => r • z) := by fun_prop
  have hm' : Measurable (fun U : Orth n => act U u) :=
    (continuous_act.comp (continuous_id.prodMk continuous_const)).measurable
  rw [he, ← Measure.map_map hm hm', H, haar_orbit u hu,
    Measure.map_map hm measurable_subtypeVal]
  rfl

end YauGap.Smoothing
