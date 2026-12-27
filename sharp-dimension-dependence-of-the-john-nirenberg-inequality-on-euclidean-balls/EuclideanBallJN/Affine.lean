module

public import EuclideanBallJN.Balls
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}

def unitBall (d : ℕ) : Ball d := ⟨0, 1, one_pos⟩

def Ball.law (B : Ball d) : Measure (Point d) :=
  (volume B.region)⁻¹ • volume.restrict B.region

instance (B : Ball d) : IsProbabilityMeasure B.law :=
  ⟨by rw [Ball.law, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel B.vpos.ne' B.vfinite.ne]⟩

theorem Ball.law_real (B : Ball d) (E : Set (Point d)) : B.law.real E = B.prob E := by
  rw [Ball.law, Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, Measure.restrict_apply' B.meas, inter_comm, Ball.prob, div_eq_inv_mul]
  rfl

theorem Ball.law_integral (B : Ball d) (f : Point d → ℝ) :
    (∫ x, f x ∂B.law) = mean B f := by
  rw [Ball.law, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, mean_eq, div_eq_inv_mul]
  rfl

theorem Ball.ae_region (B : Ball d) : ∀ᵐ x ∂B.law, x ∈ B.region :=
  Measure.ae_smul_measure (ae_restrict_mem B.meas) (volume B.region)⁻¹

theorem Ball.mem_law {q : ℝ≥0∞} (hf : MemLp f q (volume.restrict B.region)) :
    MemLp f q B.law :=
  hf.smul_measure (ENNReal.inv_ne_top.mpr B.vpos.ne')

def Ball.affine (Q : Ball d) (x : Point d) := Q.center + Q.radius • x

def Ball.push (Q B : Ball d) : Ball d :=
  ⟨Q.affine B.center, Q.radius * B.radius, mul_pos Q.pos B.pos⟩

theorem Ball.push_unit (Q : Ball d) : Q.push (unitBall d) = Q := by
  simp [push, unitBall, affine]

theorem Ball.affine_embedding (Q : Ball d) : MeasurableEmbedding Q.affine :=
  (MeasurableEquiv.addLeft Q.center).measurableEmbedding.comp
    (Homeomorph.smul (α := Point d) (Units.mk0 Q.radius Q.pos.ne')).toMeasurableEquiv.measurableEmbedding

theorem Ball.affine_surj (Q : Ball d) : Function.Surjective Q.affine := by
  intro y
  refine ⟨Q.radius⁻¹ • (y - Q.center), ?_⟩
  rw [Ball.affine, smul_inv_smul₀ Q.pos.ne', add_sub_cancel]

theorem Ball.preimage_push (Q B : Ball d) : Q.affine ⁻¹' (Q.push B).region = B.region := by
  ext x
  simp only [mem_preimage, region, push, affine, mem_ball, dist_eq_norm, add_sub_add_left_eq_sub,
    ← smul_sub, norm_smul, Real.norm_of_nonneg Q.pos.le, mul_lt_mul_iff_right₀ Q.pos]

theorem Ball.push_mono (Q : Ball d) {B B' : Ball d} (h : B.region ⊆ B'.region) :
    (Q.push B).region ⊆ (Q.push B').region := by
  intro y
  obtain ⟨x, rfl⟩ := Q.affine_surj y
  change x ∈ Q.affine ⁻¹' (Q.push B).region → x ∈ Q.affine ⁻¹' (Q.push B').region
  rw [Q.preimage_push, Q.preimage_push]
  exact fun hx => h hx

theorem Ball.affine_map (Q : Ball d) : Measure.map Q.affine volume =
    ENNReal.ofReal ((Q.radius ^ d)⁻¹) • volume := by
  have h : 0 < Q.radius := Q.pos
  have hu : Measurable (fun x : Point d => Q.center + x) := measurable_const.add measurable_id
  have hv : Measurable (fun x : Point d => Q.radius • x) := by fun_prop
  change Measure.map ((fun x => Q.center + x) ∘ (fun x => Q.radius • x)) volume = _
  rw [← Measure.map_map hu hv, Measure.map_addHaar_smul volume h.ne',
    Measure.map_smul _ hu.aemeasurable, map_add_left_eq_self, abs_of_pos (by positivity)]
  simp [Point]

theorem Ball.affine_restrict (Q B : Ball d) :
    Measure.map Q.affine (volume.restrict B.region) =
      ENNReal.ofReal ((Q.radius ^ d)⁻¹) • volume.restrict (Q.push B).region := by
  have h := Measure.restrict_map (μ := volume) Q.affine_embedding.measurable (Q.push B).meas
  rw [Q.affine_map, Measure.restrict_smul, Q.preimage_push] at h
  exact h.symm

theorem Ball.mass_push (Q B : Ball d) :
    B.mass = (Q.radius ^ d)⁻¹ * (Q.push B).mass := by
  have h := congrArg (fun μ : Measure (Point d) => μ univ) (Q.affine_restrict B)
  simp only [Q.affine_embedding.map_apply, preimage_univ, smul_apply,
    smul_eq_mul, Measure.restrict_apply_univ] at h
  have hQ := Q.pos
  simpa only [Ball.mass, Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (show 0 ≤ (Q.radius^d)⁻¹ by positivity)] using congrArg ENNReal.toReal h

theorem Ball.affine_law (Q B : Ball d) :
    MeasurePreserving Q.affine B.law (Q.push B).law := by
  refine ⟨Q.affine_embedding.measurable, ?_⟩
  have hQ := Q.pos
  rw [law, Measure.map_smul _ Q.affine_embedding.measurable.aemeasurable, Q.affine_restrict,
    smul_smul, law]
  congr 1
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr B.vpos.ne') ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr (Q.push B).vpos.ne')).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity)]
  change B.mass⁻¹ * _ = (Q.push B).mass⁻¹
  rw [Q.mass_push B]
  field_simp

theorem Ball.mean_push (Q B : Ball d) (f : Point d → ℝ) :
    mean B (f ∘ Q.affine) = mean (Q.push B) f := by
  rw [← B.law_integral, ← (Q.push B).law_integral]
  exact (Q.affine_law B).integral_comp Q.affine_embedding f

theorem Ball.prob_push (Q B : Ball d) (E : Set (Point d)) :
    B.prob (Q.affine ⁻¹' E) = (Q.push B).prob E := by
  rw [← B.law_real, ← (Q.push B).law_real, ← (Q.affine_law B).map_eq,
    Measure.real, Measure.real, Q.affine_embedding.map_apply]

theorem mean_from_unit (Q : Ball d) (f : Point d → ℝ) :
    mean (unitBall d) (f ∘ Q.affine) = mean Q f := by
  rw [Q.mean_push, Q.push_unit]

theorem Ball.osc_push (Q B : Ball d) (p : Moment) (f : Point d → ℝ) :
    osc p B (f ∘ Q.affine) = osc p (Q.push B) f := by
  cases p with
  | one =>
    simp only [osc, Q.mean_push]
    exact Q.mean_push B (fun x => |f x - mean (Q.push B) f|)
  | two =>
    simp only [osc, Q.mean_push]
    exact congrArg Real.sqrt (Q.mean_push B (fun x => (f x - mean (Q.push B) f)^2))

theorem Ball.pull_mem {q : ℝ≥0∞}
    (h : MemLp f q (volume.restrict (Q.push B).region)) :
    MemLp (f ∘ Q.affine) q (volume.restrict B.region) := by
  apply MemLp.comp_of_map _ Q.affine_embedding.measurable.aemeasurable
  rw [Q.affine_restrict]
  exact h.smul_measure ENNReal.ofReal_ne_top

theorem space.to_unit (hf : space s p Q f) :
    space s p (unitBall d) (f ∘ Q.affine) := by
  cases s with
  | parent =>
    apply Ball.pull_mem
    rw [Q.push_unit]
    exact hf
  | whole => exact fun B => Ball.pull_mem (hf _)

theorem seminorm_to_unit (s : Domain) (p : Moment) (Q : Ball d) (f : Point d → ℝ) :
    seminorm s p (unitBall d) (f ∘ Q.affine) ≤ seminorm s p Q f := by
  refine iSup_le fun B => iSup_le fun h => ?_
  rw [Q.osc_push]
  have hB : tests s Q (Q.push B) := by
    cases s with
    | whole => exact trivial
    | parent =>
      change (Q.push B).region ⊆ Q.region
      have h' := Q.push_mono (B := B) (B' := unitBall d) h
      rwa [Q.push_unit] at h'
  exact le_iSup_of_le (Q.push B) (le_iSup_of_le hB le_rfl)

theorem tail_from_unit (Q : Ball d) (f : Point d → ℝ) (t : ℝ) :
    tail (unitBall d) (f ∘ Q.affine) t = tail Q f t := by
  rw [tail, mean_from_unit]
  have h := Q.prob_push (unitBall d) {x | t < |f x - mean Q f|}
  rw [Q.push_unit] at h
  exact h

theorem admissible_from_unit {D : ℝ}
    (h : ∀ g : Point d → ℝ, space s p (unitBall d) g →
      seminorm s p (unitBall d) g ≤ 1 →
      ∀ t : ℝ, 0 < t → tail (unitBall d) g t ≤ 2 * exp (-t / D)) :
    Admissible s p d D := by
  intro Q f hf hn t ht
  rw [← tail_from_unit Q f]
  exact h _ hf.to_unit ((seminorm_to_unit s p Q f).trans hn) t ht

end EuclideanBallJN
