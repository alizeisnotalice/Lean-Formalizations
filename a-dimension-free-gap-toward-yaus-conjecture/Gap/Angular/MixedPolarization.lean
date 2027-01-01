module

public import Gap.Angular.AngularEnergy
public import Mathlib.Algebra.QuadraticDiscriminant

open scoped RealInnerProductSpace

@[expose] public section

namespace YauGap

variable {V T : Type*} [AddCommGroup V] [Module ℝ V]
variable [NormedAddCommGroup T] [InnerProductSpace ℝ T]

/-- Polarization of the corrected Hessian identity. The Hilbert space for
the left side can be the direct sum of the actual tensor and scalar-defect
(L²) spaces. -/
theorem corrected_hessian_polarize
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (X : V →ₗ[ℝ] V) (C : V →ₗ[ℝ] T) (s : ℝ)
    (hcor : ∀ f, ‖C (X f)‖^2 = 2 * s * B f (X f)) (f g : V) :
    ⟪C (X f), C (X g)⟫ = s * (B f (X g) + B g (X f)) := by
  have hfg := hcor (f + g)
  simp only [map_add, LinearMap.add_apply, real_inner_add_add_self,
    ← real_inner_self_eq_norm_sq] at hfg
  have hf := hcor f
  have hg := hcor g
  rw [← real_inner_self_eq_norm_sq] at hf hg
  nlinarith only [hfg, hf, hg]

theorem defect_pairing_abs_le
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hpos : ∀ f, 0 ≤ B f f)
    (hsym : ∀ f g, B f g = B g f) (f g : V) :
    |B f g| ≤ Real.sqrt (B f f) * Real.sqrt (B g g) := by
  have hq (r : ℝ) : 0 ≤ B f f * (r*r) + 2 * B f g * r + B g g := by
    have h := hpos (r • f + g)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hsym g f] at h
    linarith only [show B f f * (r*r) + 2 * B f g * r + B g g =
        r * (r * B f f) + r * B f g + (r * B f g + B g g) by ring, h]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (hpos f), Real.sq_sqrt (hpos g)]
  nlinarith only [hd]

/-- The mixed-derivative proof's polarization bound before its input limit.
Here the predecessor is (a), (b=Xa), and (u=w+Xw) with (w=Pu). -/
theorem mixed_defect_bound
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (X : V →ₗ[ℝ] V) (C : V →ₗ[ℝ] T) {s : ℝ}
    (hs : 0 < s) (hpos : ∀ f, 0 ≤ B f f) (hsym : ∀ f g, B f g = B g f)
    (hcor : ∀ f, ‖C (X f)‖^2 = 2 * s * B f (X f)) (a w : V) :
    |B (X a) (w + X w)| ≤
      ‖C (X a)‖ * ‖C (X w)‖ / s +
        (Real.sqrt (B a a) + Real.sqrt (B (X a) (X a))) * Real.sqrt (B (X w) (X w)) := by
  have hp := corrected_hessian_polarize B X C s hcor a w
  rw [hsym w (X a)] at hp
  have hb : B (X a) (w + X w) =
      ⟪C (X a), C (X w)⟫ / s - B a (X w) + B (X a) (X w) := by
    rw [map_add]
    have hh : ⟪C (X a), C (X w)⟫ / s = B a (X w) + B (X a) w :=
      (div_eq_iff hs.ne').2 (hp.trans (mul_comm _ _))
    rw [hh]
    ring
  rw [hb, add_mul]
  calc
    _ ≤ |⟪C (X a), C (X w)⟫ / s - B a (X w)| + |B (X a) (X w)| := abs_add_le _ _
    _ ≤ |⟪C (X a), C (X w)⟫ / s| + |B a (X w)| + |B (X a) (X w)| :=
      add_le_add (abs_sub _ _) le_rfl
    _ ≤ _ := by
      rw [abs_div, abs_of_nonneg hs.le]
      have hc := div_le_div_of_nonneg_right (abs_real_inner_le_norm (C (X a)) (C (X w))) hs.le
      have ha := defect_pairing_abs_le B hpos hsym a (X w)
      have hd := defect_pairing_abs_le B hpos hsym (X a) (X w)
      linarith only [hc, ha, hd]

end YauGap
