module
public import Gap.Recovery.ActualPhaseLocalizedFactor
public import Gap.Geometry.CommonSquareCutoffFisher
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
set_option maxHeartbeats 2800000
variable {n:ℕ}

/-- Exact coefficients of the physical derivative; the terms on the
stationary graph have both a positive-marker factor and the finite
upper-majorant support. -/
theorem phase_localized_Xi_coefficients {φ : ℝ→ℝ}{ℓ D E N Q:ℝ}
    (hℓ:0<ℓ)(hD:0≤D)(hE:0≤E)(hN:0≤N)(hQ:0≤Q)
    (hχB:∀ x,|deriv (risingCutoff (1/3) (2/3)) x|≤D)
    (hχD:∀ x,|deriv (deriv (risingCutoff (1/3) (2/3))) x|≤E)
    (hχS:∀ u v,0≤u→0≤v→|phaseDividedDifference (risingCutoff (1/3) (2/3)) u v|≤4*D*(u+v))
    (hφB:∀ x,|φ x|≤1)(hφD:∀ x,|deriv φ x|≤N)
    (hθD:∀ x,|deriv (phaseUpperCutoff ℓ) x|≤Q)
    (hθS:∀ x,2*ℓ<x→deriv (phaseUpperCutoff ℓ) x=0)
    (w F f m:Amb n→ℝ)(dw dF dm:Amb n→Amb n)(x:Amb n)
    (hw:0≤w x)(hF:0≤F x):
    let ζ:=(w x+F x)/2
    |phaseLocalizedXi φ ℓ w F f m x|≤D ∧
    ∃ a b d e:ℝ,
      |a|≤E ∧ |b|≤E ∧ |d|≤8*D*Q*ζ ∧ |e|≤8*D*N*ζ ∧
      (2*ℓ<m x→d=0 ∧ e=0) ∧
      phaseLocalizedXiD φ ℓ w F f m dw dF dm x=
        (a • dw x+b • dF x)+(d • dm x+e • gradS f x) := by
  intro ζ
  let u:=phaseDividedDifference (risingCutoff (1/3) (2/3)) (w x) (F x)
  let v:=phaseUpperCutoff ℓ (m x)
  have hu:=phase_divided_difference_bound (risingCutoff_smooth (1/3) (2/3)) hD hχB (w x) (F x)
  change |u|≤D at hu
  have hv:=phaseUpperCutoff_bound ℓ (m x)
  have hvB:|v|≤1:=(abs_of_nonneg hv.1).symm ▸ hv.2
  have huζ:|u|≤8*D*ζ:=(hχS _ _ hw hF).trans_eq (by unfold ζ;ring)
  obtain ⟨a,b,ha,hb,he⟩ := phase_divided_gradient_linear (risingCutoff_smooth (1/3) (2/3)) hE hχD (w x) (F x) (dw x) (dF x)
  have hφv:|φ (f x)*v|≤1:=by
    rw [abs_mul]
    exact (mul_le_mul (hφB (f x)) hvB (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  refine ⟨?_,φ (f x)*v*a,φ (f x)*v*b,φ (f x)*u*deriv (phaseUpperCutoff ℓ) (m x),
      u*v*deriv φ (f x),?_,?_,?_,?_,?_,?_⟩
  · change |u*v*φ (f x)|≤D
    rw [abs_mul,abs_mul]
    have h1:=mul_le_mul_of_nonneg_left hvB (abs_nonneg u)
    have h2:=mul_le_mul_of_nonneg_left (hφB (f x)) (mul_nonneg (abs_nonneg u) (abs_nonneg v))
    linarith only [h1,h2,hu]
  · rw [abs_mul]
    exact (mul_le_mul hφv ha (abs_nonneg _) (by norm_num)).trans_eq (one_mul E)
  · rw [abs_mul]
    exact (mul_le_mul hφv hb (abs_nonneg _) (by norm_num)).trans_eq (one_mul E)
  · rw [abs_mul,abs_mul]
    have h1 := (mul_le_mul_of_nonneg_right (hφB (f x)) (abs_nonneg u)).trans_eq (one_mul _)
    have h2 := h1.trans huζ
    exact (mul_le_mul h2 (hθD (m x)) (abs_nonneg _) (by unfold ζ;positivity)).trans_eq (by ring)
  · rw [abs_mul,abs_mul]
    have h1 := (mul_le_mul_of_nonneg_left hvB (abs_nonneg u)).trans_eq (mul_one _)
    have h2 := h1.trans huζ
    exact (mul_le_mul h2 (hφD (f x)) (abs_nonneg _) (by unfold ζ;positivity)).trans_eq (by ring)
  · intro hx
    have hv₀:v=0:=by
      unfold v phaseUpperCutoff
      rw [risingCutoff_one (by linarith only [hℓ]) hx.le,sub_self]
    rw [hθS _ hx,hv₀,mul_zero,mul_zero,zero_mul]
    exact ⟨rfl,rfl⟩
  · unfold phaseLocalizedXiD
    rw [he]
    change (φ (f x)*v) • (a • dw x+b • dF x)+
      (φ (f x)*u*deriv (phaseUpperCutoff ℓ) (m x)) • dm x+
      (u*v*deriv φ (f x)) • gradS f x=_
    rw [smul_add,smul_smul,smul_smul,add_assoc]

/-- Four-vector positive stress energy estimate with genuine coefficient
squares. No dimension-dependent Euclidean upper bound on the stress is used. -/
theorem phase_four_vector_energy {A:End n}(hA:∀ z,0≤⟪A z,z⟫_ℝ)
    (u v x y:Amb n)(a b c d:ℝ):
    ⟪A ((a • u+b • v)+(c • x+d • y)),(a • u+b • v)+(c • x+d • y)⟫_ℝ≤
      4*(a^2*⟪A u,u⟫_ℝ+b^2*⟪A v,v⟫_ℝ+c^2*⟪A x,x⟫_ℝ+d^2*⟪A y,y⟫_ℝ):=by
  have h:=stress_energy_two_term hA (a • u+b • v) (c • x+d • y) 1 1
  simp only [one_smul,one_pow,mul_one] at h
  exact h.trans (by linarith only [stress_energy_two_term hA u v a b,stress_energy_two_term hA x y c d])

theorem phase_four_vector_norm (u v x y:Amb n)(a b c d:ℝ):
    ‖(a • u+b • v)+(c • x+d • y)‖^2≤
      4*(a^2*‖u‖^2+b^2*‖v‖^2+c^2*‖x‖^2+d^2*‖y‖^2):=by
  have h:=phase_four_vector_energy (A:=ContinuousLinearMap.id ℝ (Amb n))
    (fun z=>by simp [real_inner_self_eq_norm_sq]) u v x y a b c d
  simpa only [ContinuousLinearMap.id_apply,real_inner_self_eq_norm_sq] using h
end YauGap.Recovery
