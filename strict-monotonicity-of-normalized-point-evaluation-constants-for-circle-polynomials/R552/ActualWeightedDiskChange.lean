module
public import R552.ActualMobiusHaar
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def diskWeightedObjective (n : ℕ) (p r : ℝ) (A : Polynomial ℂ) : ℝ :=
  ∫ t : CirclePoint,‖A.eval (AddCircle.toCircle t:ℂ)‖^p /
    ‖1-(r:ℂ)*(AddCircle.toCircle t:ℂ)‖^((n:ℝ)*p+2) ∂circleProbability

theorem circlePoisson_explicit {r : ℝ} (hr0 : 0<r) (t : CirclePoint) :
    circlePoisson r t=(1-r^2)/‖1-(r:ℂ)*(AddCircle.toCircle t:ℂ)‖^2 := by
  rw [circlePoisson,poissonKernel_def]
  simp only [sub_zero,Circle.norm_coe,one_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0]
  rw [reflected_factor_boundary_norm (b:=(r:ℂ)) (Circle.norm_coe _),Complex.conj_ofReal]

theorem actual_mobiusHaar_real {r : ℝ} (hr0 : 0<r) (hr1 : r<1) (f : C(CirclePoint,ℝ)) :
    (∫ t : CirclePoint,f (circleMobius r hr0 hr1 t) ∂circleProbability)=
      (∫ t : CirclePoint,circlePoisson r t*f t ∂circleProbability) := by
  let g : C(CirclePoint,ℂ) := ⟨fun t => (f t:ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  have h := actual_mobiusHaar_continuous hr0 hr1 g
  change (∫ t : CirclePoint,(f (circleMobius r hr0 hr1 t):ℂ) ∂circleProbability)=
    ∫ t : CirclePoint,(circlePoisson r t:ℂ)*(f t:ℂ) ∂circleProbability at h
  simp_rw [←Complex.ofReal_mul,integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

theorem weightedObjective_mobius {n : ℕ} {p r : ℝ} (hp : 0<p) (hr0 : 0<r) (hr1 : r<1)
    (P : Polynomial ℂ) (hP : P.natDegree≤n) :
    diskWeightedObjective n p r (mobiusPolynomial n r P)=boundaryMoment p P/(1-r^2) := by
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  have hz : Continuous z := continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hu (t : CirclePoint) : ‖z t‖=1 := Circle.norm_coe _
  have hden (t : CirclePoint) : 1-(r:ℂ)*z t≠0 := diskMobius_den_ne hr0 hr1 (hu t).le
  let φ := circleMobius r hr0 hr1
  let f (t : CirclePoint) :=
    ‖P.eval (z t)‖^p/‖1-(r:ℂ)*z (φ t)‖^2
  have hf : Continuous f :=
    ((P.continuous.comp hz).norm.rpow_const (fun _ => Or.inr hp.le)).div
      ((continuous_const.sub (continuous_const.mul (hz.comp (circleMobius_continuous r hr0 hr1)))).norm.pow 2)
      (fun t => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hden (φ t))))
  let F : C(CirclePoint,ℝ) := ⟨f,hf⟩
  have he (t : CirclePoint) :
      ‖(mobiusPolynomial n r P).eval (z t)‖^p / ‖1-(r:ℂ)*z t‖^((n:ℝ)*p+2)=f (φ t) := by
    rw [mobiusPolynomial_eval hP (hden t),norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _),norm_pow,
      ←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _),Real.rpow_add (norm_pos_iff.mpr (hden t))]
    unfold f
    rw [show φ (φ t)=t from circleMobius_involutive r hr0 hr1 t]
    rw [show z (φ t)=diskMobius r (z t) from circleMobius_toCircle r hr0 hr1 t]
    have hn : ‖1-(r:ℂ)*z t‖^((n:ℝ)*p)≠0 := (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hden t)) _).ne'
    rw [Real.rpow_two]; exact mul_div_mul_left (‖P.eval (diskMobius r (z t))‖^p) (‖1-(r:ℂ)*z t‖^2) hn
  change (∫ t:CirclePoint,‖(mobiusPolynomial n r P).eval (z t)‖^p/‖1-(r:ℂ)*z t‖^((n:ℝ)*p+2) ∂circleProbability)=_
  simp_rw [he]
  have h := actual_mobiusHaar_real hr0 hr1 F
  change (∫ t : CirclePoint,f (φ t) ∂circleProbability)=∫ t : CirclePoint,circlePoisson r t*f t ∂circleProbability at h
  rw [h]
  have hpt (t : CirclePoint) : circlePoisson r t*f t=‖P.eval (z t)‖^p/(1-r^2) := by
    unfold f
    rw [circlePoisson_explicit hr0]
    change (1-r^2)/‖1-(r:ℂ)*z t‖^2*(‖P.eval (z t)‖^p/‖1-(r:ℂ)*z (φ t)‖^2)=_
    rw [show z (φ t)=diskMobius r (z t) from circleMobius_toCircle r hr0 hr1 t,
      diskMobius_norm_den_eq hr0 hr1 (hu t).le]
    field_simp [(norm_ne_zero_iff.mpr (hden t)),show (1-r^2:ℝ)≠0 by nlinarith]
  simp_rw [hpt]
  unfold boundaryMoment z
  rw [integral_div]
  rfl

end R552
