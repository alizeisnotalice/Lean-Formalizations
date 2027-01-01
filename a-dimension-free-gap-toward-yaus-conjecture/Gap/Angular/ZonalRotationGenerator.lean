module

public import Gap.Angular.RoundRotationHeat
public import Gap.Core.Heat.Generator

open scoped RealInnerProductSpace
open InnerProductSpace

@[expose] public section

namespace YauGap

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [Fintype ι]

theorem sum_planeKilling_inner_sq (b : OrthonormalBasis ι ℝ H) (x y : H) :
    (∑ i, ∑ j, ⟪x, planeKilling (b i) (b j) y⟫ ^ 2) =
      2 * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x,y⟫ ^ 2) := by
  let a i := ⟪b i, x⟫
  let c i := ⟪b i, y⟫
  have hor (i j : ι) : ⟪x, planeKilling (b i) (b j) y⟫ = c i * a j - c j * a i := by
    rw [planeKilling_apply, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (b j) x, real_inner_comm (b i) x]
  have hsum (u v : H) : ∑ i, ⟪b i,u⟫ * ⟪b i,v⟫ = ⟪u,v⟫ := by
    simpa only [real_inner_comm u _] using (b.sum_inner_mul_inner u v)
  simp only [hor]
  have he (i j : ι) : (c i * a j - c j * a i)^2 =
      c i^2 * a j^2 + a i^2 * c j^2 - 2 * (a i * c i) * (a j * c j) := by ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  have ha : (∑ i, (a i)^2) = ‖x‖^2 := by
    simp only [a, pow_two, hsum, real_inner_self_eq_norm_mul_norm]
  have hc : (∑ i, (c i)^2) = ‖y‖^2 := by
    simp only [c, pow_two, hsum, real_inner_self_eq_norm_mul_norm]
  have hac : (∑ i, a i * c i) = ⟪x,y⟫ := hsum x y
  rw [ha,hc,hac]
  ring

namespace Heat

variable {n : ℕ}

noncomputable abbrev basis (n : ℕ) := EuclideanSpace.basisFun (Fin (n+2)) ℝ

noncomputable def zoneVelocity (n : ℕ) (x y : Amb n) (p : Fin (n+2) × Fin (n+2)) : ℝ :=
  ⟪axis x, planeKilling (basis n p.1) (basis n p.2) y⟫

noncomputable def zoneAcceleration (n : ℕ) (x y : Amb n) (p : Fin (n+2) × Fin (n+2)) : ℝ :=
  ⟪axis x, planeKilling (basis n p.1) (basis n p.2) (planeKilling (basis n p.1) (basis n p.2) y)⟫

theorem zoneVelocity_sum_square (hn : 0 < n) {x y : Amb n}
    (hx : ‖x‖ = Real.sqrt n) (hy : ‖y‖ = Real.sqrt n) :
    (1/(2*(n : ℝ))) * (∑ p : Fin (n+2) × Fin (n+2), zoneVelocity n x y p ^ 2) =
      diffusion n (coord x y) := by
  rw [Fintype.sum_prod_type]
  unfold zoneVelocity
  rw [sum_planeKilling_inner_sq (basis n)]
  have hAxis : ‖axis x‖^2 = 1/(4*(n : ℝ)) :=
    (real_inner_self_eq_norm_sq _).symm.trans (axis_sq hn hx)
  rw [hAxis,hy,Real.sq_sqrt (by positivity),coord,diffusion]
  field_simp
  ring

theorem zoneAcceleration_sum (hn : 0 < n) (x y : Amb n) :
    (1/(2*(n : ℝ))) * (∑ p : Fin (n+2) × Fin (n+2), zoneAcceleration n x y p) =
      drift n (coord x y) := by
  have h := congrArg (innerSL ℝ (axis x)) (normalized_coordinate_rotation_generator hn y)
  simp only [map_smul, map_sum, smul_eq_mul, innerSL_apply_apply] at h
  change _ = _ at h
  unfold zoneAcceleration
  rw [Fintype.sum_prod_type,h,drift,coord]
  field_simp
  ring

theorem zoneCurve_hasDerivAt (x y : Amb n) (p : Fin (n+2) × Fin (n+2)) (s : ℝ) :
    HasDerivAt
      (fun r ↦ coord x ((coordinateRotation (basis n p.1) (basis n p.2) r : End n) y))
      (zoneVelocity n x ((coordinateRotation (basis n p.1) (basis n p.2) s : End n) y) p) s := by
  unfold coord zoneVelocity
  exact (((innerSL ℝ (axis x)).hasFDerivAt).comp_hasDerivAt s
    (Rotation.hasDerivAt_skew_exp_apply (planeKilling (basis n p.1) (basis n p.2)) y s)).const_add _

theorem zoneVelocity_hasDerivAt (x y : Amb n) (p : Fin (n+2) × Fin (n+2)) (s : ℝ) :
    HasDerivAt
      (fun r ↦ zoneVelocity n x ((coordinateRotation (basis n p.1) (basis n p.2) r : End n) y) p)
      (zoneAcceleration n x ((coordinateRotation (basis n p.1) (basis n p.2) s : End n) y) p) s := by
  unfold zoneVelocity zoneAcceleration
  exact (((innerSL ℝ (axis x)).comp (planeKilling (basis n p.1) (basis n p.2))).hasFDerivAt).comp_hasDerivAt s
    (Rotation.hasDerivAt_skew_exp_apply (planeKilling (basis n p.1) (basis n p.2)) y s)

theorem zonePower_second (hn : 0 < n) {x y : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hy : ‖y‖ = Real.sqrt n) (j : ℕ) :
    (1/(2*(n : ℝ))) * (∑ p : Fin (n+2) × Fin (n+2),
      deriv (deriv (fun (r : ℝ) ↦ power n j
        (coord x ((coordinateRotation (basis n p.1) (basis n p.2) r : End n) y)))) 0) =
      jump n (powerJet n 0 (coord x y)) j := by
  let z (p : Fin (n+2) × Fin (n+2)) (s : ℝ) :=
    ((coordinateRotation (basis n p.1) (basis n p.2) s : End n) y)
  have hz (p : Fin (n+2) × Fin (n+2)) : z p 0 = y := by
    dsimp [z]
    rw [coordinateRotation_zero]
    rfl
  have hd (p : Fin (n+2) × Fin (n+2)) :
      deriv (fun s ↦ power n j (coord x (z p s))) =
        fun s ↦ powerJet n 1 (coord x (z p s)) j * zoneVelocity n x (z p s) p := by
    funext s
    have h := ((powerJet_deriv n 0 j (coord x (z p s))).comp s (zoneCurve_hasDerivAt x y p s)).deriv
    simpa only [Function.comp_def, powerJet_zero, z] using h
  have hdd (p : Fin (n+2) × Fin (n+2)) :
      deriv (deriv (fun s ↦ power n j (coord x (z p s)))) 0 =
        powerJet n 2 (coord x y) j * (zoneVelocity n x y p ^ 2) +
          powerJet n 1 (coord x y) j * zoneAcceleration n x y p := by
    rw [hd]
    have hh := (((powerJet_deriv n 1 j (coord x (z p 0))).comp 0
      (zoneCurve_hasDerivAt x y p 0)).mul (zoneVelocity_hasDerivAt x y p 0)).deriv
    change deriv (fun s ↦ powerJet n 1 (coord x (z p s)) j * zoneVelocity n x (z p s) p) 0 =
      powerJet n 2 (coord x (z p 0)) j * zoneVelocity n x (z p 0) p * zoneVelocity n x (z p 0) p +
      powerJet n 1 (coord x (z p 0)) j * zoneAcceleration n x (z p 0) p at hh
    rw [hz] at hh
    rw [hh]
    ring
  change (1/(2*(n : ℝ))) * (∑ p : Fin (n+2) × Fin (n+2), deriv (deriv
     (fun s ↦ power n j (coord x (z p s)))) 0) = _
  simp only [hdd, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  have hVel := zoneVelocity_sum_square hn hx hy
  have hAcc := zoneAcceleration_sum hn x y
  rw [mul_left_comm _ (powerJet n 2 _ j), hVel, mul_left_comm _ (powerJet n 1 _ j), hAcc,
    mul_comm (powerJet n 2 _ j), mul_comm (powerJet n 1 _ j)]
  exact powerJet_equation n _ _

end Heat

end YauGap
