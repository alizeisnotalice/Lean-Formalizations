module

public import Gap.Geometry.TensorHeatPolynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Small-time second and fourth coordinate moments of actual rotation heat -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.L2Operator

namespace YauGap.Geometry

variable {n : ℕ}

/-- Squared ambient Hilbert--Schmidt distance of a rotation from the
identity, written in an orthonormal frame. -/
def rotationDisplacementSquared (n : ℕ) (g : TensorRotationGroup n) : ℝ :=
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  ∑ i, ∑ j, (rotationMatrixHom e g i j - (1 : Matrix (Fin (n+2)) (Fin (n+2)) ℝ) i j)^2

theorem rotationDisplacementSquared_nonneg (g : TensorRotationGroup n) :
    0 ≤ rotationDisplacementSquared n g :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

theorem rotationDisplacementSquared_one (n : ℕ) :
    rotationDisplacementSquared n (1 : TensorRotationGroup n) = 0 := by
  simp [rotationDisplacementSquared]

theorem rotationDisplacementSquared_polynomial (n : ℕ) :
    rotationDisplacementSquared n ∈ RotationPolynomial (EuclideanSpace.basisFun (Fin (n+2)) ℝ) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hconst : (1 : TensorRotationGroup n → ℝ) ∈ RotationPolynomial e := by
    have h := rotationPolynomial_coeff e 0 (matrixEntryCLM (fun i => Fin.elim0 i) (fun i => Fin.elim0 i))
    change (fun g => rotationMomentRepresentation e 0 g (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i)) ∈ RotationPolynomial e at h
    have he : (fun g => rotationMomentRepresentation e 0 g (fun i => Fin.elim0 i)
        (fun i => Fin.elim0 i)) = (1 : TensorRotationGroup n → ℝ) := by
      funext g
      change (∏ i : Fin 0, rotationMatrixHom e g (Fin.elim0 i) (Fin.elim0 i)) = 1
      simp
    rwa [he] at h
  have hcoord (i j : Fin (n+2)) : (fun g => rotationMatrixHom e g i j) ∈ RotationPolynomial e := by
    have h := rotationPolynomial_coeff e 1 (matrixEntryCLM (fun _ => i) (fun _ => j))
    change (fun g => rotationMomentRepresentation e 1 g (fun _ => i) (fun _ => j)) ∈
      RotationPolynomial e at h
    have he : (fun g => rotationMomentRepresentation e 1 g (fun _ => i) (fun _ => j)) =
        (fun g => rotationMatrixHom e g i j) := by
      funext g
      change (∏ k : Fin 1, rotationMatrixHom e g i j) = _
      simp
    rwa [he] at h
  have hsq (i j : Fin (n+2)) :
      (fun g => (rotationMatrixHom e g i j - (1 : Matrix (Fin (n+2)) (Fin (n+2)) ℝ) i j)^2) ∈
        RotationPolynomial e := by
    let F := fun g => rotationMatrixHom e g i j - (1 : Matrix (Fin (n+2)) (Fin (n+2)) ℝ) i j
    let c : ℝ := (1 : Matrix (Fin (n+2)) (Fin (n+2)) ℝ) i j
    have hC : (fun _ : TensorRotationGroup n => c) ∈ RotationPolynomial e := by
      have he : (fun _ : TensorRotationGroup n => c) = c • (1 : TensorRotationGroup n → ℝ) := by
        funext g
        change c = c * 1
        rw [mul_one]
      rw [he]
      exact (RotationPolynomial e).smul_mem c hconst
    have hF : F ∈ RotationPolynomial e := (RotationPolynomial e).sub_mem (hcoord i j) hC
    have he : (fun g => (rotationMatrixHom e g i j -
        (1 : Matrix (Fin (n+2)) (Fin (n+2)) ℝ) i j)^2) = F*F := by
      funext g
      change F g ^ 2 = F g * F g
      rw [pow_two]
    rw [he]
    exact rotationPolynomial_mul_closed e hF hF
  have hE : rotationDisplacementSquared n = ∑ i, ∑ j, fun g =>
      (rotationMatrixHom e g i j - (1 : Matrix (Fin (n+2)) (Fin (n+2)) ℝ) i j)^2 := by
    funext g
    simp only [rotationDisplacementSquared,e,Finset.sum_apply]
  rw [hE]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => hsq i j

theorem rotationDisplacementFourth_Laplacian_one (n : ℕ) :
    rotationLaplacian (EuclideanSpace.basisFun (Fin (n+2)) ℝ) n
      ((rotationDisplacementSquared n) ^ 2) (1 : TensorRotationGroup n) = 0 := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let D := rotationDisplacementSquared n
  have hh (p : Fin (n+2) × Fin (n+2)) :
      deriv (deriv ((D^2) ∘ rotationPath e p 1)) 0 = 0 := by
    let f := D ∘ rotationPath e p 1
    have hd := (rotationPolynomial_regular e (rotationDisplacementSquared_polynomial n)).2 p
      (1 : TensorRotationGroup n)
    have h0 : f 0 = 0 := by
      simp only [f,D,Function.comp_apply,rotationPath,coordinateRotation_zero,one_mul,rotationDisplacementSquared_one]
    have hMin : IsLocalMin f 0 := Eventually.of_forall (fun r => by
      rw [h0]
      exact rotationDisplacementSquared_nonneg (rotationPath e p 1 r))
    have h1 := hMin.deriv_eq_zero
    have hD1 : deriv ((D^2) ∘ rotationPath e p 1) =
        fun r => 2 * f r * deriv f r := by
      funext r
      change deriv (f ^ 2) r = _
      have hfd : DifferentiableAt ℝ f r := hd.1 r
      simpa only [Nat.cast_ofNat, Nat.reduceSubDiff, pow_one] using
        (hfd.hasDerivAt.pow 2).deriv
    have hD2 := (((hd.1 0).hasDerivAt).const_mul 2).mul ((hd.2 0).hasDerivAt)
    rw [hD1]
    have hD2' := hD2.deriv
    change deriv (fun r => 2 * f r * deriv f r) 0 =
      (2 * deriv f 0) * deriv f 0 + (2 * f 0) * deriv (deriv f) 0 at hD2'
    simpa only [h0,h1,mul_zero,zero_mul,add_zero] using hD2'
  change (1/(2*(n : ℝ))) * (∑ p, deriv (deriv ((D^2) ∘ rotationPath e p 1)) 0) = 0
  simp only [hh,Finset.sum_const_zero,mul_zero]

/-- The fourth displacement moment vanishes to first order at time zero.
The derivative of its actual rotation probability average is computed in
the polynomial moment class. -/
theorem rotationHeat_fourth_displacement_derivative_zero (hn : 0 < n) :
    HasDerivWithinAt
      (fun t : ℝ => ∫ g, rotationDisplacementSquared n g ^ 2 ∂tensorHeatLaw n hn (Real.toNNReal t))
      0 (Ici 0) 0 := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let D := rotationDisplacementSquared n
  have hP : D^2 ∈ RotationPolynomial e := by
    rw [pow_two]
    exact rotationPolynomial_mul_closed e (rotationDisplacementSquared_polynomial n)
      (rotationDisplacementSquared_polynomial n)
  have h := rotationMoment_hasDerivWithinAt e (show 0 < (n : ℝ) by exact_mod_cast hn)
    hP (show (0 : ℝ) ≤ 0 from le_rfl)
  change HasDerivWithinAt
    (fun t : ℝ => ∫ g, D g ^ 2 ∂tensorHeatLaw n hn (Real.toNNReal t))
    (∫ g, rotationLaplacian e n (D^2) g ∂tensorHeatLaw n hn (Real.toNNReal 0))
    (Ici 0) 0 at h
  rwa [Real.toNNReal_zero,tensorHeatLaw_zero hn,integral_dirac,rotationDisplacementFourth_Laplacian_one] at h

end YauGap.Geometry
