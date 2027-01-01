module

public import Gap.Selection.RotationTensorJet
public import Gap.Geometry.RankThreeLieAverage

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

abbrev RankThreeLieJetSpace (n : ℕ) := PiLp 2 (fun _ : RotationPlanes n => RankThree n)

def rankThreeJet (V : Amb n → RankThree n) (x : Amb n) : RankThreeLieJetSpace n :=
  WithLp.toLp 2 (fun p : RotationPlanes n =>
    Real.sqrt (1/(2*(n : ℝ))) • rankThreeLieDerivative (coordinateKilling p) V x)

def rankThreeWeightJet (φ : Amb n → ℝ) (T : RankThree n) (x : Amb n) : RankThreeLieJetSpace n :=
  WithLp.toLp 2 (fun p : RotationPlanes n =>
    (Real.sqrt (1/(2*(n : ℝ))) * fderiv ℝ φ x (coordinateKilling p x)) • T)

theorem rankThreeJet_normSq (V : Amb n → RankThree n) (x : Amb n) :
    ‖rankThreeJet V x‖^2 = rankThreeLieEnergy V x := by
  rw [PiLp.norm_sq_eq_of_L2]
  unfold rankThreeLieEnergy
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change ‖Real.sqrt (1/(2*(n : ℝ))) • rankThreeLieDerivative (coordinateKilling (i,j)) V x‖^2 =
    (1/(2*(n : ℝ)))*‖rankThreeLieDerivative (coordinateKilling (i,j)) V x‖^2
  rw [norm_smul,mul_pow,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]

theorem rankThreeWeightJet_norm (hn : 0 < n) (φ : Amb n → ℝ) (T : RankThree n)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ‖rankThreeWeightJet φ T x‖ = ‖gradS φ x‖*‖T‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ p : RotationPlanes n,
      ‖(Real.sqrt (1/(2*(n : ℝ))) * fderiv ℝ φ x (coordinateKilling p x)) • T‖^2)
      = (‖gradS φ x‖*‖T‖)^2
  have h (p : RotationPlanes n) :
      ‖(Real.sqrt (1/(2*(n : ℝ))) * fderiv ℝ φ x (coordinateKilling p x)) • T‖^2 =
      (1/(2*(n : ℝ)))*(fderiv ℝ φ x (coordinateKilling p x))^2*‖T‖^2 := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (by positivity)]
  simp only [h]
  rw [← Finset.sum_mul,← Finset.mul_sum,coordinateKilling_scalar_energy hn φ hx,mul_pow]

theorem rankThreeJet_continuous {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) :
    Continuous (rankThreeJet V) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : RotationPlanes n => RankThree n)).symm.continuous.comp
  apply continuous_pi
  intro p
  exact (rankThreeLieDerivative_contDiff (coordinateKilling p) hV).continuous.const_smul
    (Real.sqrt (1/(2*(n : ℝ))))

theorem rankThreeWeightJet_continuous {V : Amb n → RankThree n} (hV : Continuous V)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (fun x => rankThreeWeightJet φ (V x) x) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : RotationPlanes n => RankThree n)).symm.continuous.comp
  apply continuous_pi
  intro p
  have h := (hφ.continuous_fderiv (by simp)).clm_apply (coordinateKilling p).continuous
  exact (h.const_mul _).smul hV

end YauGap.Selection
