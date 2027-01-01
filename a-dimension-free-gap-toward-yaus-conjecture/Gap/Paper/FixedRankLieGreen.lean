module

public import Gap.Paper.FixedRankLie
public import Gap.Geometry.RankThreeHeatAdjoint

/-! # The integrated arbitrary fixed rank Killing and Casimir forms -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Recovery
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n k : ℕ}
set_option maxHeartbeats 1800000

def roundFixedRankPair (n:ℕ)(V W:Amb n→FixedRank n k):ℝ:=∫x,⟪V x,W x⟫_ℝ∂round n

theorem roundFixedRankPair_comm (V W:Amb n→FixedRank n k):roundFixedRankPair n V W=roundFixedRankPair n W V:=by
  unfold roundFixedRankPair
  apply integral_congr_ae
  exact ae_of_all _ fun x=>real_inner_comm _ _

theorem round_fixedRank_lie_green (hn : 0 < n) (a b : Amb n)
    {V W : Amb n → FixedRank n k} (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    roundFixedRankPair n (fixedRankLieDerivative (planeKilling a b) V) W =
      -roundFixedRankPair n V (fixedRankLieDerivative (planeKilling a b) W) := by
  let K := planeKilling a b
  let f := fun x => ⟪V x,W x⟫_ℝ
  have hf : ContDiff ℝ ∞ f := hV.inner ℝ hW
  have he (x : Amb n) : fderiv ℝ f x (K x) =
      ⟪fixedRankLieDerivative K V x,W x⟫_ℝ + ⟪V x,fixedRankLieDerivative K W x⟫_ℝ := by
    let g := fun s => coordinateRotation a b s
    let e := fun s => (g s : End n)
    have h0 : e 0 x = x := by
      change (coordinateRotation a b 0 : End n) x = x
      rw [coordinateRotation_zero]
      rfl
    have h₁ := ((hf.differentiable (by simp) (e 0 x)).hasFDerivAt).comp_hasDerivAt 0
      (coordinateRotation_curve_derivative_zero a b x)
    rw [h0] at h₁
    have h₂ := (coordinateRotation_fixedRank_derivative_zero a b x hV).inner ℝ
      (coordinateRotation_fixedRank_derivative_zero a b x hW)
    have hEq : (fun s => ⟪rotateFixedRank (g s) V x,rotateFixedRank (g s) W x⟫_ℝ) =
        fun s => f (e s x) := by
      funext s
      exact fixedRankPullback_inner (g s) (V (e s x)) (W (e s x))
    rw [hEq] at h₂
    simp only [coordinateRotation_zero,rotateFixedRank_one] at h₂
    exact (h₁.unique h₂).trans (add_comm _ _)
  have h0 := round_lie_scalar_integral_zero hn a b (f := f) hf
  change (∫ x, fderiv ℝ f x (K x) ∂round n) = 0 at h0
  rw [integral_congr_ae (ae_of_all _ he)] at h0
  have hA : Integrable (fun x => ⟪fixedRankLieDerivative K V x,W x⟫_ℝ) (round n) :=
    round_integrable_of_continuous
    ((fixedRankLieDerivative_contDiff K hV).continuous.inner hW.continuous)
  have hB : Integrable (fun x => ⟪V x,fixedRankLieDerivative K W x⟫_ℝ) (round n) :=
    round_integrable_of_continuous
    (hV.continuous.inner (fixedRankLieDerivative_contDiff K hW).continuous)
  rw [integral_add hA hB] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- All ordered coordinate planes are counted, normalized by twice the
curvature radius squared. The scalar heat speed is one in this convention. -/
def fixedRankCasimir (V : Amb n → FixedRank n k) (x : Amb n) : FixedRank n k :=
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  (1/(2*(n : ℝ))) • ∑ i, ∑ j, fixedRankLieDerivative (planeKilling (e i) (e j))
    (fixedRankLieDerivative (planeKilling (e i) (e j)) V) x

def fixedRankLieEnergy (V : Amb n → FixedRank n k) (x : Amb n) : ℝ :=
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  (1/(2*(n : ℝ))) * ∑ i, ∑ j, ‖fixedRankLieDerivative (planeKilling (e i) (e j)) V x‖^2

theorem fixedRankCasimir_contDiff {V : Amb n → FixedRank n k} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (fixedRankCasimir V) := by
  unfold fixedRankCasimir
  dsimp only
  exact (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    fixedRankLieDerivative_contDiff _ (fixedRankLieDerivative_contDiff _ hV)).const_smul (1/(2*(n : ℝ)))

theorem round_fixedRank_casimir_energy (hn : 0 < n)
    {V : Amb n → FixedRank n k} (hV : ContDiff ℝ ∞ V) :
    roundFixedRankPair n (fixedRankCasimir V) V =
      -(∫ x, fixedRankLieEnergy V x ∂round n) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let L := fun i j => fixedRankLieDerivative (planeKilling (e i) (e j)) V
  let D := fun i j => fixedRankLieDerivative (planeKilling (e i) (e j)) (L i j)
  have hL (i j : Fin (n+2)) : ContDiff ℝ ∞ (L i j) := fixedRankLieDerivative_contDiff _ hV
  have hD (i j : Fin (n+2)) : ContDiff ℝ ∞ (D i j) := fixedRankLieDerivative_contDiff _ (hL i j)
  have hI (i j : Fin (n+2)) : Integrable (fun x => ⟪D i j x,V x⟫_ℝ) (round n) :=
    round_integrable_of_continuous ((hD i j).continuous.inner hV.continuous)
  have hJ (i j : Fin (n+2)) : Integrable (fun x => ‖L i j x‖^2) (round n) :=
    round_integrable_of_continuous ((hL i j).continuous.norm.pow 2)
  have hGreen (i j : Fin (n+2)) :
      (∫ x, ⟪D i j x,V x⟫_ℝ ∂round n) = -(∫ x, ‖L i j x‖^2 ∂round n) := by
    simpa only [real_inner_self_eq_norm_sq,roundFixedRankPair] using
      (show roundFixedRankPair n (D i j) V = -roundFixedRankPair n (L i j) (L i j) from
        round_fixedRank_lie_green hn (e i) (e j) (hL i j) hV)
  unfold roundFixedRankPair fixedRankCasimir fixedRankLieEnergy
  change (∫ x, ⟪(1/(2*(n : ℝ))) • ∑ i, ∑ j, D i j x,V x⟫_ℝ ∂round n) =
    -(∫ x, (1/(2*(n : ℝ))) * ∑ i, ∑ j, ‖L i j x‖^2 ∂round n)
  simp_rw [real_inner_smul_left,sum_inner,integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ fun j _ => hI i j),
    integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ fun j _ => hJ i j),
    integral_finsetSum Finset.univ (fun j _ => hI _ j),
    integral_finsetSum Finset.univ (fun j _ => hJ _ j),hGreen,Finset.sum_neg_distrib,mul_neg]

theorem round_fixedRank_casimir_pair (hn : 0 < n)
    {V W : Amb n → FixedRank n k} (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    roundFixedRankPair n (fixedRankCasimir V) W =
      -((1/(2*(n : ℝ))) * ∑ i : Fin (n+2), ∑ j : Fin (n+2),
        roundFixedRankPair n
          (fixedRankLieDerivative (planeKilling
            ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i) ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) j)) V)
          (fixedRankLieDerivative (planeKilling
            ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i) ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) j)) W)) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let L := fun i j => fixedRankLieDerivative (planeKilling (e i) (e j)) V
  let M := fun i j => fixedRankLieDerivative (planeKilling (e i) (e j)) W
  let D := fun i j => fixedRankLieDerivative (planeKilling (e i) (e j)) (L i j)
  have hL (i j : Fin (n+2)) : ContDiff ℝ ∞ (L i j) := fixedRankLieDerivative_contDiff _ hV
  have hD (i j : Fin (n+2)) : ContDiff ℝ ∞ (D i j) := fixedRankLieDerivative_contDiff _ (hL i j)
  have hI (i j : Fin (n+2)) : Integrable (fun x => ⟪D i j x,W x⟫_ℝ) (round n) :=
    round_integrable_of_continuous ((hD i j).continuous.inner hW.continuous)
  have hGreen (i j : Fin (n+2)) :
      (∫ x, ⟪D i j x,W x⟫_ℝ ∂round n) = -roundFixedRankPair n (L i j) (M i j) :=
    round_fixedRank_lie_green hn (e i) (e j) (hL i j) hW
  change (∫ x, ⟪(1/(2*(n : ℝ))) • ∑ i, ∑ j, D i j x,W x⟫_ℝ ∂round n) =
    -((1/(2*(n : ℝ))) * ∑ i, ∑ j, roundFixedRankPair n (L i j) (M i j))
  simp_rw [real_inner_smul_left,sum_inner,integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ fun j _ => hI i j),
    integral_finsetSum Finset.univ (fun j _ => hI _ j),hGreen,Finset.sum_neg_distrib,mul_neg]

theorem round_fixedRank_casimir_symm (hn : 0 < n) {V W : Amb n → FixedRank n k}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    roundFixedRankPair n (fixedRankCasimir V) W = roundFixedRankPair n V (fixedRankCasimir W) := by
  rw [roundFixedRankPair_comm V (fixedRankCasimir W),round_fixedRank_casimir_pair hn hV hW,
    round_fixedRank_casimir_pair hn hW hV]
  congr 2
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => roundFixedRankPair_comm _ _))

end YauGap.Geometry
