module
public import GapChallenge.Shards.Part02
public import Gap.Endpoint.RoundResidual
public import Gap.Geometry.TensorHeatHilbertSchmidt
public import Gap.Angular.TensorHeatForm
public import Gap.Geometry.TensorLieGreen
public import Gap.Recovery.VectorHeatAdjoint
public import Gap.Geometry.RankThreeIsometry
public import Gap.Angular.RankThreeLength
public import Gap.Geometry.RankThreeTimeDual
public import Gap.Geometry.HeatTraceActual
public import Gap.Selection.WeightedHeatSemigroup
public import Gap.Core.Entropy.Hypercontractivity
public import Gap.Geometry.HeatTraceKernel
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Gap.Selection.FiniteHeatLp
public import Gap.Geometry.HeatTraceCorrelation
public import Gap.Recovery.AnnulusTime
public import Gap.Recovery.DisplacementHeatChain
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Order.Interval.Finset.Nat
public import Gap.Selection.FirstVariationError
public import Gap.Geometry.CurlHeatUpper
public import Gap.Geometry.RankThreeCurlHeat
public import Gap.Geometry.RankThreeCurlNorm
public import Gap.Angular.TensorHeatTimeIdentity
public import Gap.Recovery.RotationTimeKernel
public import Gap.Selection.RotationTensorPrimitiveTime
public import Gap.Selection.RotationTensorPairAdjoint
public import Gap.Recovery.WeightedSourceHeat
public import Gap.Endpoint.WeakCorrectedTensor
public import Gap.Moving.WeakQuartic
public import Gap.Moving.MovingHeatJets
public import Gap.Moving.SpatialTimeTransport
public import Mathlib.MeasureTheory.Function.L2Space


/- Original independently audited shadow block: GapChallenge.Core.Transfer.Instant -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {l : ℝ}

def primitiveAt (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : 0 < s) (hl : 0 < l) : Amb n → ℝ :=
  (smooth_scaled_round_heat_primitive hn hf hs hl).choose

theorem smooth_primitiveAt (hn : 0 < n) (hf : ContDiff ℝ ∞ f)
    (hs : 0 < s) (hl : 0 < l) :
    ContDiff ℝ ∞ (primitiveAt hn hf hs hl) :=
  (smooth_scaled_round_heat_primitive hn hf hs hl).choose_spec.1

end YauGap.Transfer

end
end

/- Original independently audited shadow block: GapChallenge.Angular.LocalHeatCorrection -/
section
open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

@[expose] public section

namespace YauGap.Geometry

open YauGap.Transfer YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}


noncomputable def localHeatCorrectedTensor (hn : 0 < n) (h : SmoothPair ρ A)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) {s l : ℝ} (hs : 0 < s) (hl : 0 < l) :
    Amb n → End n :=
  s • hessS (primitiveAt hn (h.1.mul hg) hs hl) + normalChargeTensor ρ A g -
    tensorRotationHeat hn l.toNNReal (normalChargeTensor ρ A g)

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Angular.LocalChargeHeatSources -/
section
open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public section

namespace YauGap.Geometry

open YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem normalChargeTensor_symmetric (h : SmoothPair ρ A) (g : Amb n → ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (u v : Amb n) :
    ⟪u,normalChargeTensor ρ A g x v⟫_ℝ = ⟪v,normalChargeTensor ρ A g x u⟫_ℝ := by
  change ⟪u,(ρ x*g x) • complement A x v⟫_ℝ = ⟪v,(ρ x*g x) • complement A x u⟫_ℝ
  simp only [real_inner_smul_right]
  have hA := (h.2.2.2 x hx).2.1
  exact congrArg (fun v ↦ (ρ x*g x)*v) ((complement_symmetric hA u v).symm.trans (real_inner_comm _ _))

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Angular.LocalWedgeEnergy -/
section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

variable {n : ℕ}

/-- The antisymmetric product occurring in (W14), represented in the
genuine Hilbert space of rank-three covariant tensors. -/
def wedgeRankThree (d : Amb n) (T : End n) : RankThree n :=
  rankThreeOfForm (wedgeTensor d T)

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Angular.LocalWedgePairing -/
section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ}

theorem continuous_wedgeRankThree : Continuous (fun p : Amb n × End n ↦ wedgeRankThree p.1 p.2) := by
  have hs : ContDiff ℝ ∞ (fun p : Amb n × End n ↦ wedgeRankThree p.1 p.2) := by
    apply contDiff_euclidean.mpr
    rintro ⟨i,j,k⟩
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    change ContDiff ℝ ∞ (fun p : Amb n × End n ↦ wedgeTensor p.1 p.2 (e i) (e j) (e k))
    unfold wedgeTensor
    exact (((contDiff_fst.inner ℝ contDiff_const).mul
      (contDiff_const.inner ℝ (contDiff_snd.clm_apply contDiff_const))).sub
      ((contDiff_fst.inner ℝ contDiff_const).mul
        (contDiff_const.inner ℝ (contDiff_snd.clm_apply contDiff_const))))
  exact hs.continuous

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Selection.PotentialPairing -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Recovery YauGap.Endpoint YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Pointwise conversion from the quadratic stress energy to the squared
norm of the applied stress. It has constant one in every dimension. -/

theorem integral_inner_abs_le_norm_factors {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure (Amb n)} {f g : Amb n → V} (hf : Integrable (fun x => ‖f x‖^2) μ)
    (hg : Integrable (fun x => ‖g x‖^2) μ) :
    |∫ x, ⟪f x,g x⟫_ℝ ∂μ| ≤
      Real.sqrt (∫ x, ‖f x‖^2 ∂μ) * Real.sqrt (∫ x, ‖g x‖^2 ∂μ) := by
  have he := integral_sqrt_mul_sqrt μ hf hg (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ fun _ => sq_nonneg _)
  have hI := he.1
  simp only [Real.sqrt_sq (norm_nonneg _)] at hI
  have hB := he.2
  simp only [Real.sqrt_sq (norm_nonneg _)] at hB
  refine (norm_integral_le_integral_norm (fun x => ⟪f x,g x⟫_ℝ)).trans ?_
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hI
    (ae_of_all _ fun x => abs_real_inner_le_norm _ _)).trans hB

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Geometry.RankThreeCasimirDual -/
section
@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Recovery YauGap.Selection
open scoped ContDiff Topology InnerProductSpace Interval

namespace YauGap.Geometry

variable {n : ℕ}

set_option maxHeartbeats 500000 in
theorem round_rankThree_casimir_pair_abs (hn : 0 < n) {V W : Amb n → RankThree n}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    |roundRankThreePair n (rankThreeCasimir V) W| ≤
      Real.sqrt (∫ x, rankThreeLieEnergy V x ∂round n) *
        Real.sqrt (∫ x, rankThreeLieEnergy W x ∂round n) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let P := Fin (n+2) × Fin (n+2)
  let K (p : P) := planeKilling (e p.1) (e p.2)
  let D (R : Amb n → RankThree n) (p : P) := rankThreeLieDerivative (K p) R
  let f (R : Amb n → RankThree n) (p : P) := ∫ x, ‖D R p x‖^2 ∂round n
  let c := 1/(2*(n : ℝ))
  have hc : 0 ≤ c := by unfold c; positivity
  have hf (R : Amb n → RankThree n) (p : P) : 0 ≤ f R p := integral_nonneg fun _ => sq_nonneg _
  have hPair (p : P) : |roundRankThreePair n (D V p) (D W p)| ≤
      Real.sqrt (f V p)*Real.sqrt (f W p) :=
    integral_inner_abs_le_norm_factors
      (round_integrable_of_continuous ((rankThreeLieDerivative_contDiff (K p) hV).continuous.norm.pow 2))
      (round_integrable_of_continuous ((rankThreeLieDerivative_contDiff (K p) hW).continuous.norm.pow 2))
  have hSum (R : Amb n → RankThree n) (hR : ContDiff ℝ ∞ R) :
      ∫ x, rankThreeLieEnergy R x ∂round n = c*∑ p, f R p := by
    unfold rankThreeLieEnergy
    dsimp only
    rw [integral_const_mul,Fintype.sum_prod_type]
    have hi (i j : Fin (n+2)) : Integrable (fun x => ‖D R (i,j) x‖^2) (round n) :=
      round_integrable_of_continuous ((rankThreeLieDerivative_contDiff (K (i,j)) hR).continuous.norm.pow 2)
    change (c*∫ x, ∑ i, ∑ j, ‖D R (i,j) x‖^2 ∂round n) = c*∑ i, ∑ j, f R (i,j)
    rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
    simp_rw [integral_finsetSum Finset.univ (fun j _ => hi _ j)]
    rfl
  rw [round_rankThree_casimir_pair hn hV hW,abs_neg,hSum V hV,hSum W hW]
  change |c*∑ i, ∑ j, roundRankThreePair n (D V (i,j)) (D W (i,j))| ≤ _
  have hp := Fintype.sum_prod_type (fun p : P => roundRankThreePair n (D V p) (D W p))
  rw [← hp,abs_mul,abs_of_nonneg hc,Real.sqrt_mul hc,Real.sqrt_mul hc]
  have hA : |∑ p, roundRankThreePair n (D V p) (D W p)| ≤
      ∑ p, Real.sqrt (f V p)*Real.sqrt (f W p) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => hPair p)
  have hB := Real.sum_sqrt_mul_sqrt_le Finset.univ (hf V) (hf W)
  refine (mul_le_mul_of_nonneg_left (hA.trans hB) hc).trans_eq ?_
  rw [mul_mul_mul_comm,← pow_two,Real.sq_sqrt hc]

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Geometry.RankThreePrimitiveCasimir -/
section
@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Recovery
open scoped ContDiff Topology InnerProductSpace Interval

namespace YauGap.Geometry

variable {n : ℕ}

set_option maxHeartbeats 600000 in
theorem rankThreeHeatPrimitive_casimirPair (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {R F : Amb n → RankThree n} (hR : ContDiff ℝ ∞ R) (hF : ContDiff ℝ ∞ F) :
    roundRankThreePair n (rankThreeCasimir (rankThreeHeatPrimitive hn t R)) F =
      (1/2) * (roundRankThreePair n (rankThreeRotationHeat hn (Real.toNNReal (2*t)) R) F -
        roundRankThreePair n R F) := by
  let Y := rankThreeHeatPrimitive hn t R
  let Q : ℝ → Amb n → RankThree n := fun r => rankThreeRotationHeat hn (Real.toNNReal r) R
  let G : ℝ → Amb n → RankThree n := fun r => Q (2*r)
  let D : ℝ → Amb n → RankThree n := fun r => rankThreeCasimir (G r)
  let j : ℝ × Amb n → ℝ × Amb n := fun p => (2*p.1,p.2)
  have hj : Continuous j := (continuous_fst.const_mul 2).prodMk continuous_snd
  let q : ℝ × Amb n → RankThree n := fun p => Q p.1 p.2
  have hq : Continuous q := rankThreeRotationHeat_joint_continuous hn hR
  have hG : Continuous (Function.uncurry G) := Continuous.comp (g := q) (f := j) hq hj
  let d : ℝ × Amb n → RankThree n := fun p => rankThreeCasimir (Q p.1) p.2
  have hd : Continuous d := rankThreeCasimir_heat_joint_continuous hn hR
  have hD : Continuous (Function.uncurry D) := Continuous.comp (g := d) (f := j) hd hj
  have hY : ContDiff ℝ ∞ Y := rankThreeHeatPrimitive_contDiff hn ht hR
  have hFTC (x : Amb n) : (∫ r in 0..t, D r x) = (2 : ℝ)⁻¹ • (Q (2*t) x - R x) := by
    have h₁ := intervalIntegral.integral_comp_mul_left (fun r => rankThreeCasimir (Q r) x)
      (a := 0) (b := t) (c := 2) (by norm_num)
    simp only [mul_zero] at h₁
    change (∫ r in 0..t, D r x) = (2 : ℝ)⁻¹ • ∫ r in 0..(2*t),rankThreeCasimir (Q r) x at h₁
    have h₂ : (∫ r in 0..(2*t),rankThreeCasimir (Q r) x) = Q (2*t) x - R x :=
      rankThreeHeat_timeFTC hn hR x (by positivity : 0 ≤ 2*t)
    exact h₁.trans (congrArg (fun z : RankThree n => (2 : ℝ)⁻¹ • z) h₂)
  have hPair : roundRankThreePair n (rankThreeCasimir Y) F =
      roundRankThreePair n (fun x => ∫ r in 0..t, D r x) F := by
    rw [round_rankThree_casimir_symm hn hY hF]
    change roundRankThreePair n (fun x => ∫ r in 0..t,G r x) (rankThreeCasimir F) = _
    rw [rankThreePair_timeIntegral ht hG (rankThreeCasimir_contDiff hF).continuous,
      rankThreePair_timeIntegral ht hD hF.continuous]
    apply intervalIntegral.integral_congr
    intro r _
    change roundRankThreePair n (G r) (rankThreeCasimir F) =
      roundRankThreePair n (rankThreeCasimir (G r)) F
    exact (round_rankThree_casimir_symm hn (rankThreeRotationHeat_contDiff hn _ hR) hF).symm
  rw [hPair]
  have hQ : ContDiff ℝ ∞ (Q (2*t)) := rankThreeRotationHeat_contDiff hn _ hR
  have hi : Integrable (fun x => ⟪Q (2*t) x,F x⟫_ℝ) (round n) :=
    round_integrable_of_continuous (hQ.continuous.inner hF.continuous)
  have hm : Integrable (fun x => ⟪R x,F x⟫_ℝ) (round n) :=
    round_integrable_of_continuous (hR.continuous.inner hF.continuous)
  unfold roundRankThreePair
  simp_rw [hFTC,real_inner_smul_left,inner_sub_left,integral_const_mul,integral_sub hi hm,one_div]
  rfl

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Geometry.CurlAdjointVolume -/
section
@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Recovery YauGap.Selection
open scoped ContDiff Topology InnerProductSpace Interval

namespace YauGap.Geometry

variable {n : ℕ}

theorem rankThreeHeat_normSq_mono (hn : 0 < n) {V : Amb n → RankThree n}
    (hV : ContDiff ℝ ∞ V) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ x, ‖rankThreeRotationHeat hn (Real.toNNReal t) V x‖^2 ∂round n) ≤
      ∫ x, ‖rankThreeRotationHeat hn (Real.toNNReal s) V x‖^2 ∂round n := by
  let Q := fun r : ℝ => rankThreeRotationHeat hn (Real.toNNReal r) V
  let W := Q s
  have hW : ContDiff ℝ ∞ W := rankThreeRotationHeat_contDiff hn _ hV
  have hr : 0 ≤ t-s := sub_nonneg.mpr hst
  have h := rankThreeHeat_energy_dissipation hn hW hr
  have he : rankThreeRotationHeat hn (Real.toNNReal (t-s)) W = Q t := by
    funext x
    rw [← rankThreeRotationHeat_semigroup hn _ _ hV,← Real.toNNReal_add hs hr]
    rw [show s+(t-s)=t by ring]
  dsimp only at h
  rw [he] at h
  have hN : 0 ≤ ∫ r in 0..(t-s), ∫ x, rankThreeLieEnergy
      (rankThreeRotationHeat hn (Real.toNNReal r) W) x ∂round n := by
    apply intervalIntegral.integral_nonneg hr
    intro r _
    apply integral_nonneg
    intro x
    unfold rankThreeLieEnergy
    positivity
  change (∫ x, ‖W x‖^2 ∂round n) - (∫ x, ‖Q t x‖^2 ∂round n) =
        2*(∫ r in 0..(t-s), ∫ x, rankThreeLieEnergy
          (rankThreeRotationHeat hn (Real.toNNReal r) W) x ∂round n) at h
  change (∫ x, ‖Q t x‖^2 ∂round n) ≤ ∫ x, ‖W x‖^2 ∂round n
  linarith only [h,hN]

set_option maxHeartbeats 750000 in
theorem round_curl_pair_volume_bound (hn : 0 < n) {F : Amb n → RankThree n} {W : Amb n → End n}
    (hF : ContDiff ℝ ∞ F) (hW : ContDiff ℝ ∞ W)
    (hT : TangentRoundTensor W)
    (hS : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,W x v⟫_ℝ = ⟪v,W x u⟫_ℝ) :
    |roundRankThreePair n F (roundCurlRankThree W)| ≤
      (Real.sqrt (∫ x, ‖F x‖^2 ∂round n) + 2*Real.sqrt (∫ x, rankThreeLieEnergy F x ∂round n)) *
        Real.sqrt (∫ x, hsSq (W x) ∂round n) := by
  let R := roundCurlRankThree W
  let Q := fun r : ℝ => rankThreeRotationHeat hn (Real.toNNReal r) R
  let Y := rankThreeHeatPrimitive hn (1/2) R
  let B := ∫ x, hsSq (W x) ∂round n
  let M := ∫ x, ‖F x‖^2 ∂round n
  let E := ∫ x, rankThreeLieEnergy F x ∂round n
  have hR : ContDiff ℝ ∞ R := roundCurlRankThree_contDiff hW
  have hY : ContDiff ℝ ∞ Y := rankThreeHeatPrimitive_contDiff hn (by norm_num) hR
  have hP := rankThreeHeatPrimitive_casimirPair hn (by norm_num : 0 ≤ (1/2 : ℝ)) hR hF
  rw [show (2 : ℝ)*(1/2)=1 by norm_num] at hP
  change roundRankThreePair n (rankThreeCasimir Y) F =
    1/2*(roundRankThreePair n (Q 1) F-roundRankThreePair n R F) at hP
  have hE : (∫ x, rankThreeLieEnergy Y x ∂round n) ≤ B := by
    have h := rankThreeHeatPrimitive_energy hn (by norm_num : 0 ≤ (1/2 : ℝ)) hR
    have h' := round_tensor_curl_heat_integrated_upper hn hW hT hS (by norm_num : 0 ≤ (1/2 : ℝ))
    change (∫ x, rankThreeLieEnergy Y x ∂round n) ≤ (1/2)*∫ r in 0..(1/2 : ℝ), ∫ x, ‖Q r x‖^2 ∂round n at h
    change (∫ r in 0..(1/2 : ℝ), ∫ x, ‖Q r x‖^2 ∂round n) ≤ B at h'
    have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
    linarith only [h,h',hB]
  have hEnd : (∫ x, ‖Q 1 x‖^2 ∂round n) ≤ B := by
    let q : ℝ × Amb n → RankThree n := fun p => Q p.1 p.2
    have hq : Continuous q := rankThreeRotationHeat_joint_continuous hn hR
    have hi : IntervalIntegrable (fun r => ∫ x, ‖Q r x‖^2 ∂round n) volume 0 1 :=
      jointIntervalIntegrable_round_time (by norm_num) ((hq.comp continuous_swap).norm.pow 2)
    have hm := intervalIntegral.integral_mono_on (by norm_num : 0 ≤ (1 : ℝ))
      (intervalIntegrable_const (c := (∫ x, ‖Q 1 x‖^2 ∂round n))) hi
      (fun r hr => rankThreeHeat_normSq_mono hn hR hr.1 hr.2)
    simp only [intervalIntegral.integral_const,sub_zero,one_smul] at hm
    exact hm.trans (round_tensor_curl_heat_integrated_upper hn hW hT hS (by norm_num : 0 ≤ (1 : ℝ)))
  have h₁ : |roundRankThreePair n (Q 1) F| ≤ Real.sqrt B*Real.sqrt M :=
    (integral_inner_abs_le_norm_factors
      (round_integrable_of_continuous ((rankThreeRotationHeat_contDiff hn _ hR).continuous.norm.pow 2))
      (round_integrable_of_continuous (hF.continuous.norm.pow 2))).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hEnd) (Real.sqrt_nonneg _))
  have h₂ : |roundRankThreePair n (rankThreeCasimir Y) F| ≤ Real.sqrt B*Real.sqrt E :=
    (round_rankThree_casimir_pair_abs hn hY hF).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hE) (Real.sqrt_nonneg _))
  rw [roundRankThreePair_comm F R]
  change |roundRankThreePair n R F| ≤ _
  have he : roundRankThreePair n R F = roundRankThreePair n (Q 1) F -
      2*roundRankThreePair n (rankThreeCasimir Y) F := by linarith only [hP]
  rw [he]
  calc
    _ ≤ |roundRankThreePair n (Q 1) F| + 2*|roundRankThreePair n (rankThreeCasimir Y) F| := by
      refine (abs_sub (roundRankThreePair n (Q 1) F)
        (2*roundRankThreePair n (rankThreeCasimir Y) F)).trans_eq ?_
      rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ Real.sqrt B*Real.sqrt M + 2*(Real.sqrt B*Real.sqrt E) :=
      add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num))
    _ = _ := by change _ = (Real.sqrt M+2*Real.sqrt E)*Real.sqrt B; ring

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Geometry.LocalTensorPrimitives -/
section
@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Recovery
open scoped ContDiff Topology InnerProductSpace Interval

namespace YauGap.Geometry

variable {n : ℕ}

def localCurlPrimitive (hn : 0 < n) (t : ℝ) (P : Amb n → End n) (x : Amb n) : RankThree n :=
  ∫ r in 0..t, rankThreeRotationHeat hn (Real.toNNReal r) (roundCurlRankThree P) x

def localCurrentPrimitive (hn : 0 < n) (t : ℝ) (R : Amb n → Amb n) (x : Amb n) : Amb n :=
  ∫ r in 0..t, vectorRotationHeat hn (Real.toNNReal r) R x

def tensorCurvatureSource (P : Amb n → End n) (x : Amb n) : End n :=
  (n : ℝ)⁻¹ • (((n : ℝ)+1) • P x - roundTensorTrace P x • proj x)

def localCurvaturePrimitive (hn : 0 < n) (t : ℝ) (P : Amb n → End n) (x : Amb n) : End n :=
  ∫ r in 0..t, tensorRotationHeat hn (Real.toNNReal r) (tensorCurvatureSource P) x

theorem tensorCurvatureSource_smooth {P : Amb n → End n} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (tensorCurvatureSource P) :=
  ((hP.const_smul _).sub ((contDiff_roundTensorTrace hP).smul contDiff_proj)).const_smul _

theorem localCurlPrimitive_smooth (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {P : Amb n → End n} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (localCurlPrimitive hn t P) := by
  let R := roundCurlRankThree P
  let k : Amb n → End n → RankThree n := fun x A => rankThreePullback A (R (A x))
  have hk : ContDiff ℝ ∞ (Function.uncurry k) :=
    rankThreePullback_contDiff_param (roundCurlRankThree_contDiff hP)
  exact intervalIntegral_rotationHeat_contDiff hn ht hk

theorem localCurrentPrimitive_smooth (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {R : Amb n → Amb n} (hR : ContDiff ℝ ∞ R) :
    ContDiff ℝ ∞ (localCurrentPrimitive hn t R) := by
  let k : Amb n → End n → Amb n := fun x A => A.adjoint (R (A x))
  have hk : ContDiff ℝ ∞ (Function.uncurry k) := rotationVector_contDiff_param hR
  exact intervalIntegral_rotationHeat_contDiff hn ht hk

theorem localCurvaturePrimitive_smooth (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {P : Amb n → End n} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (localCurvaturePrimitive hn t P) := by
  let k : Amb n → End n → End n := fun x A => A.adjoint * tensorCurvatureSource P (A x) * A
  have hk : ContDiff ℝ ∞ (Function.uncurry k) := rotationTensor_contDiff_param (tensorCurvatureSource_smooth hP)
  exact intervalIntegral_rotationHeat_contDiff hn ht hk

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Geometry.LocalCorrectedEnergy -/
section
@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Recovery YauGap.Selection YauGap.Transfer
open scoped ContDiff Topology InnerProductSpace Interval

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem localHeatCorrectedTensor_geometry (hn : 0 < n) (h : SmoothPair ρ A)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    let Z := localHeatCorrectedTensor hn h hg hs ht
    ContDiff ℝ ∞ Z ∧ TangentRoundTensor Z ∧
      (∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,Z x v⟫_ℝ = ⟪v,Z x u⟫_ℝ) := by
  let U := primitiveAt hn (h.1.mul hg) hs ht
  let P := normalChargeTensor ρ A g
  let Q := tensorRotationHeat hn t.toNNReal P
  have hU : ContDiff ℝ ∞ U := smooth_primitiveAt hn (h.1.mul hg) hs ht
  have hP : ContDiff ℝ ∞ P := normalChargeTensor_smooth h hg
  have hPT : TangentRoundTensor P := fun _ hx => normalChargeTensor_tangent hn h g hx
  have hPS (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (u v : Amb n) :
      ⟪u,P x v⟫_ℝ = ⟪v,P x u⟫_ℝ := normalChargeTensor_symmetric h g hx u v
  have hQT : TangentRoundTensor Q := tensorRotationHeat_tangent hn _ hP.continuous hPT hPS
  have hQS (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (u v : Amb n) :
      ⟪u,Q x v⟫_ℝ = ⟪v,Q x u⟫_ℝ := tensorRotationHeat_symmetric hn _ hP.continuous hx hPS u v
  have hHZ (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : hessS U x x = 0 := by
    change proj x (fderiv ℝ (gradS U) x (proj x x)) = 0
    rw [proj_position_zero hn hx,map_zero,map_zero]
  have hHT (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (u : Amb n) : ⟪hessS U x u,x⟫_ℝ = 0 :=
    proj_tangent hn hx _
  refine ⟨(((contDiff_covD (contDiff_gradS hU)).const_smul s).add hP).sub
    (tensorRotationHeat_contDiff hn _ hP),?_,?_⟩
  · intro x hx
    refine ⟨?_,?_⟩
    · change s • hessS U x x + P x x-Q x x = 0
      rw [hHZ x hx,(hPT x hx).1,(hQT x hx).1,smul_zero,add_zero,sub_zero]
    · intro u
      change ⟪s • hessS U x u + P x u-Q x u,x⟫_ℝ = 0
      simp only [inner_sub_left,inner_add_left,real_inner_smul_left,hHT x hx,
        (hPT x hx).2 u,(hQT x hx).2 u,mul_zero,add_zero,sub_zero]
  · intro x hx u v
    change ⟪u,s • hessS U x v + P x v-Q x v⟫_ℝ = ⟪v,s • hessS U x u + P x u-Q x u⟫_ℝ
    have hH : ⟪u,hessS U x v⟫_ℝ = ⟪v,hessS U x u⟫_ℝ :=
      (real_inner_comm _ _).trans (hessS_symmetric hn hx hU v u)
    simp only [inner_sub_right,inner_add_right,real_inner_smul_right,hH,hPS x hx u v,hQS x hx u v]

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Recovery.ObservedVectorLp -/
section
@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Moving Metric InnerProductSpace
open scoped ENNReal Topology InnerProductSpace

variable {n : ℕ}

theorem hilbert_Lp_normSq {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure α} (u : Lp H 2 μ) :
    ‖u‖^2 = ∫ x,‖u x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

end YauGap.Recovery

end
end
