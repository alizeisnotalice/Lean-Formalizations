module
public import GapChallenge.Shards.Part04
public import Gap.Moving.ObstacleVolumePointwise
public import Gap.Moving.LpFiberConvergence
public import Gap.Geometry.TensorHeatTaylorPolynomial
public import Gap.Recovery.HessianCurl
public import Gap.Angular.ActualProjectedScore
public import Gap.Endpoint.StressCenterAngle
public import Gap.Recovery.WeightedRotationMoment
public import Gap.Angular.RotationScalarHeat
public import Gap.Geometry.CorrectedContraction
public import Gap.Core.Measure.WeakKernel
public import Gap.Endpoint.HeatDisplacement
public import Gap.Moving.ActualMovingBudget
public import Gap.Endpoint.ActualCommonOverlap
public import Gap.Endpoint.ActivationOverlap


/- Original independently audited shadow block: GapChallenge.Angular.WeakSobolevProduct -/
section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ}

theorem memLp_round_bdd_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Amb n → ℝ} {v : Amb n → E} (hf : AEStronglyMeasurable f (round n))
    (hv : MemLp v 2 (round n)) {M : ℝ} (hM : ∀ᵐ x ∂round n, |f x| ≤ M) :
    MemLp (fun x ↦ f x • v x) 2 (round n) := by
  apply (hv.norm.const_mul M).mono' (hf.smul hv.aestronglyMeasurable)
  filter_upwards [hM] with x hx
  change ‖f x • v x‖ ≤ M * ‖v x‖
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Angular.WeakCurlProductRule -/
section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Endpoint YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ}

def wedgeTensorFirstLinear (T : End n) : Amb n →ₗ[ℝ] RankThree n where
  toFun d := wedgeRankThree d T
  map_add' u v := by
    ext ⟨i,j,k⟩
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    change wedgeTensor (u+v) T (e i) (e j) (e k) =
      wedgeTensor u T (e i) (e j) (e k)+wedgeTensor v T (e i) (e j) (e k)
    simp only [wedgeTensor,inner_add_left]
    ring
  map_smul' r u := by
    ext ⟨i,j,k⟩
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    change wedgeTensor (r • u) T (e i) (e j) (e k) = r*wedgeTensor u T (e i) (e j) (e k)
    simp only [wedgeTensor,real_inner_smul_left]
    ring

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Angular.PhysicalCurlGraph -/
section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Endpoint YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ}

def wedgeFirstCLM (T : End n) : Amb n →L[ℝ] RankThree n :=
  (wedgeTensorFirstLinear T).toContinuousLinearMap

theorem wedgeFirstCLM_continuous : Continuous (wedgeFirstCLM (n := n)) := by
  apply continuous_clm_apply.mpr
  intro u
  exact continuous_wedgeRankThree.comp (continuous_const.prodMk continuous_id)

def roundHessianCurlLp (y : RoundDomain n) : Lp (RankThree n) 2 (round n) :=
  (-(n:ℝ)⁻¹) • roundContinuousFiber (fun x : Amb n ↦ wedgeFirstCLM (proj x))
    (wedgeFirstCLM_continuous.comp continuous_proj) (roundH2Gradient y)


def roundScalarCurlColumn (T : SmoothSymTangentTensorFields n) (x : Amb n) :
    ℝ →L[ℝ] RankThree n :=
  ContinuousLinearMap.toSpanSingleton ℝ (roundCurlRankThree T.val x)

theorem roundScalarCurlColumn_continuous (T : SmoothSymTangentTensorFields n) :
    Continuous (roundScalarCurlColumn T) :=
  (ContinuousLinearMap.toSpanSingletonLIE (𝕜 := ℝ) (E := RankThree n)).continuous.comp
    (roundCurlRankThree_contDiff (smoothSymTangent T).1).continuous

def roundProductCurlLp (T : SmoothSymTangentTensorFields n)
    (u : Lp ℝ 2 (round n)) (du : Lp (Amb n) 2 (round n)) : Lp (RankThree n) 2 (round n) :=
  roundContinuousFiber (roundScalarCurlColumn T) (roundScalarCurlColumn_continuous T) u +
    roundContinuousFiber (fun x ↦ wedgeFirstCLM (T.val x))
      (wedgeFirstCLM_continuous.comp (smoothSymTangent T).1.continuous) du

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Endpoint.TransferScoreSplit -/
section
@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory InnerProductSpace TensorProduct Geometry Heat Transfer
open scoped InnerProductSpace TensorProduct ContDiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]


variable {n : ℕ} {A : Amb n → End n} {ρ : Amb n → ℝ}

abbrev RoundBivector (n : ℕ) := Amb n ⊗[ℝ] Amb n

end YauGap.Endpoint

end
end

/- Original independently audited shadow block: GapChallenge.Core.Transfer.LineMoment -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open Heat
variable {l Q d : ℝ} {x a : Amb n}


def directionCost (hn : 0 < n) (l : ℝ) (ρ : Amb n → ℝ) (A : Amb n → End n)
    (w : Amb n → ℝ) (x a : Amb n) :=
  ⟪tensorRotationHeat hn l.toNNReal (stressSource ρ A w) x a,a⟫_ℝ

end YauGap.Transfer

end
end

/- Original independently audited shadow block: GapChallenge.Core.Comparison.Pair -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal

structure Charge (f : Amb n → ℝ) : Prop where
  meas : Measurable f
  bdd : ∃ M : ℝ, Bounded M f
  pos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ f x

end YauGap.Comparison

end
end

/- Original independently audited shadow block: GapChallenge.Core.Comparison.Density -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal
variable {hn : 0 < n} {h : SmoothPair ρ A} {ε b c C T : ℝ}

def raw (f : Amb n → ℝ) := (round n).withDensity (fun x => ENNReal.ofReal (f x))

end YauGap.Comparison

end
end

/- Original independently audited shadow block: GapChallenge.Core.Comparison.Mask -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal
variable {hn : 0 < n} {h : SmoothPair ρ A} {ε b c C T : ℝ}

variable {D t l : ℝ}

structure MaskAt (X : Set (Amb n)) (D : ℝ) (F : Amb n → ℝ) : Prop where
  hd : 0 ≤ D
  meas : Measurable F
  pos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ F x
  sup : ∀ x, ‖x‖ = Real.sqrt n → F x ≤ D
  van : ∀ x, ‖x‖ = Real.sqrt n → x ∉ X → F x = 0

end YauGap.Comparison

end
end

/- Original independently audited shadow block: GapChallenge.Core.Comparison.Factor -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

def rate := bandHeatExponent/2

end YauGap.Comparison

end
end

/- Original independently audited shadow block: GapChallenge.Core.Comparison.Occupation -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal
variable {hn : 0 < n} {h : SmoothPair ρ A} {ε b c C T : ℝ}

def residence (c C : ℝ) :=
  Real.exp (2*rate)*(20*(1+Real.log (C/c)+(52:ℝ)*Real.log 2))*(1+2/rate)/(1-Real.exp (-rate/2))

end YauGap.Comparison

end
end

/- Original independently audited shadow block: GapChallenge.Core.Comparison.Average -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal

def average (T : ℝ) (F : ℝ × ℝ → ℝ≥0∞) :=
  ∫⁻ a in Iic (Real.log T), movingPareto (fun z => F (a,z))

end YauGap.Comparison

end
end

/- Original independently audited shadow block: GapChallenge.Core.Comparison.Fraction -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {r t l H a : ℝ}

def firstExponent : ℝ := 51/100
def gainExponent : ℝ := 49/100

end YauGap.Comparison

end
end
