module
public import GapChallenge.Shards.Part06
public import Gap.Recovery.CommonDensityTrace
public import Gap.Geometry.CorrectedSquare
public import Gap.Geometry.RankThreeLiePath
public import Gap.Angular.TensorColumnEnergy
public import Gap.Recovery.PositiveTraceVector
public import Gap.Recovery.VectorHeatContinuity
public import Gap.Core.Measure.ParamIntegral
public import Gap.Core.Measure.Directional
public import Gap.Selection.CommonMovingHeatLevel
public import Gap.Moving.SmoothGraph


/- Original independently audited shadow block: GapChallenge.Selection.RotationTensorLocalizedJetBound -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

local notation "tc" => Geometry.tensorCoordinates

private theorem tensorCoords_continuous (V : Amb n → End n) (hV : Continuous V) :
    Continuous (fun x => tc (V x)) :=
  Geometry.tensorCoordinates.toContinuousLinearMap.continuous.comp hV

def tensorScaledCutJet (t : ℝ) (χ : Amb n → ℝ) (U : Amb n → End n) (x : Amb n) :
    WithLp 2 (TensorCoordinates n × TensorLieJet n) :=
  WithLp.toLp 2 ((Real.sqrt t⁻¹*χ x) • tc (U x),χ x • rotationTensorJet U x)

theorem tensorScaledCutJet_continuous (t : ℝ) {χ : Amb n → ℝ} (hχ : Continuous χ)
    {U : Amb n → End n} (hU : ContDiff ℝ ∞ U) :
    Continuous (tensorScaledCutJet t χ U) := by
  apply (WithLp.prod_continuous_toLp 2 (TensorCoordinates n) (TensorLieJet n)).comp
  exact ((hχ.const_mul _).smul (tensorCoords_continuous _ hU.continuous)).prodMk (hχ.smul (rotationTensorJet_continuous hU))

theorem tensorScaledCutJet_inner {t : ℝ} (ht : 0 ≤ t) (χ : Amb n → ℝ)
    (U V : Amb n → End n) (x : Amb n) :
    ⟪tensorScaledCutJet t χ U x,tensorScaledCutJet t χ V x⟫_ℝ =
      (χ x)^2*⟪rotationTensorJet U x,rotationTensorJet V x⟫_ℝ + t⁻¹*((χ x)^2*⟪tc (U x),tc (V x)⟫_ℝ) := by
  rw [WithLp.prod_inner_apply]
  change ⟪(Real.sqrt t⁻¹*χ x) • tc (U x),(Real.sqrt t⁻¹*χ x) • tc (V x)⟫_ℝ +
    ⟪χ x • rotationTensorJet U x,χ x • rotationTensorJet V x⟫_ℝ = _
  simp only [real_inner_smul_left,real_inner_smul_right]
  rw [show (Real.sqrt t⁻¹*χ x)*(Real.sqrt t⁻¹*χ x*⟪tc (U x),tc (V x)⟫_ℝ) =
    (Real.sqrt t⁻¹)^2*((χ x)^2*⟪tc (U x),tc (V x)⟫_ℝ) by ring,Real.sq_sqrt (inv_nonneg.mpr ht)]
  ring

theorem tensorScaledCutJet_normSq {t : ℝ} (ht : 0 ≤ t) (χ : Amb n → ℝ)
    (U : Amb n → End n) (x : Amb n) :
    ‖tensorScaledCutJet t χ U x‖^2 =
      (χ x)^2*(‖rotationTensorJet U x‖^2 + t⁻¹*‖tc (U x)‖^2) := by
  have h := tensorScaledCutJet_inner ht χ U U x
  simp only [real_inner_self_eq_norm_sq] at h
  rw [h]
  ring

theorem tensorJetTest_pair_cutJet (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) {U V : Amb n → End n}
    (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) :
    roundTensorPair n (tensorJetTest t χ U) V =
      ∫ x,⟪tensorScaledCutJet t χ U x,tensorScaledCutJet t χ V x⟫_ℝ ∂round n := by
  have h₁ : Integrable (fun x => (χ x)^2*⟪rotationTensorJet U x,rotationTensorJet V x⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable ((hχ.continuous.pow 2).mul
      ((rotationTensorJet_continuous hU).inner (rotationTensorJet_continuous hV)))
  have h₂ : Integrable (fun x => (χ x)^2*⟪tc (U x),tc (V x)⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable ((hχ.continuous.pow 2).mul ((tensorCoords_continuous _ hU.continuous).inner (tensorCoords_continuous _ hV.continuous)))
  rw [tensorJetTest_pair hn t hχ hU hV]
  simp_rw [tensorScaledCutJet_inner ht]
  rw [integral_add h₁ (h₂.const_mul t⁻¹),integral_const_mul]

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Selection.RotationTensorLevelJet -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

theorem tensorPrimitive_pair_integral (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L)
    {F G : Amb n → End n} (hF : Continuous F) (hG : ContDiff ℝ ∞ G) :
    roundTensorPair n F (tensorHeatPrimitive hn L G) =
      ∫ l in 0..L,roundTensorPair n F (tensorRotationHeat hn (Real.toNNReal l) G) := by
  rw [roundTensorPair_comm]
  unfold tensorHeatPrimitive
  rw [roundTensorPair_time_integral hL (tensorRotationHeat_joint_continuous hn hG.continuous) hF]
  exact intervalIntegral.integral_congr (fun l _ => roundTensorPair_comm _ _)

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Geometry.LocalChargeDualM16 -/
section
@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Recovery YauGap.Moving YauGap.Heat
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

def centralDensityLaw (τ : Measure (Amb n)) (W : Amb n → ℝ) (B : Set (Amb n)) : Measure (Amb n) :=
  (τ.restrict B).withDensity (fun x => ENNReal.ofReal (W x))

def scalarFirstEnergy (r : ℝ) (Y : Amb n → ℝ) : ℝ :=
  ∫ x, r⁻¹ * Y x^2 + ‖gradS Y x‖^2 ∂round n

/-- Squared negative norm of the scalar volume charge, using the genuine
smooth round tests in the first-energy unit ball. -/
def scalarChargeDualSq (r : ℝ) (F : Amb n → ℝ) : ℝ :=
  sSup {z : ℝ | ∃ Y : Amb n → ℝ, ContDiff ℝ ∞ Y ∧ scalarFirstEnergy r Y ≤ 1 ∧
    z = (∫ x, F x*Y x ∂round n)^2}

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Core.Components.Metric -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Components
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

local notation "tc" => Geometry.tensorCoordinates
open YauGap.Recovery
open scoped Interval

def normalizedId (n : ℕ) : End n := (Real.sqrt ((n:ℝ)+2))⁻¹ • (1 : End n)

theorem identity_sq (n : ℕ) : hsSq (1 : End n) = (n:ℝ)+2 := by
  rw [hsSq_eq_sum_columns]
  simp

theorem id_norm (n : ℕ) : ‖tc (normalizedId n)‖ = 1 := by
  have he : ‖tc (1 : End n)‖ = Real.sqrt ((n:ℝ)+2) := by
    rw [← identity_sq n,hsSq,Real.sqrt_sq (norm_nonneg _)]
  unfold normalizedId
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt ((n:ℝ)+2))⁻¹),
    he,inv_mul_cancel₀ (by positivity)]

def scalarPart (n : ℕ) : End n →L[ℝ] ℝ :=
  (innerSL ℝ (tc (normalizedId n))).comp Geometry.tensorCoordinates.toContinuousLinearMap

theorem scalarPart_inner (T : End n) :
    scalarPart n T = ⟪tc (normalizedId n),tc T⟫_ℝ := rfl

theorem scalarPart_le (T : End n) : |scalarPart n T| ≤ ‖tc T‖ := by
  rw [scalarPart_inner]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [id_norm,one_mul])

theorem scalarPart_eq (T : End n) :
    scalarPart n T = (Real.sqrt ((n:ℝ)+2))⁻¹ * LinearMap.trace ℝ (Amb n) T.toLinearMap := by
  rw [scalarPart_inner,normalizedId,map_smul,real_inner_smul_left,real_inner_comm,
    tensor_inner_eq_trace _ _ (by intro a b; rfl)]
  rfl

theorem scalarPart_comm (T U : End n) : scalarPart n (T*U) = scalarPart n (U*T) := by
  rw [scalarPart_eq,scalarPart_eq]
  congr 1
  exact LinearMap.trace_comp_comm' U.toLinearMap T.toLinearMap

end YauGap.Components

end
end

/- Original independently audited shadow block: GapChallenge.Core.Components.Jet -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Components
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

local notation "tc" => Geometry.tensorCoordinates
open YauGap.Recovery
open scoped Interval


theorem lie_part (K : End n) (hU : ContDiff ℝ ∞ U) (x : Amb n) :
    fderiv ℝ (scalarPart n ∘ U) x (K x) = scalarPart n (tensorLieDerivative K U x) := by
  have h1 := hU.differentiable (by simp) x
  rw [fderiv_comp x (scalarPart n).differentiableAt h1,
    (scalarPart n).fderiv,tensorLieDerivative,map_sub,map_add,scalarPart_comm (U x) K,
    add_sub_cancel_right]
  rfl

theorem rotation_sq (U : Amb n → End n) (x : Amb n) :
    ‖rotationTensorJet U x‖^2 = (1/(2*(n:ℝ))) *
    ∑ i : RotationPlanes n, hsSq (tensorLieDerivative (coordinateKilling i) U x) := by
  rw [PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ‖Real.sqrt (1/(2*(n:ℝ))) • tc (tensorLieDerivative (coordinateKilling i) U x)‖^2 = _
  rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (by positivity)]
  rfl

theorem part_jet (hn : 0 < n) (hU : ContDiff ℝ ∞ U) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ‖gradS (scalarPart n ∘ U) x‖^2 ≤ ‖rotationTensorJet U x‖^2 := by
  rw [rotation_sq,← coordinateKilling_scalar_energy hn _ hx]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  rw [lie_part _ hU]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (scalarPart_le (tensorLieDerivative (coordinateKilling i) U x)) 2
  rwa [sq_abs] at hh

end YauGap.Components

end
end

/- Original independently audited shadow block: GapChallenge.Core.Components.Dual -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Components
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

local notation "tc" => Geometry.tensorCoordinates
open YauGap.Recovery
open scoped Interval

def DualBound (r : ℝ) (F : Amb n → ℝ) (N : ℝ) : Prop :=
  ∀ Y : Amb n → ℝ, ContDiff ℝ ∞ Y →
    |∫ x, F x*Y x ∂round n| ≤ N*Real.sqrt (scalarFirstEnergy r Y)

theorem tensor_energy (r : ℝ) (hU : ContDiff ℝ ∞ U) :
    tensorRoundH1 r U = Real.sqrt
      (∫ x, r⁻¹ * hsSq (U x) + ‖rotationTensorJet U x‖^2 ∂round n) := by
  have hc : Continuous (fun x => hsSq (U x)) :=
    ((Geometry.tensorCoordinates.toContinuousLinearMap.continuous.comp hU.continuous).norm.pow 2)
  have hi : Integrable (fun x => ‖rotationTensorJet U x‖^2) (round n) :=
    round_integrable_of_continuous ((rotationTensorJet_continuous hU).norm.pow 2)
  rw [integral_add ((round_integrable_of_continuous hc).const_mul r⁻¹) hi,
    integral_const_mul,add_comm]
  rfl

theorem contraction (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) (hU : ContDiff ℝ ∞ U) :
    Real.sqrt (scalarFirstEnergy r (scalarPart n ∘ U)) ≤ tensorRoundH1 r U := by
  have hv := (scalarPart n).contDiff.comp hU
  have hc : Continuous (fun x => hsSq (U x)) :=
    ((Geometry.tensorCoordinates.toContinuousLinearMap.continuous.comp hU.continuous).norm.pow 2)
  rw [tensor_energy _ hU]
  apply Real.sqrt_le_sqrt
  apply integral_mono_ae (round_integrable_of_continuous
    (((hv.continuous.pow 2).const_mul _).add ((contDiff_gradS hv).continuous.norm.pow 2)))
    (round_integrable_of_continuous
      ((hc.const_mul _).add ((rotationTensorJet_continuous hU).norm.pow 2)))
  filter_upwards [round_support n] with x hx
  have ha := pow_le_pow_left₀ (abs_nonneg _) (scalarPart_le (U x)) 2
  rw [sq_abs] at ha
  exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ r⁻¹))
    (part_jet hn hU hx)

end YauGap.Components

end
end

/- Original independently audited shadow block: GapChallenge.Selection.RotationTensorSummedLevelHeat -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set Metric Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

abbrev TensorValueJet (n : ℕ) := WithLp 2 (TensorCoordinates n × TensorLieJet n)

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Core.RankOne.CovMeasure -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.RankOne
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {X : Type*} [MeasurableSpace X] {U : X → Amb n → Amb n} {L : X → ℝ}

def derivative (U : Amb n → Amb n) (x : Amb n) := Geometry.tensorCoordinates (covD U x)

theorem derivative_continuous {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) :
    Continuous (derivative Y) :=
  Geometry.tensorCoordinates.continuous_of_finiteDimensional.comp (contDiff_covD hY).continuous

end YauGap.RankOne

end
end

/- Original independently audited shadow block: GapChallenge.Core.Components.Graph -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Components
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

abbrev ValueJet (n : ℕ) := WithLp 2 (ℝ × Amb n)

def valueJet (Y : Amb n → ℝ) (x : Amb n) : ValueJet n :=
  WithLp.toLp 2 (Y x, gradS Y x)

theorem valueJet_cont {Y : Amb n → ℝ} (hY : ContDiff ℝ ∞ Y) :
    Continuous (valueJet Y) :=
  (WithLp.prod_continuous_toLp 2 ℝ (Amb n)).comp
    (hY.continuous.prodMk ((contDiff_gradS hY).continuous))

def graph (n : ℕ) : Submodule ℝ (Lp (ValueJet n) 2 (round n)) :=
  (Submodule.span ℝ (Set.range (fun U : {Y : Amb n → ℝ // ContDiff ℝ ∞ Y} =>
    (memLp_roundSupport (round_support n)
      (valueJet_cont U.property)).toLp (valueJet U.val)))).topologicalClosure

end YauGap.Components

end
end

/- Original independently audited shadow block: GapChallenge.Core.Components.Dense -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Components
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open YauGap.Moving
abbrev JetLp (n : ℕ) := Lp (ValueJet n) 2 (round n)

end YauGap.Components

end
end

/- Original independently audited shadow block: GapChallenge.Core.Transport.Increment -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transport
open scoped ENNReal
open YauGap.Comparison YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  {c C T D t l r : ℝ} {Z : ℝ → Amb n → ℝ}
  (S : CommonPhysicalSources hn p h s ι)


def massConstant (C : ℝ) := 24*C*Real.exp 1935000*(100/49)
def spatialMass (C s r : ℝ) := massConstant C*s*r^gainExponent

end YauGap.Transport

end
end

/- Original independently audited shadow block: GapChallenge.Core.Transport.Range -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transport
open scoped ENNReal
open YauGap.Comparison YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  {c C T D t l r : ℝ} {Z : ℝ → Amb n → ℝ}
  (S : CommonPhysicalSources hn p h s ι)

/-- A compact positive interval of levels and the explicit admissible time range. -/
structure Range (c C T : ℝ) : Prop where
  hs : 0 < s
  hc : 0 < c
  hcc : c ≤ C
  hT : 0 < T
  hU : 2*T ≤ S.U
  small : C*Real.exp 1920000*(2^52 : ℝ)*T^48 ≤ 1

variable {S} (B : Range S c C T)


end YauGap.Transport

end
end
