module
public import Gap.Selection.WeightedSmoothGraph
public import Gap.Selection.CenteredGraphSelection
public import Gap.Selection.SelectionTargets
public import Gap.Geometry.HeatTraceComposition
public import Gap.Angular.ClippingQuadratic
public import Gap.Endpoint.GraphDefect
public import Gap.Angular.AngularIntegrals
public import Gap.Geometry.HalfBound
public import Gap.Selection.RoundRellich
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
public import Gap.Angular.ClipRegionStability
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Gap.Core.Smoothing.Cone
public import Gap.Endpoint.ActualObstacleComparison
public import Gap.Geometry.GraphContractions
public import Gap.Angular.QuadraticSeminorm
public import Gap.Selection.PhysicalDefectForm
public import Gap.Angular.MaskDerivative
public import Gap.Angular.MaskResponse
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Gap.Angular.DyadicMarkovTable
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Gap.Moving.RoundChain
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Order.LiminfLimsup
public import Gap.Geometry.RoundGreen
public import Gap.Angular.TensorBochner
public import Gap.Geometry.TensorRoughLaplacian
public import Gap.Angular.CorrectedChargePairings
public import Gap.Geometry.TensorRoughMetric
public import Gap.Core.Entropy.Positive
public import Gap.Endpoint.ActualRoundHeatMaps


/- Original independently audited shadow block: GapChallenge.Selection.SmoothEndpointSelection -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Hodge YauGap.Moving YauGap.Limit

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}


/-- Common-scale responses for an arbitrary sequence of normalized physical
inputs. All masses and centers use the single global probability of each input. -/
structure CommonTestResponses (input : ℕ → Input) (C : ℝ) where
  s : ℕ → ℝ
  y : ∀ i, Amb (input i).dim → ℝ
  a : ∀ i, Amb (input i).dim → ℝ
  b : ∀ i, Amb (input i).dim → ℝ
  c₂ : ∀ i, Amb (input i).dim → ℝ
  scale_pos : ∀ i, 0 < s i
  smooth : ∀ i,
    ContDiff ℝ ∞ (y i) ∧ ContDiff ℝ ∞ (a i) ∧ ContDiff ℝ ∞ (b i) ∧ ContDiff ℝ ∞ (c₂ i)
  centered : ∀ i,
    (∫ x, y i x ∂weighted (input i).ρ) = 0 ∧ (∫ x, a i x ∂weighted (input i).ρ) = 0 ∧
    (∫ x, b i x ∂weighted (input i).ρ) = 0 ∧ (∫ x, c₂ i x ∂weighted (input i).ρ) = 0
  chain : ∀ i x, ‖x‖ = Real.sqrt (input i).dim →
    Xop (s i) (input i).ρ (y i) x = a i x ∧ Xop (s i) (input i).ρ (a i) x = b i x ∧
    Xop (s i) (input i).ρ (b i) x = c₂ i x
  unit_mass : ∀ i, massSq (weighted (input i).ρ) (a i) = 1
  difference : Tendsto (fun i => massSq (weighted (input i).ρ) (a i-b i) +
    energy (weighted (input i).ρ) (input i).A (a i-b i)) atTop (𝓝 0)
  defects : Tendsto (fun i =>
    defectFormValue (weighted (input i).ρ) (input i).A (y i) +
    defectFormValue (weighted (input i).ρ) (input i).A (a i) +
    defectFormValue (weighted (input i).ρ) (input i).A (b i) +
    defectFormValue (weighted (input i).ρ) (input i).A (c₂ i)) atTop (𝓝 0)
  mass_bound : ∀ i,
    massSq (weighted (input i).ρ) (y i) + massSq (weighted (input i).ρ) (a i) +
    massSq (weighted (input i).ρ) (b i) + massSq (weighted (input i).ρ) (c₂ i) ≤ C

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Angular.ActualClippedEnergy -/
section
open MeasureTheory Set InnerProductSpace
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace YauGap.Geometry

open YauGap.Selection

variable {n : ℕ}


noncomputable def clipRegionBudget (n : ℕ) (ρ : Amb n → ℝ) (A : Amb n → End n) (s : ℝ)
    (a h : Amb n → ℝ) : ℝ :=
  (∫ x in {x | |a x| ≤ h x}, ⟪A x (gradient a x),gradient a x⟫ ∂weighted ρ)
    + s * ∫ x in {x | |a x| ≤ h x}, ‖gradS a x‖^2 ∂round n

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Angular.SobolevClipping -/
section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace ENNReal

@[expose] public section

namespace YauGap.Geometry

open YauGap.Selection YauGap.Moving

variable {n : ℕ}

noncomputable def sobolevFormNorm (n : ℕ) (ρ : Amb n → ℝ) (A : Amb n → End n) (s : ℝ)
    (h : Amb n → ℝ) (dh : Amb n → Amb n) : ℝ :=
  Real.sqrt (massSq (weighted ρ) h + (∫ x, ⟪A x (dh x),dh x⟫ ∂weighted ρ) +
    s * (∫ x, ‖dh x‖^2 ∂round n))

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Angular.ActualClippingMajorant -/
section
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace ENNReal Topology

@[expose] public section

namespace YauGap.Selection

open YauGap.Moving YauGap.Geometry YauGap.Endpoint

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Actual absolute value in the common density-weighted scalar (L²). -/
noncomputable def absoluteWeighted (f : Lp ℝ 2 (weighted ρ)) : Lp ℝ 2 (weighted ρ) :=
  ((Lp.memLp f).norm).toLp (fun x ↦ ‖f x‖)

/-- Graph realization of the paper's positive majorant. -/
noncomputable def actualAmplitudeMajorant (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) (a b c : RoundDomain n) : RoundDomain n :=
  let V := weightedH2Value p
  let R := weightedGraphShift hn p h.1.continuous hs
  let P := weightedPhysicalResolvent hn p h.1.continuous hs
  letI := h.2.2.1.1
  let a₀ := absoluteWeighted (V a)
  let b₀ := absoluteWeighted (V b)
  let c₀ := absoluteWeighted (V c)
  R.symm (Lp.const 2 (weighted ρ) 1 + (a₀ + (2 : ℝ) • b₀ + c₀) + P a₀ + P (P a₀))

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Angular.ClippingGraphNorm -/
section
open Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

@[expose] public section

namespace YauGap.Selection

open YauGap.Moving YauGap.Geometry YauGap.Endpoint

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

noncomputable def graphClipForm (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) (s : ℝ) :
    RoundDomain n →L[ℝ] RoundDomain n →L[ℝ] ℝ :=
  let G : RoundDomain n →L[ℝ] Lp (Amb n) 2 (round n) := roundH2Gradient
  pullInner (weightedH2Value p) (weightedH2Value p) +
  pullInner (weightedH2L p A h.2.1.continuous) (weightedH2Value p) +
  s • pullInner G G

noncomputable def graphClipNorm (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) (s : ℝ)
    (u : RoundDomain n) : ℝ :=
  Real.sqrt (graphClipForm p h s u u)

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Angular.MaskSmooth -/
section
open Filter
open scoped Topology ContDiff

@[expose] public section

namespace YauGap

theorem cutoffMultiplier_vanishes_near_zero {χ : ℝ → ℝ}
    (hsupp : ∀ x, 2 < |x| → χ x = 0) {j : ℕ} (hj : 0 < j) (l : ℤ) :
    ∀ᶠ a : ℝ in 𝓝 0, a ≠ 0 → cutoffMultiplier χ j l a = 0 := by
  let r := (2 : ℝ)^((l : ℝ)-2*(j : ℝ))
  have hr : 0 < r := by unfold r; positivity
  have hv : ∀ᶠ a : ℝ in 𝓝 0, |a| < r := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with a ha
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using ha
  filter_upwards [hv] with a ha hne
  have hlog : Real.logb 2 |a| < (l : ℝ)-2*(j : ℝ) :=
    (Real.logb_lt_iff_lt_rpow (by norm_num) (abs_pos.mpr hne)).mpr ha
  have hpos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hcut : 2 < -((Real.logb 2 |a| - (l : ℝ)) / (j : ℝ)) := by
    rw [← neg_div,lt_div_iff₀ hpos]
    linarith only [hlog]
  exact hsupp _ (hcut.trans_le (neg_le_abs _))

theorem amplitudeMask_smooth {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsupp : ∀ x, 2 < |x| → χ x = 0) {j : ℕ} (hj : 0 < j) (l : ℤ) :
    ContDiff ℝ ∞ (amplitudeMask χ j l) := by
  rw [contDiff_iff_contDiffAt]
  intro a
  by_cases ha : a = 0
  · subst a
    have heq : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 0] amplitudeMask χ j l := by
      filter_upwards [cutoffMultiplier_vanishes_near_zero hsupp hj l] with a hA
      by_cases hza : a = 0
      · simp [hza,amplitudeMask]
      · rw [amplitudeMask_eq_mul,hA hza,mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq heq.symm
  · have hLog : ContDiffAt ℝ ∞ (fun a : ℝ ↦ (Real.logb 2 |a| - (l : ℝ)) / (j : ℝ)) a := by
      simp only [Real.logb,Real.log_abs]
      exact ((((Real.contDiffAt_log).mpr ha).div_const _).sub contDiffAt_const).div_const _
    have hSmooth := contDiffAt_id.mul (hχ.contDiffAt.comp a hLog)
    have hE : amplitudeMask χ j l = fun x ↦ x * (χ ∘ fun y ↦
        (Real.logb 2 |y| - (l : ℝ))/(j : ℝ)) x := funext (amplitudeMask_eq_mul χ j l)
    rw [hE]
    exact hSmooth

end YauGap

end
end

/- Original independently audited shadow block: GapChallenge.Angular.ActualMaskResponse -/
section
open MeasureTheory Filter
open scoped ENNReal ContDiff

@[expose] public section

namespace YauGap.Selection

open YauGap.Geometry YauGap.Endpoint YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

noncomputable def graphPhysicalP (hn : 0 < n) (p : RoundDensityBounds ρ)
    (hρ : Continuous ρ) {s : ℝ} (hs : 0 < s) : RoundDomain n →L[ℝ] RoundDomain n :=
  (weightedGraphShift hn p hρ hs).symm.toContinuousLinearMap.comp (weightedH2Value p)

noncomputable def amplitudeMaskGraph {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsupp : ∀ x, 2 < |x| → χ x = 0) {j : ℕ} (hj : 0 < j) (l : ℤ)
    {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) : RoundDomain n :=
  smoothRoundH2 (round n) (round_support n) (fun x ↦ amplitudeMask χ j l (a x))
    ((amplitudeMask_smooth hχ hsupp hj l).comp ha)

noncomputable def actualAmplitudeResponse (hn : 0 < n) (p : RoundDensityBounds ρ)
    (hρ : Continuous ρ) {s : ℝ} (hs : 0 < s) (Z : RoundDomain n) (l : ℤ) : RoundDomain n :=
  maskResponse (graphPhysicalP hn p hρ hs).toLinearMap Z l

noncomputable def actualAmplitudePredecessor (hn : 0 < n) (p : RoundDensityBounds ρ)
    (hρ : Continuous ρ) {s : ℝ} (hs : 0 < s) (Z : RoundDomain n) (l : ℤ) : RoundDomain n :=
  maskPredecessor (graphPhysicalP hn p hρ hs).toLinearMap Z l

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Angular.MaskCutoff -/
section
open Set Filter
open scoped ContDiff Topology

@[expose] public section

namespace YauGap

/-- A single smooth cutoff for every dimension and every dyadic width. -/
noncomputable def dyadicAmplitudeCutoff (x : ℝ) : ℝ :=
  Real.smoothTransition ((4-x^2)/3)

theorem dyadicAmplitudeCutoff_smooth : ContDiff ℝ ∞ dyadicAmplitudeCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

theorem dyadicAmplitudeCutoff_zero {x : ℝ} (h : 2 < |x|) : dyadicAmplitudeCutoff x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hSq := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) h.le 2
  rw [sq_abs] at hSq
  linarith only [hSq]

end YauGap

end
end

/- Original independently audited shadow block: GapChallenge.Angular.MaskPredecessorBudget -/
section
open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public section

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- An actual graph representative of the second response (Xq). -/
noncomputable def actualAmplitudeSecondResponse (hn : 0 < n) (p : RoundDensityBounds ρ)
    (hρ : Continuous ρ) {s : ℝ} (hs : 0 < s) (z : RoundDomain n) (l : ℤ) : RoundDomain n :=
  let P := graphPhysicalP hn p hρ hs
  (8/amplitudeScale l) • (P z - (2 : ℝ) • P (P z) + P (P (P z)))

/-- The six physical terms in the hypothesis of the single-weight proposition. -/
noncomputable def amplitudePredecessorBudget (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (s : ℝ) (y q xq : RoundDomain n) : ℝ :=
  ‖weightedH2Value p q‖^2 + ‖weightedH2Value p xq‖^2 +
    physicalGraphEnergy p h q + physicalGraphEnergy p h xq + physicalGraphEnergy p h y +
    s*‖roundH2Gradient y‖^2

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Angular.LocalCurlSource -/
section
open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ}

private theorem clm_add_app {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S T : E →L[ℝ] F) (x : E) :
    (S+T) x = S x+T x := rfl

private theorem clm_smul_app {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a : ℝ) (T : E →L[ℝ] F) (x : E) :
    (a • T) x = a • T x := rfl

/-- Curl with the order of slots in the paper. -/
noncomputable def roundTensorCurl (T : Amb n → End n) (x u v w : Amb n) : ℝ :=
  ⟪v,covDTensor T x u w⟫_ℝ-⟪u,covDTensor T x v w⟫_ℝ

noncomputable def wedgeTensor (d : Amb n) (T : End n) (u v w : Amb n) : ℝ :=
  ⟪d,u⟫_ℝ*⟪v,T w⟫_ℝ-⟪d,v⟫_ℝ*⟪u,T w⟫_ℝ

theorem roundTensorCurl_add {T V : Amb n → End n} (hT : ContDiff ℝ ∞ T) (hV : ContDiff ℝ ∞ V)
    (x u v w : Amb n) :
    roundTensorCurl (T+V) x u v w = roundTensorCurl T x u v w + roundTensorCurl V x u v w := by
  unfold roundTensorCurl
  simp only [covDTensor_add_field hT hV,clm_add_app,inner_add_right]
  ring

theorem roundTensorCurl_const_smul (s : ℝ) (T : Amb n → End n) (x u v w : Amb n) :
    roundTensorCurl (s • T) x u v w = s*roundTensorCurl T x u v w := by
  unfold roundTensorCurl
  simp only [covDTensor_smul_field,clm_smul_app,real_inner_smul_right,mul_sub]

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Angular.SampledCurlSource -/
section
open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}


theorem normalChargeTensor_smooth (h : SmoothPair ρ A) {q : Amb n → ℝ}
    (hq : ContDiff ℝ ∞ q) : ContDiff ℝ ∞ (normalChargeTensor ρ A q) :=
  (h.1.mul hq).smul (contDiff_proj.sub h.2.1)

theorem normalChargeTensor_tangent (hn : 0 < n) (h : SmoothPair ρ A) (q : Amb n → ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    normalChargeTensor ρ A q x x = 0 ∧ ∀ v, ⟪normalChargeTensor ρ A q x v,x⟫_ℝ = 0 := by
  have hA := (h.2.2.2 x hx).2.1
  constructor
  · change (ρ x*q x) • (proj x x-A x x) = 0
    rw [proj_position_zero hn hx,hA.1,sub_self,smul_zero]
  · intro v
    change ⟪(ρ x*q x) • (proj x v-A x v),x⟫_ℝ = 0
    rw [real_inner_smul_left,inner_sub_left,proj_tangent hn hx,hA.2.1 v x,hA.1,inner_zero_right,
      sub_self,mul_zero]

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Core.Poisson.Bound -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Metric Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Poisson
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Hodge YauGap.Limit
open YauGap.Moving YauGap.Endpoint YauGap.Entropy
variable {n : ℕ}

theorem floor_of_positive (k : Amb n → Amb n → ℝ)
    (hc : Continuous (Function.uncurry k)) (hp : ∀ x ∈ shell n, ∀ y ∈ shell n, 0 < k x y) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ shell n, ∀ y ∈ shell n, a ≤ k x y := by
  have hs : (shell n).Nonempty := (round_support n).exists
  obtain ⟨z,hz,hz'⟩ := ((compact_shell n).prod (compact_shell n)).exists_isMinOn
    (hs.prod hs) hc.continuousOn
  exact ⟨k z.1 z.2,hp z.1 hz.1 z.2 hz.2,fun x hx y hy =>
    hz' (show (x,y) ∈ shell n ×ˢ shell n from ⟨hx,hy⟩)⟩

theorem heat_floor (hn : 0 < n) : ∃ a : ℝ, 0 < a ∧
    ∀ x ∈ shell n, ∀ y ∈ shell n, a ≤ kernel n 1 x y :=
  floor_of_positive (kernel n 1) (kernel_smooth hn zero_lt_one).continuous
    (fun x hx y hy => (actual_heat_kernel hn).2.1 1 zero_lt_one x y hx hy |>.1)

theorem heat_centered {a C : ℝ} (hn : 0 < n)
    {f : Amb n → ℝ} (hf : Continuous f) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hK : ∀ y ∈ shell n, a ≤ kernel n 1 x y)
    (hC : ∀ y ∈ shell n, |f y - ∫ z, f z ∂round n| ≤ C) :
    |heatApply (kernel n) 1 f x - ∫ z, f z ∂round n| ≤ (1-a)*C := by
  let m := ∫ z, f z ∂round n
  let K := kernel n 1 x
  have hk : Continuous K := (kernel_slice hn zero_lt_one x).continuous
  have hs := isotropic_round_stress hn
  have hm : ∫ y, K y ∂round n = 1 := kernel_mass hn zero_lt_one hx
  have hi : (∫ y, (K y-a)*(f y-m) ∂round n) =
      heatApply (kernel n) 1 f x - m := by
    have hc : Integrable (fun y => K y-a) (round n) := hs.integrable (hk.sub continuous_const)
    have hc1 : Integrable (fun y => (K y-a)*f y) (round n) :=
      hs.integrable ((hk.sub continuous_const).mul hf)
    have hc2 : Integrable (fun y => K y*f y) (round n) := hs.integrable (hk.mul hf)
    simp only [mul_sub]
    rw [integral_sub hc1 (hc.mul_const m),integral_mul_const,
      integral_sub (hs.integrable hk) (integrable_const a),hm]
    simp only [sub_mul]
    rw [integral_sub hc2 ((hs.integrable hf).const_mul a),integral_const_mul,
      integral_const,probReal_univ,one_smul]
    rw [heatApply,ite_eq_right one_ne_zero]
    unfold m K
    ring
  change |heatApply (kernel n) 1 f x - m| ≤ _
  rw [← hi,← Real.norm_eq_abs]
  have hj : ∀ᵐ y ∂round n, ‖(K y-a)*(f y-m)‖ ≤ (K y-a)*C := by
    filter_upwards [round_support n] with y hy
    have hpos : 0 ≤ K y - a := sub_nonneg.mpr (hK y hy)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left (hC y hy) hpos
  apply (norm_integral_le_of_norm_le (hs.integrable
    ((hk.sub continuous_const).mul continuous_const)) hj).trans
  change (∫ y, (K y-a)*C ∂round n) ≤ _
  rw [integral_mul_const,integral_sub (hs.integrable hk) (integrable_const a),hm,
    integral_const,probReal_univ,one_smul]

theorem heat_laplace_error (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {C : ℝ}
    (hC : ∀ z ∈ shell n, |lapS f z| ≤ C) :
    |heatApply (kernel n) 1 f x - f x| ≤ C := by
  rw [← round_heat_primitive_lapS hn zero_le_one hf hx,roundHeatPrimitive,← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans
  · simp
  · intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    rw [Real.norm_eq_abs]
    exact Recovery.round_heatKernel_apply_abs_le (actual_heat_kernel hn)
      (Geometry.contDiff_lapS hf).continuous C hC ht.1.le hx

end YauGap.Poisson

end
end
