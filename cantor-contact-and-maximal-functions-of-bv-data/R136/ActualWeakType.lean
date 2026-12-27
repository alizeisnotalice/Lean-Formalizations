module

public import Mathlib
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! ## R136.Basic -/

@[expose] public section

/-!
# R136: Cantor Contact and Maximal Functions of BV Data — Basic Definitions

Defines:
* `ballAvg g z s`: integral average of `g` over `Metric.ball z s`.
* `apertureAvg α g s x`: aperture maximal average `sup_{|z - x| ≤ α s} ⨍_{B(z, s)} g`.
* `apertureMax α u x`: aperture maximal operator `M_α u (x) = sup_{s > 0} A_s |u| (x)`.
* `sphericalCap α e` and `capFraction α e`: the spherical cap fraction `p_α`.

Proves:
* `sphericalCap_eq_ball_of_ge_one` and `capFraction_eq_one_of_ge_one`: for `α ≥ 1`, `p_α = 1`.
* `capFraction_lt_one_of_lt_one`: for `d ≥ 1`, `‖e‖ = 1`, `0 < α < 1`, `p_α < 1`.
-/

noncomputable section

open MeasureTheory Metric Set Real

namespace R136

variable {d : ℕ}

/-- Integral average of a function `g : EuclideanSpace ℝ (Fin d) → ℝ` over the open ball
`B(z, s)` with respect to Lebesgue measure. -/
def ballAvg (g : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  (∫ y in ball z s, g y ∂volume) / (volume (ball z s)).toReal

/-- Aperture maximal average at scale `s` and aperture `α`:
`A_s g (x) = sup { ⨍_{B(z, s)} g | ‖z - x‖ ≤ α * s }`. -/
def apertureAvg (α : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup { ballAvg g z s | (z : EuclideanSpace ℝ (Fin d)) (_ : ‖z - x‖ ≤ α * s) }

/-- Aperture ball maximal function `M_α u (x) = sup_{s > 0} A_s |u| (x)`. -/
def apertureMax (α : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup { apertureAvg α (fun y => |u y|) s x | (s : ℝ) (_ : 0 < s) }

/-- The spherical cap `B(0, 1) ∩ {z | ⟪z, e⟫ > -α}`. -/
def sphericalCap (α : ℝ) (e : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  ball 0 1 ∩ { z | @inner ℝ _ _ z e > -α }

/-- The spherical cap volume fraction `p_α = |B(0, 1) ∩ {z | ⟪z, e⟫ > -α}| / |B(0, 1)|`. -/
def capFraction (α : ℝ) (e : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (volume (sphericalCap α e)).toReal / (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

/-! ### Basic properties of `ballAvg` -/

lemma ballAvg_const (c : ℝ) (z : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 < s) :
    ballAvg (fun _ => c) z s = c := by
  unfold ballAvg
  have hpos : 0 < (volume (ball z s)).toReal := by
    refine ENNReal.toReal_pos ?_ ?_
    · exact (measure_ball_pos volume z hs).ne'
    · exact measure_ball_lt_top.ne
  rw [setIntegral_const, smul_eq_mul, Measure.real_def]
  field_simp [hpos.ne']

lemma ballAvg_mono {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (h₁ : IntegrableOn g₁ (ball z s) volume)
    (h₂ : IntegrableOn g₂ (ball z s) volume)
    (h : ∀ y ∈ ball z s, g₁ y ≤ g₂ y) :
    ballAvg g₁ z s ≤ ballAvg g₂ z s := by
  unfold ballAvg
  refine div_le_div_of_nonneg_right ?_ ENNReal.toReal_nonneg
  exact setIntegral_mono_on h₁ h₂ measurableSet_ball h

lemma ballAvg_sub_abs_le {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (h₁ : IntegrableOn g₁ (ball z s) volume)
    (h₂ : IntegrableOn g₂ (ball z s) volume) :
    |ballAvg g₁ z s - ballAvg g₂ z s| ≤
      (∫ y in ball z s, |g₁ y - g₂ y| ∂volume) / (volume (ball z s)).toReal := by
  unfold ballAvg
  rw [← sub_div, abs_div, abs_of_nonneg ENNReal.toReal_nonneg]
  refine div_le_div_of_nonneg_right ?_ ENNReal.toReal_nonneg
  rw [← integral_sub h₁ h₂]
  simpa only [Real.norm_eq_abs] using
    norm_integral_le_integral_norm (μ := volume.restrict (ball z s)) (fun y => g₁ y - g₂ y)

/-! ### Properties of `sphericalCap` and `capFraction` -/

lemma sphericalCap_subset_ball (α : ℝ) (e : EuclideanSpace ℝ (Fin d)) :
    sphericalCap α e ⊆ ball 0 1 :=
  inter_subset_left

lemma measurableSet_sphericalCap (α : ℝ) (e : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (sphericalCap α e) := by
  refine measurableSet_ball.inter ?_
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) => @inner ℝ _ _ z e) :=
    continuous_id.inner continuous_const
  exact (isOpen_Ioi.preimage hcont).measurableSet

lemma sphericalCap_eq_ball_of_ge_one {α : ℝ} (hα : 1 ≤ α)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ ≤ 1) :
    sphericalCap α e = ball 0 1 := by
  ext z
  constructor
  · exact fun hz => hz.1
  · intro hz
    refine ⟨hz, ?_⟩
    have hz_lt : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
    have hcs : |@inner ℝ _ _ z e| ≤ ‖z‖ * ‖e‖ := abs_real_inner_le_norm z e
    have hmul : ‖z‖ * ‖e‖ ≤ ‖z‖ := mul_le_of_le_one_right (norm_nonneg z) he
    have hgt : -@inner ℝ _ _ z e ≤ |@inner ℝ _ _ z e| := neg_le_abs _
    change -α < @inner ℝ _ _ z e
    linarith

/-- For `α ≥ 1` and `‖e‖ ≤ 1`, the spherical cap fraction is `1`. -/
theorem capFraction_eq_one_of_ge_one {α : ℝ} (hα : 1 ≤ α)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ ≤ 1) :
    capFraction α e = 1 := by
  unfold capFraction
  rw [sphericalCap_eq_ball_of_ge_one hα he]
  have hpos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  exact div_self hpos.ne'

lemma capFraction_nonneg (α : ℝ) (e : EuclideanSpace ℝ (Fin d)) :
    0 ≤ capFraction α e := by
  unfold capFraction
  exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

lemma capFraction_le_one (α : ℝ) (e : EuclideanSpace ℝ (Fin d)) :
    capFraction α e ≤ 1 := by
  unfold capFraction
  refine div_le_one_of_le₀ ?_ ENNReal.toReal_nonneg
  exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (sphericalCap_subset_ball α e))

/-- For `0 < α < 1` and a unit vector `e`, the spherical cap fraction is strictly less than `1`.
Witnessed by the nonempty open ball `B(-((1 + α)/2) • e, (1 - α)/4)` inside `B(0, 1) \ sphericalCap α e`. -/
theorem capFraction_lt_one_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) :
    capFraction α e < 1 := by
  unfold capFraction
  set c : EuclideanSpace ℝ (Fin d) := (-(1 + α) / 2) • e
  set r : ℝ := (1 - α) / 4
  have hr : 0 < r := by
    simp only [r]
    linarith
  have hsub_ball : ball c r ⊆ ball 0 1 := by
    intro z hz
    rw [mem_ball_zero_iff]
    rw [mem_ball, dist_eq_norm] at hz
    have hc_norm : ‖c‖ = (1 + α) / 2 := by
      simp only [c, norm_smul, he, mul_one, Real.norm_eq_abs]
      rw [abs_of_neg (by linarith)]
      ring
    have htri : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - c) c
    have hr_val : r = (1 - α) / 4 := rfl
    linarith
  have hdisj : Disjoint (ball c r) (sphericalCap α e) := by
    refine disjoint_left.mpr ?_
    intro z hz hcap
    rw [mem_ball, dist_eq_norm] at hz
    have hinner_eq : @inner ℝ _ _ z e = @inner ℝ _ _ (z - c) e + @inner ℝ _ _ c e := by
      rw [← inner_add_left, sub_add_cancel]
    have hinner_c : @inner ℝ _ _ c e = -(1 + α) / 2 := by
      simp only [c, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
      ring
    have hinner_zc : @inner ℝ _ _ (z - c) e ≤ r := by
      calc @inner ℝ _ _ (z - c) e
          ≤ |@inner ℝ _ _ (z - c) e| := le_abs_self _
        _ ≤ ‖z - c‖ * ‖e‖ := abs_real_inner_le_norm _ _
        _ = ‖z - c‖ := by rw [he, mul_one]
        _ ≤ r := hz.le
    have hgt : @inner ℝ _ _ z e > -α := hcap.2
    have hr_val : r = (1 - α) / 4 := rfl
    linarith
  have hle_sum :
      volume (sphericalCap α e) + volume (ball c r) ≤ volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    calc volume (sphericalCap α e) + volume (ball c r)
        = volume (sphericalCap α e ∪ ball c r) := by
            rw [measure_union hdisj.symm measurableSet_ball]
      _ ≤ volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
            measure_mono (union_subset (sphericalCap_subset_ball α e) hsub_ball)
  have hball_pos : 0 < (volume (ball c r)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne
  have hsum_real :
      (volume (sphericalCap α e)).toReal + (volume (ball c r)).toReal ≤
        (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
    rw [← ENNReal.toReal_add (ne_top_of_le_ne_top measure_ball_lt_top.ne
          (measure_mono (sphericalCap_subset_ball α e))) measure_ball_lt_top.ne]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne hle_sum
  have hunit_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  rw [div_lt_one hunit_pos]
  linarith

end R136

end
end

/-! ## R136.ActualBV -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

abbrev BVSpace (d:ℕ):=EuclideanSpace ℝ (Fin d)

/-- A concrete polar representation of the distributional gradient in an open
set. The measure is an actual finite Borel measure, the vector field has unit
Euclidean norm almost everywhere for that measure, and the distributional
identity is tested against every compactly supported smooth scalar function
in every fixed direction. No calculus or structure theorem is a field. -/
structure PolarGradient {d:ℕ} (D:Set (BVSpace d)) (u:BVSpace d→ℝ) where
  mass : Measure (BVSpace d)
  finite : mass univ<⊤
  supported : mass Dᶜ=0
  polar : BVSpace d→BVSpace d
  polar_measurable : Measurable polar
  polar_unit : ∀ᵐ x ∂mass,‖polar x‖=1
  ibp : ∀ (φ:BVSpace d→ℝ),ContDiff ℝ ((⊤ : ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→tsupport φ⊆D→
    ∀ v:BVSpace d,
      -(∫ x,u x*(fderiv ℝ φ x v) ∂volume)=∫ x,φ x*@inner ℝ _ _ (polar x) v ∂mass

def ActualBVOn {d:ℕ} (D:Set (BVSpace d)) (u:BVSpace d→ℝ):Prop:=
  LocallyIntegrableOn u D volume ∧ Nonempty (PolarGradient D u)

def ActualBV {d:ℕ} (u:BVSpace d→ℝ):Prop:=
  Integrable u volume ∧ Nonempty (PolarGradient univ u)

lemma polarGradient_integrable {d:ℕ} {D:Set (BVSpace d)} {u:BVSpace d→ℝ}
    (G:PolarGradient D u):Integrable G.polar G.mass := by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  apply (integrable_const (1:ℝ)).mono'
    G.polar_measurable.aestronglyMeasurable
  filter_upwards [G.polar_unit] with x hx
  rw [hx]

lemma polarGradient_mul_test_integrable {d:ℕ} {D:Set (BVSpace d)} {u:BVSpace d→ℝ}
    (G:PolarGradient D u) (φ:BVSpace d→ℝ) (hφ:Continuous φ) (hK:HasCompactSupport φ):
    Integrable (fun x=>φ x • G.polar x) G.mass := by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hφ
  apply (integrable_const B).mono' (hφ.measurable.aestronglyMeasurable.smul G.polar_measurable.aestronglyMeasurable)
  filter_upwards [G.polar_unit] with x hx
  simpa [norm_smul,hx] using hB x

def pullPolar {d:ℕ} {D:Set (BVSpace d)} {u:BVSpace d→ℝ} (G:PolarGradient D u)
    (ν:Measure (BVSpace d)) (x:BVSpace d):BVSpace d:=
  (G.mass.rnDeriv ν x).toReal • G.polar x

lemma pullPolar_norm {d:ℕ} {D:Set (BVSpace d)} {u:BVSpace d→ℝ}
    (G:PolarGradient D u) (ν:Measure (BVSpace d)) [IsFiniteMeasure ν] (ha:G.mass≪ν):
    ∀ᵐ x ∂ν,‖pullPolar G ν x‖=(G.mass.rnDeriv ν x).toReal := by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI : G.mass.HaveLebesgueDecomposition ν := Measure.haveLebesgueDecomposition_of_finiteMeasure
  have H:=G.polar_unit
  rw [← Measure.withDensity_rnDeriv_eq G.mass ν ha,
    ae_withDensity_iff (Measure.measurable_rnDeriv _ _)] at H
  filter_upwards [H] with x hx
  unfold pullPolar
  rw [norm_smul,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  by_cases h:G.mass.rnDeriv ν x=0
  · simp [h]
  · rw [hx h,mul_one]

lemma pullPolar_integrable {d:ℕ} {D:Set (BVSpace d)} {u:BVSpace d→ℝ}
    (G:PolarGradient D u) (ν:Measure (BVSpace d)) [IsFiniteMeasure ν] (ha:G.mass≪ν):
    Integrable (pullPolar G ν) ν := by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI : G.mass.HaveLebesgueDecomposition ν := Measure.haveLebesgueDecomposition_of_finiteMeasure
  exact (integrable_rnDeriv_smul_iff ha).mpr (polarGradient_integrable G)

lemma pullPolar_test_identity {d:ℕ} {D:Set (BVSpace d)} {u:BVSpace d→ℝ}
    (G:PolarGradient D u) (ν:Measure (BVSpace d)) [IsFiniteMeasure ν] (ha:G.mass≪ν)
    (φ:BVSpace d→ℝ):
    (∫ x,φ x • pullPolar G ν x ∂ν)=(∫ x,φ x • G.polar x ∂G.mass) := by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI : G.mass.HaveLebesgueDecomposition ν := Measure.haveLebesgueDecomposition_of_finiteMeasure
  rw [show (fun x=>φ x • pullPolar G ν x)=(fun x=>(G.mass.rnDeriv ν x).toReal • (φ x • G.polar x)) by
    funext x;unfold pullPolar;rw [smul_smul,smul_smul,mul_comm],integral_rnDeriv_smul ha]

lemma polarGradient_test_eq {d:ℕ} {u:BVSpace d→ℝ}
    (G H:PolarGradient univ u) (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤ : ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ):
    (∫ x,φ x • G.polar x ∂G.mass)=(∫ x,φ x • H.polar x ∂H.mass) := by
  apply ext_inner_left ℝ
  intro v
  rw [←integral_inner (polarGradient_mul_test_integrable G φ hφ.continuous hK) v,
    ←integral_inner (polarGradient_mul_test_integrable H φ hφ.continuous hK) v]
  change (∫ x,@inner ℝ _ _ v (φ x • G.polar x) ∂G.mass)=(∫ x,@inner ℝ _ _ v (φ x • H.polar x) ∂H.mass)
  have hh := (G.ibp φ hφ hK (subset_univ _) v).symm.trans (H.ibp φ hφ hK (subset_univ _) v)
  convert hh using 1 <;> apply integral_congr_ae <;> apply Eventually.of_forall <;> intro x
  · change @inner ℝ _ _ v (φ x • G.polar x)=φ x*@inner ℝ _ _ (G.polar x) v
    rw [real_inner_smul_right,real_inner_comm v]
  · change @inner ℝ _ _ v (φ x • H.polar x)=φ x*@inner ℝ _ _ (H.polar x) v
    rw [real_inner_smul_right,real_inner_comm v]

/-- The polar definition really determines a unique variation measure:
a common finite reference measure yields equal Radon-Nikodym vector densities
by the actual test-function uniqueness theorem. -/
theorem polarGradient_mass_unique {d:ℕ} {u:BVSpace d→ℝ}
    (G H:PolarGradient univ u):G.mass=H.mass := by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI:IsFiniteMeasure H.mass:=⟨H.finite⟩
  let ν:=G.mass+H.mass
  have hG:G.mass≪ν:=Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hH:H.mass≪ν:=Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  haveI:IsFiniteMeasure ν :=by unfold ν;infer_instance
  letI : G.mass.HaveLebesgueDecomposition ν := Measure.haveLebesgueDecomposition_of_finiteMeasure
  letI : H.mass.HaveLebesgueDecomposition ν := Measure.haveLebesgueDecomposition_of_finiteMeasure
  have ht:pullPolar G ν=ᵐ[ν]pullPolar H ν:=by
    apply ae_eq_of_integral_contDiff_smul_eq (pullPolar_integrable G ν hG).locallyIntegrable
      (pullPolar_integrable H ν hH).locallyIntegrable
    intro φ hφ hK
    rw [pullPolar_test_identity G ν hG φ,pullPolar_test_identity H ν hH φ]
    exact polarGradient_test_eq G H φ hφ hK
  have hrn:G.mass.rnDeriv ν=ᵐ[ν]H.mass.rnDeriv ν:=by
    filter_upwards [ht,pullPolar_norm G ν hG,pullPolar_norm H ν hH,
      Measure.rnDeriv_lt_top G.mass ν,Measure.rnDeriv_lt_top H.mass ν] with x hx h1 h2 hgt hht
    apply (ENNReal.toReal_eq_toReal_iff' hgt.ne hht.ne).mp
    rw [←h1,←h2,hx]
  rw [←Measure.withDensity_rnDeriv_eq G.mass ν hG,←Measure.withDensity_rnDeriv_eq H.mass ν hH,
    withDensity_congr_ae hrn]

end
end R136

end

/-! ## R136.BVZeroDistribution -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 850000

def zeroDistributionOn {d:ℕ} (D:Set (BVSpace d)) (u:BVSpace d→ℝ):Prop:=
  ∀ (φ:BVSpace d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→tsupport φ⊆D→
    ∀ v:BVSpace d,∫ x,u x*(fderiv ℝ φ x v) ∂volume=0

def shrinkingBump (d n:ℕ):ContDiffBump (0:BVSpace d):=
  ⟨(1:ℝ)/(2*((n:ℝ)+1)),1/((n:ℝ)+1),by positivity, by
    apply div_lt_div_of_pos_left zero_lt_one (by positivity)
    have hn:0≤(n:ℝ):=by positivity
    linarith only [hn]⟩

lemma shrinkingBump_radius_tends (d:ℕ):
    Tendsto (fun n=>(shrinkingBump d n).rOut) atTop (𝓝 0) := by
  exact tendsto_one_div_add_atTop_nhds_zero_nat

lemma shrinkingBump_ratio (d n:ℕ):(shrinkingBump d n).rOut≤2*(shrinkingBump d n).rIn := by
  dsimp[shrinkingBump]
  exact le_of_eq (by field_simp [show (n:ℝ)+1≠0 by positivity] <;> ring)

def mollification {d:ℕ} (f:BVSpace d→ℝ) (n:ℕ):BVSpace d→ℝ:=
  f ⋆[lsmul ℝ ℝ,volume] (shrinkingBump d n).normed volume

lemma mollification_ae_tends {d:ℕ} {f:BVSpace d→ℝ} (hf:LocallyIntegrable f volume):
    ∀ᵐ x ∂volume,Tendsto (fun n=>mollification f n x) atTop (𝓝 (f x)) := by
  have h:=ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ:=shrinkingBump d) (K:=2) (shrinkingBump_radius_tends d)
    (Eventually.of_forall (shrinkingBump_ratio d)) hf
  filter_upwards [h] with x hx
  unfold mollification
  convert hx using 1
  funext n
  rw [← convolution_flip]
  congr 1
  ext a b
  simp [lsmul_apply,mul_comm]

lemma shifted_bump_support {d:ℕ} (φ:ContDiffBump (0:BVSpace d)) (x:BVSpace d):
    tsupport (fun y=>φ.normed volume (x-y))⊆closedBall x φ.rOut := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  change y∈Function.support (fun y=>φ.normed volume (x-y)) at hy
  have h:x-y∈Function.support (φ.normed volume):=hy
  rw [φ.support_normed_eq] at h
  change dist (x-y) 0<φ.rOut at h
  rw [dist_zero_right,←dist_eq_norm,dist_comm] at h
  exact h.le

lemma mollification_fderiv_eq_zero {d:ℕ} {f:BVSpace d→ℝ} (hf:LocallyIntegrable f volume)
    {D:Set (BVSpace d)} (hzero:zeroDistributionOn D f) (n:ℕ) (x:BVSpace d)
    (hsub:closedBall x (shrinkingBump d n).rOut⊆D):
    HasFDerivAt (mollification f n) (0:BVSpace d→L[ℝ]ℝ) x := by
  let φ:=shrinkingBump d n
  let g:=φ.normed volume
  have hgs:HasCompactSupport g:=φ.hasCompactSupport_normed (μ:=volume)
  have hg:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) g:=φ.contDiff_normed (μ:=volume)
  have hg1:ContDiff ℝ 1 g:=hg.of_le (by norm_num)
  have H:=hgs.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf hg1 x
  have hz:((f ⋆[(lsmul ℝ ℝ).precompR (BVSpace d),volume] fderiv ℝ g) x)=0 := by
    ext v
    rw [convolution_precompR_apply (lsmul ℝ ℝ) hf (hgs.fderiv ℝ) (hg1.continuous_fderiv (by norm_num)) x v]
    let ψ:BVSpace d→ℝ:=fun y=>g (x-y)
    have hψ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) ψ:=hg.comp (by fun_prop)
    have hψs:HasCompactSupport ψ:=(isCompact_closedBall x φ.rOut).of_isClosed_subset
      isClosed_closure (shifted_bump_support φ x)
    have hd(y:BVSpace d):fderiv ℝ ψ y v= -(fderiv ℝ g (x-y) v) := by
      have H:=((hg1.differentiable (by norm_num) (x-y)).hasFDerivAt.comp y
        ((hasFDerivAt_const x y).sub (hasFDerivAt_id y)))
      change fderiv ℝ (g ∘ fun z=>x-z) y v=-(fderiv ℝ g (x-y) v)
      rw [H.fderiv]
      simp only [ContinuousLinearMap.comp_apply,_root_.sub_apply,_root_.zero_apply,
        ContinuousLinearMap.id_apply,_root_.neg_apply,zero_sub,map_neg]

    have HI:=hzero ψ hψ hψs ((shifted_bump_support φ x).trans hsub) v
    simp_rw [hd,mul_neg,integral_neg] at HI
    rw [neg_eq_zero] at HI
    simpa [convolution_def,lsmul_apply,smul_eq_mul] using HI
  rw [hz] at H
  exact H

lemma mollification_constant_innerBall {d:ℕ} {f:BVSpace d→ℝ} (hf:LocallyIntegrable f volume)
    (x:BVSpace d) {R:ℝ} (hzero:zeroDistributionOn (ball x R) f) (n:ℕ)
    {y z:BVSpace d} (hy:y∈ball x (R-(shrinkingBump d n).rOut))
    (hz:z∈ball x (R-(shrinkingBump d n).rOut)):
    mollification f n y=mollification f n z := by
  let S:=ball x (R-(shrinkingBump d n).rOut)
  have hD(w:BVSpace d) (hw:w∈S):HasFDerivAt (mollification f n) (0:BVSpace d→L[ℝ]ℝ) w:=by
    apply mollification_fderiv_eq_zero hf hzero
    intro t ht
    change dist t x< R
    have H:=dist_triangle t w x
    change dist t w≤(shrinkingBump d n).rOut at ht
    change dist w x< R-(shrinkingBump d n).rOut at hw
    linarith only [H,ht,hw]
  have hconv:Convex ℝ S:=convex_ball x _
  have H:=hconv.norm_image_sub_le_of_norm_fderiv_le
    (fun w hw=>(hD w hw).differentiableAt)
    (fun w hw=>by rw [(hD w hw).fderiv,norm_zero])
    hy hz
  rw [zero_mul] at H
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm H (norm_nonneg _)))).symm

/-- Actual local constancy criterion for the distributional derivative.
The proof uses compactly supported normalized smooth mollifiers, continuity
and derivative zero on inner balls, and the a.e. approximate identity limit. -/
theorem zeroDistribution_const_ball {d:ℕ} {f:BVSpace d→ℝ} (hf:LocallyIntegrable f volume)
    (x:BVSpace d) {R:ℝ} (hR:0< R) (hzero:zeroDistributionOn (ball x R) f):
    ∃ c:ℝ,f=ᵐ[volume.restrict (ball x R)] fun _=>c := by
  have ha:=mollification_ae_tends hf
  have hA:∀ᵐ y ∂volume.restrict (ball x R),
      Tendsto (fun n=>mollification f n y) atTop (𝓝 (f y)) :=
    ae_restrict_of_ae ha
  have hB:∀ᵐ y ∂volume.restrict (ball x R),y∈ball x R :=
    ae_restrict_mem measurableSet_ball
  have hN:NeBot (ae (volume.restrict (ball x R))):=by
    rw [ae_neBot]
    intro h
    have H:=congrArg (fun μ:Measure (BVSpace d)=>μ univ) h
    simp only [Measure.restrict_apply_univ,Measure.coe_zero,Pi.zero_apply] at H
    exact (measure_ball_pos volume x hR).ne' H
  obtain ⟨y,hy,hyA⟩:=(hB.and hA).exists
  refine ⟨f y,?_⟩
  filter_upwards [hA,hB] with z hzA hz
  have hsmall:∀ᶠ n:ℕ in atTop,(shrinkingBump d n).rOut < min (R-dist y x) (R-dist z x):=
    (shrinkingBump_radius_tends d).eventually (Iio_mem_nhds (lt_min (by linarith [show dist y x< R from hy]) (by linarith [show dist z x< R from hz])))
  have heq:(fun n=>mollification f n z)=ᶠ[atTop]fun n=>mollification f n y:=by
    filter_upwards [hsmall] with n hn
    have h1:=hn.trans_le (min_le_left _ _)
    have h2:=hn.trans_le (min_le_right _ _)
    exact mollification_constant_innerBall hf x hzero n (by change dist z x< R-(shrinkingBump d n).rOut;linarith)
      (by change dist y x< R-(shrinkingBump d n).rOut;linarith)
  exact tendsto_nhds_unique hzA (hyA.congr' heq.symm)

end
end R136

end

/-! ## R136.BVMollificationGradient -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 900000

lemma mollification_gradient_eq {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {D:Set (BVSpace d)} (G:PolarGradient D u) (n:ℕ) (x v:BVSpace d)
    (hsub:closedBall x (shrinkingBump d n).rOut⊆D):
    fderiv ℝ (mollification u n) x v =
      ∫ y,(shrinkingBump d n).normed volume (x-y)*@inner ℝ _ _ (G.polar y) v ∂G.mass := by
  let φ:=shrinkingBump d n
  let g:=φ.normed volume
  have hgs:HasCompactSupport g:=φ.hasCompactSupport_normed (μ:=volume)
  have hg:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) g:=φ.contDiff_normed (μ:=volume)
  have hg1:ContDiff ℝ 1 g:=hg.of_le (by norm_num)
  have H:=hgs.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hu hg1 x
  change fderiv ℝ (u ⋆[lsmul ℝ ℝ,volume] g) x v=_
  rw [H.fderiv,convolution_precompR_apply (lsmul ℝ ℝ) hu (hgs.fderiv ℝ) (hg1.continuous_fderiv (by norm_num)) x v]
  let ψ:BVSpace d→ℝ:=fun y=>g (x-y)
  have hψ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) ψ:=hg.comp (by fun_prop)
  have hψs:HasCompactSupport ψ:=(isCompact_closedBall x φ.rOut).of_isClosed_subset
    isClosed_closure (shifted_bump_support φ x)
  have hd(y:BVSpace d):fderiv ℝ ψ y v= -(fderiv ℝ g (x-y) v) := by
    have H:=((hg1.differentiable (by norm_num) (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y)))
    change fderiv ℝ (g ∘ fun z=>x-z) y v=-(fderiv ℝ g (x-y) v)
    rw [H.fderiv]
    simp only [ContinuousLinearMap.comp_apply,_root_.sub_apply,_root_.zero_apply,
      ContinuousLinearMap.id_apply,_root_.neg_apply,zero_sub,map_neg]
  have HI:=G.ibp ψ hψ hψs ((shifted_bump_support φ x).trans hsub) v
  simp_rw [hd,mul_neg,integral_neg,neg_neg] at HI
  exact HI

lemma mollification_directional_bound {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {D:Set (BVSpace d)} (G:PolarGradient D u) (n:ℕ) (x v:BVSpace d)
    (hsub:closedBall x (shrinkingBump d n).rOut⊆D):
    |fderiv ℝ (mollification u n) x v|≤‖v‖*(∫ y,(shrinkingBump d n).normed volume (x-y) ∂G.mass) := by
  rw [mollification_gradient_eq hu G n x v hsub,←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  rw [←integral_const_mul]
  let φ:=shrinkingBump d n
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hC:Continuous (fun y:BVSpace d=>φ.normed volume (x-y)):=
    (φ.contDiff_normed (μ:=volume) (n:=0)).continuous.comp (by fun_prop)
  have hK:HasCompactSupport (fun y:BVSpace d=>φ.normed volume (x-y)):=
    (isCompact_closedBall x φ.rOut).of_isClosed_subset isClosed_closure (shifted_bump_support φ x)
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hC
  have hI:Integrable (fun y:BVSpace d=>φ.normed volume (x-y)) G.mass := by
    apply (integrable_const B).mono' hC.aestronglyMeasurable
    exact Eventually.of_forall hB
  apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) (hI.const_mul ‖v‖)
  filter_upwards [G.polar_unit] with y hy
  change ‖φ.normed volume (x-y)*@inner ℝ _ _ (G.polar y) v‖≤‖v‖*φ.normed volume (x-y)
  rw [norm_mul,Real.norm_of_nonneg (φ.nonneg_normed (μ:=volume) _),mul_comm ‖v‖]
  apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed (μ:=volume) _)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (G.polar y) v).trans_eq (by rw [hy,one_mul])

end
end R136

end

/-! ## R136.BVTranslation -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1200000

def smoothKernel {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (n:ℕ) (x:BVSpace d):ℝ≥0∞:=
  ∫⁻ y,ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y)) ∂G.mass

lemma smoothKernel_measurable {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (n:ℕ):
    Measurable (smoothKernel G n) := by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have h:Measurable (fun z:BVSpace d×BVSpace d=>ENNReal.ofReal ((shrinkingBump d n).normed volume (z.1-z.2))):=by
    exact (((shrinkingBump d n).contDiff_normed (μ:=volume) (n:=0)).continuous.measurable.comp
      (measurable_fst.sub measurable_snd)).ennreal_ofReal
  exact h.lintegral_prod_right

lemma smoothKernel_integral {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (n:ℕ):
    (∫⁻ x,smoothKernel G n x ∂volume)=G.mass univ := by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let φ:=shrinkingBump d n
  have hm:Measurable (φ.normed (volume:Measure (BVSpace d))):=(φ.contDiff_normed (μ:=volume) (n:=0)).continuous.measurable
  have hF:Measurable (fun z:BVSpace d×BVSpace d=>ENNReal.ofReal (φ.normed volume (z.1-z.2))):=
    (hm.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  unfold smoothKernel
  rw [lintegral_lintegral_swap hF.aemeasurable]
  have hMass(y:BVSpace d):(∫⁻ x,ENNReal.ofReal (φ.normed volume (x-y)) ∂volume)=1:=by
    have H:=(measurePreserving_sub_right volume y).lintegral_comp hm.ennreal_ofReal
    rw [H,←ofReal_integral_eq_lintegral_ofReal
      ((φ.contDiff_normed (μ:=volume) (n:=0)).continuous.integrable_of_hasCompactSupport (φ.hasCompactSupport_normed (μ:=volume)))
      (Eventually.of_forall (φ.nonneg_normed (μ:=volume))),φ.integral_normed,ENNReal.ofReal_one]
  change (∫⁻ y, ∫⁻ x, ENNReal.ofReal (φ.normed volume (x-y)) ∂volume ∂G.mass)=_
  rw [lintegral_congr hMass]
  simp

lemma smooth_pointwise_translation {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ) (x v:BVSpace d):
    ENNReal.ofReal |mollification u n (x+v)-mollification u n x|≤
      ∫⁻ t in Ioc (0:ℝ) 1,ENNReal.ofReal ‖v‖*smoothKernel G n (x+t•v) := by
  let φ:=shrinkingBump d n
  let g:=φ.normed volume
  let F:=mollification u n
  have hgs:HasCompactSupport g:=φ.hasCompactSupport_normed (μ:=volume)
  have hg:ContDiff ℝ 1 g:=φ.contDiff_normed (μ:=volume) (n:=1)
  have hF:ContDiff ℝ 1 F:=hgs.contDiff_convolution_right (lsmul ℝ ℝ) hu hg
  have hderiv(t:ℝ):HasDerivAt (fun s:ℝ=>F (x+s•v)) (fderiv ℝ F (x+t•v) v) t:=by
    have H:=((hF.differentiable (by norm_num) (x+t•v)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const v).const_add x))
    simpa [Function.comp_def] using H
  have hD:Continuous (fun t:ℝ=>fderiv ℝ F (x+t•v) v):=
    ((hF.continuous_fderiv (by norm_num)).comp (by fun_prop)).clm_apply continuous_const
  have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1) (fun t _=>hderiv t)
    (hD.intervalIntegrable 0 1)
  simp only [one_smul,zero_smul,add_zero] at hFTC
  change ENNReal.ofReal |F (x+v)-F x|≤_
  rw [←hFTC,←Real.norm_eq_abs]
  refine (ENNReal.ofReal_le_ofReal (intervalIntegral.norm_integral_le_integral_norm zero_le_one)).trans ?_
  rw [intervalIntegral.integral_of_le zero_le_one,ofReal_integral_eq_lintegral_ofReal
    ((hD.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self) (Eventually.of_forall fun _=>norm_nonneg _)]
  apply lintegral_mono
  intro t
  have H:=mollification_directional_bound hu G n (x+t•v) v (subset_univ _)
  have hφ:Continuous (fun y:BVSpace d=>φ.normed volume (x+t•v-y)):=
    (φ.contDiff_normed (μ:=volume) (n:=0)).continuous.comp (by fun_prop)
  have hK:HasCompactSupport (fun y:BVSpace d=>φ.normed volume (x+t•v-y)):=
    (isCompact_closedBall (x+t•v) φ.rOut).of_isClosed_subset isClosed_closure (shifted_bump_support φ _)
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hφ
  have hI:Integrable (fun y:BVSpace d=>φ.normed volume (x+t•v-y)) G.mass :=
    (integrable_const B).mono' hφ.aestronglyMeasurable (Eventually.of_forall hB)
  have hE:ENNReal.ofReal (∫ y,φ.normed volume (x+t•v-y) ∂G.mass)=smoothKernel G n (x+t•v):=
    ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun _=>φ.nonneg_normed (μ:=volume) _))
  rw [← Real.norm_eq_abs] at H
  exact (ENNReal.ofReal_le_ofReal H).trans_eq (by rw [ENNReal.ofReal_mul (norm_nonneg _),hE])

theorem smooth_translation_L1 {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ) (v:BVSpace d):
    (∫⁻ x,ENNReal.ofReal |mollification u n (x+v)-mollification u n x| ∂volume)≤
      ENNReal.ofReal ‖v‖*G.mass univ := by
  calc
    _≤∫⁻ x,∫⁻ t in Ioc (0:ℝ) 1,ENNReal.ofReal ‖v‖*smoothKernel G n (x+t•v) :=
      lintegral_mono fun x=>smooth_pointwise_translation hu G n x v
    _=∫⁻ t in Ioc (0:ℝ) 1,∫⁻ x,ENNReal.ofReal ‖v‖*smoothKernel G n (x+t•v) := by
      apply lintegral_lintegral_swap
      exact (measurable_const.mul ((smoothKernel_measurable G n).comp
        (measurable_fst.add (measurable_snd.smul measurable_const)))).aemeasurable
    _=∫⁻ t in Ioc (0:ℝ) 1,ENNReal.ofReal ‖v‖*G.mass univ := by
      apply lintegral_congr
      intro t
      have hm:Measurable (fun x:BVSpace d=>smoothKernel G n (x+t•v)):=
        (smoothKernel_measurable G n).comp (measurable_id.add measurable_const)
      rw [lintegral_const_mul _ hm]
      have H:=(measurePreserving_add_right volume (t•v)).lintegral_comp (smoothKernel_measurable G n)
      rw [H,smoothKernel_integral]
    _=_:=by rw [setLIntegral_const,Real.volume_Ioc];simp

end
end R136

end

/-! ## R136.BVTranslationLimit -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 750000

lemma mollification_continuous {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (n:ℕ):
    Continuous (mollification u n) := by
  let φ:=shrinkingBump d n
  exact ((φ.hasCompactSupport_normed (μ:=volume)).contDiff_convolution_right (lsmul ℝ ℝ) hu
    (φ.contDiff_normed (μ:=volume) (n:=1))).continuous

/-- Actual global BV translation inequality, established by genuine smooth
mollification from the distributional gradient, Tonelli, and Fatou. -/
theorem bv_translation_lintegral {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (v:BVSpace d):
    (∫⁻ x,ENNReal.ofReal |u (x+v)-u x| ∂volume)≤ ENNReal.ofReal ‖v‖*G.mass univ := by
  let F:ℕ→BVSpace d→ℝ≥0∞:=fun n x=>ENNReal.ofReal |mollification u n (x+v)-mollification u n x|
  have hm(n:ℕ):Measurable (F n):=by
    exact (((mollification_continuous hu n).comp (continuous_id.add continuous_const)).sub
      (mollification_continuous hu n)).abs.measurable.ennreal_ofReal
  have ha:=mollification_ae_tends hu
  have ha':∀ᵐ x ∂volume,Tendsto (fun n=>mollification u n (x+v)) atTop (𝓝 (u (x+v))) :=
    (measurePreserving_add_right volume v).quasiMeasurePreserving.ae ha
  have hlim:∀ᵐ x ∂volume,liminf (fun n=>F n x) atTop=ENNReal.ofReal |u (x+v)-u x| := by
    filter_upwards [ha,ha'] with x hx hx'
    have H:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx'.sub hx).abs
    exact H.liminf_eq
  have hlim':(fun x=>liminf (fun n=>F n x) atTop)=ᵐ[volume]fun x=>ENNReal.ofReal |u (x+v)-u x|:=hlim
  calc
    _ = ∫⁻ x,liminf (fun n=>F n x) atTop ∂volume := lintegral_congr_ae hlim'.symm
    _ ≤ liminf (fun n=>∫⁻ x,F n x ∂volume) atTop := lintegral_liminf_le hm
    _ ≤ ENNReal.ofReal ‖v‖*G.mass univ := liminf_le_of_le (h:=fun b hb=>by
      obtain ⟨n,hn⟩:=hb.exists
      exact hn.trans (smooth_translation_L1 hu G n v))

end
end R136

end

/-! ## R136.BVApproximation -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1000000

lemma mollification_error_bound_ae {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (n:ℕ) (x:BVSpace d):
    ENNReal.ofReal |mollification u n x-u x|≤
      ∫⁻ y,ENNReal.ofReal ((shrinkingBump d n).normed volume y)*ENNReal.ofReal |u (x-y)-u x| := by
  let φ:=shrinkingBump d n
  let k:=φ.normed (volume:Measure (BVSpace d))
  have hkC:Continuous k:=(φ.contDiff_normed (μ:=volume) (n:=0)).continuous
  have hkS:HasCompactSupport k:=φ.hasCompactSupport_normed (μ:=volume)
  have hkI:Integrable k volume:=hkC.integrable_of_hasCompactSupport hkS
  have hI:Integrable (fun y=>k y*u (x-y)) volume:=
    hkS.convolutionExists_left (lsmul ℝ ℝ) hkC hu x
  have hI':Integrable (fun y=>k y*u x) volume:=hkI.mul_const _
  have hE:Integrable (fun y=>k y*(u (x-y)-u x)) volume := by
    have he : (fun y => k y * (u (x-y) - u x)) = (fun y => k y * u (x-y)) - (fun y => k y*u x) := by
      funext y; rw [Pi.sub_apply,mul_sub]
    rw [he]; exact hI.sub hI'
  have hflip:mollification u n = k ⋆[lsmul ℝ ℝ,volume] u := by
    unfold mollification
    have hL:(lsmul ℝ ℝ (E:=ℝ)).flip=lsmul ℝ ℝ := by ext a b; simp [lsmul_apply,mul_comm]
    rw [←convolution_flip,hL]
  have heq:mollification u n x-u x=∫ y,k y*(u (x-y)-u x):=by
    simp_rw [mul_sub]
    rw [integral_sub hI hI',integral_mul_const,φ.integral_normed,one_mul,hflip]
    rfl
  rw [heq,←Real.norm_eq_abs]
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hE.norm (Eventually.of_forall fun _=>norm_nonneg _)]
  apply lintegral_congr
  intro y
  rw [norm_mul,Real.norm_of_nonneg (φ.nonneg_normed (μ:=volume) y),Real.norm_eq_abs,
    ENNReal.ofReal_mul (φ.nonneg_normed (μ:=volume) y)]


/-- Exact L¹ approximation budget from the genuine global BV translation
inequality. The datum itself need only be locally integrable. -/
theorem bv_mollification_L1_error {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ):
    (∫⁻ x,ENNReal.ofReal |mollification u n x-u x|)≤
      ENNReal.ofReal (shrinkingBump d n).rOut*G.mass univ := by
  let φ:=shrinkingBump d n
  let k:=φ.normed (volume:Measure (BVSpace d))
  have hkC:Continuous k:=(φ.contDiff_normed (μ:=volume) (n:=0)).continuous
  have hkS:HasCompactSupport k:=φ.hasCompactSupport_normed (μ:=volume)
  have hkI:Integrable k volume:=hkC.integrable_of_hasCompactSupport hkS
  have hm:Measurable k:=hkC.measurable
  have hsub:QuasiMeasurePreserving (fun z:BVSpace d×BVSpace d=>z.1-z.2)
      ((volume:Measure (BVSpace d)).prod volume) (volume:Measure (BVSpace d)):=
    quasiMeasurePreserving_fst.comp (measurePreserving_sub_prod volume volume).quasiMeasurePreserving
  have hprod:AEMeasurable (fun z:BVSpace d×BVSpace d=>ENNReal.ofReal (k z.2)*
      ENNReal.ofReal |u (z.1-z.2)-u z.1|) (volume.prod volume) := by
    exact (hm.comp measurable_snd).ennreal_ofReal.aemeasurable.mul
      ((hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving hsub).sub
        (hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_fst)).abs.ennreal_ofReal
  calc
    _≤∫⁻ x,∫⁻ y,ENNReal.ofReal (k y)*ENNReal.ofReal |u (x-y)-u x|:=lintegral_mono fun x=>mollification_error_bound_ae hu n x
    _=∫⁻ y,∫⁻ x,ENNReal.ofReal (k y)*ENNReal.ofReal |u (x-y)-u x|:=lintegral_lintegral_swap hprod
    _≤∫⁻ y,ENNReal.ofReal (k y)*(ENNReal.ofReal ‖y‖*G.mass univ):=by
      apply lintegral_mono
      intro y
      have hy:AEMeasurable (fun x:BVSpace d=>ENNReal.ofReal |u (x-y)-u x|) volume:=
        ((hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving (measurePreserving_sub_right volume y).quasiMeasurePreserving).sub
        hu.aestronglyMeasurable.aemeasurable).abs.ennreal_ofReal
      change (∫⁻ x,ENNReal.ofReal (k y)*ENNReal.ofReal |u (x-y)-u x|)≤ ENNReal.ofReal (k y)*(ENNReal.ofReal ‖y‖*G.mass univ)
      rw [lintegral_const_mul'' _ hy]
      apply mul_le_mul_right
      simpa [sub_eq_add_neg] using bv_translation_lintegral hu G (-y)
    _≤∫⁻ y,ENNReal.ofReal (k y)*(ENNReal.ofReal φ.rOut*G.mass univ):=by
      apply lintegral_mono
      intro y
      by_cases hy:y∈Function.support k
      · have hy':‖y‖<φ.rOut:=by
          change y∈Function.support (φ.normed volume) at hy
          rw [φ.support_normed_eq,mem_ball,dist_zero_right] at hy
          exact hy
        exact mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal hy'.le) _) _
      · have hky:k y=0:=by by_contra h;exact hy h
        simp [hky]
    _ = _ := by
      rw [lintegral_mul_const _ hm.ennreal_ofReal,←ofReal_integral_eq_lintegral_ofReal hkI
        (Eventually.of_forall (φ.nonneg_normed (μ:=volume)))]
      change ENNReal.ofReal (∫ y,φ.normed volume y)*(ENNReal.ofReal φ.rOut*G.mass univ)=_
      rw [φ.integral_normed,ENNReal.ofReal_one,one_mul]

end
end R136

end

/-! ## R136.ActualMaximal -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000

abbrev X (d:ℕ):=EuclideanSpace ℝ (Fin d)

def unitVolume (d:ℕ):ℝ≥0∞:=volume (ball (0:X d) 1)
lemma unitVolume_pos (d:ℕ):0< unitVolume d:=measure_ball_pos volume _ zero_lt_one
lemma unitVolume_ne_top (d:ℕ):unitVolume d≠⊤:=measure_ball_lt_top.ne

lemma volume_ball_scale {d:ℕ} [Nonempty (Fin d)] (x:X d) {r:ℝ} (hr:0< r):
    volume (ball x r)=ENNReal.ofReal (r^d)*unitVolume d := by
  rw [EuclideanSpace.volume_ball,unitVolume,EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin,one_pow,one_mul]
  rw [ENNReal.ofReal_pow hr.le,ENNReal.ofReal_one,one_pow,one_mul]

lemma volume_ball_continuousAt {d:ℕ} [Nonempty (Fin d)] (x:X d) {r:ℝ} (hr:0< r):
    ContinuousAt (fun s:ℝ=>volume (ball x s)) r := by
  have H:ContinuousAt (fun s:ℝ=>ENNReal.ofReal (s^d)*unitVolume d) r:=
    (ENNReal.continuous_mul_const (unitVolume_ne_top d)).continuousAt.comp (ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_id.pow d))
  apply H.congr
  filter_upwards [Ioi_mem_nhds hr] with s hs using (volume_ball_scale x hs).symm

/-- Actual nonnegative average: extended values prevent accidental replacement
of the supremum of an unbounded real family by zero. -/
def posBallAvg {d:ℕ} (g:X d→ℝ≥0∞) (x:X d) (r:ℝ):ℝ≥0∞:=
  (∫⁻ z in ball x r,g z)/(volume (ball x r))

def posApertureAvg {d:ℕ} (α:ℝ) (g:X d→ℝ≥0∞) (r:ℝ) (x:X d):ℝ≥0∞:=
  ⨆ y:X d,if 0< r ∧ dist y x≤α*r then posBallAvg g y r else 0

def posMax {d:ℕ} (α:ℝ) (g:X d→ℝ≥0∞) (x:X d):ℝ≥0∞:=
  ⨆ r:ℝ,posApertureAvg α g r x

lemma posAvg_le_max {d:ℕ} {α r:ℝ} (hr:0< r) {g:X d→ℝ≥0∞} {x y:X d}
    (hxy:dist y x≤α*r):
    posBallAvg g y r≤ posMax α g x := by
  have h:=le_iSup (fun z:X d=>if 0< r ∧ dist z x≤α*r then posBallAvg g z r else 0) y
  rw [if_pos ⟨hr,hxy⟩] at h
  exact h.trans (le_iSup (fun s=>posApertureAvg α g s x) r)

lemma posMax_witness {d:ℕ} {α:ℝ} {g:X d→ℝ≥0∞} {x:X d} {c:ℝ≥0∞}
    (h:c< posMax α g x):
    ∃r:ℝ,0< r ∧ ∃y:X d,dist y x≤α*r ∧ c< posBallAvg g y r := by
  unfold posMax posApertureAvg at h
  obtain ⟨r,hr⟩:=lt_iSup_iff.mp h
  obtain ⟨y,hy⟩:=lt_iSup_iff.mp hr
  split_ifs at hy with hc
  · exact ⟨r,hc.1,y,hc.2,hy⟩
  · exact (not_lt_of_ge (zero_le : 0 ≤ c) hy).elim

lemma posAvg_mul_vol {d:ℕ} (g:X d→ℝ≥0∞) (x:X d) {r:ℝ} (hr:0< r):
    posBallAvg g x r * volume (ball x r) = ∫⁻ z in ball x r,g z := by
  unfold posBallAvg
  exact ENNReal.div_mul_cancel ((measure_ball_pos volume x hr).ne') measure_ball_lt_top.ne

lemma lt_posBallAvg_iff {d:ℕ} (g:X d→ℝ≥0∞) (x:X d) {r:ℝ} (hr:0< r) {c:ℝ≥0∞}:
    c< posBallAvg g x r ↔ c*volume (ball x r)<∫⁻ z in ball x r,g z := by
  rw [← posAvg_mul_vol g x hr]
  constructor
  · intro h
    simpa [mul_comm] using ENNReal.mul_lt_mul_right ((measure_ball_pos volume x hr).ne') measure_ball_lt_top.ne h
  · intro h
    by_contra! hle
    have hh : posBallAvg g x r * volume (ball x r) ≤ c * volume (ball x r) := by gcongr
    exact not_lt_of_ge hh h

lemma posBallAvg_compare_bigger {d:ℕ} (g:X d→ℝ≥0∞) {x y:X d} {r s:ℝ}
    (hr:0< r) (hs:0< s) (hB:ball x r⊆ball y s) {c:ℝ≥0∞}
    (h:c*volume (ball y s)<∫⁻ z in ball x r,g z):
    c< posBallAvg g y s :=
  (lt_posBallAvg_iff g y hs).mpr (h.trans_le (lintegral_mono_set hB))

/-- A lower level at the actual maximal operator remains true in an open
neighborhood, enlarging the original radius by an arbitrarily small amount. -/
theorem posMax_lowerSemicontinuous {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α) (g:X d→ℝ≥0∞):
    LowerSemicontinuous (posMax α g) := by
  intro x c hc
  obtain ⟨r,hr,y,hxy,havg⟩:=posMax_witness hc
  have hvol:= (lt_posBallAvg_iff g y hr).mp havg
  have hcfin:c≠⊤:=ne_top_of_lt havg
  have hC:ContinuousAt (fun s:ℝ=>c*volume (ball y s)) r:=
    (ENNReal.continuous_const_mul hcfin).continuousAt.comp (volume_ball_continuousAt y hr)
  have he:∀ᶠ s:ℝ in 𝓝 r,c*volume (ball y s)<∫⁻ z in ball y r,g z :=
    hC.eventually (Iio_mem_nhds hvol)
  have he':∀ᶠ s:ℝ in 𝓝[>] r,c*volume (ball y s)<∫⁻ z in ball y r,g z :=
    he.filter_mono nhdsWithin_le_nhds
  obtain ⟨s,hsc,hrs⟩:=(he'.and (self_mem_nhdsWithin:∀ᶠ s in 𝓝[>] r,r< s)).exists
  have hs:0< s:=hr.trans hrs
  by_cases hz:α=0
  · subst α
    have hy:y=x:=dist_eq_zero.mp (le_antisymm (by simpa using hxy) dist_nonneg)
    subst y
    have he:∀ᶠ x':X d in 𝓝 x,dist x' x< s-r:=ball_mem_nhds _ (by linarith)
    filter_upwards [he] with x' hx'
    have hB:ball x r⊆ball x' s:=by
      intro z hz
      have h:=dist_triangle z x x'
      rw [dist_comm x x'] at h
      exact lt_of_le_of_lt h (by linarith [show dist z x< r from hz])
    have hV:volume (ball x' s)=volume (ball x s):=by rw [volume_ball_scale x' hs,volume_ball_scale x hs]
    have hAvg:=posBallAvg_compare_bigger g hr hs hB (hV.symm ▸ hsc)
    exact hAvg.trans_le (posAvg_le_max hs (by simp))
  · have hα0:0<α:=lt_of_le_of_ne hα (Ne.symm hz)
    have hxy':dist y x<α*s:=hxy.trans_lt (mul_lt_mul_of_pos_left hrs hα0)
    have hC:ContinuousAt (fun x':X d=>dist y x') x:=continuousAt_const.dist continuousAt_id
    have he:∀ᶠ x':X d in 𝓝 x,dist y x'<α*s:=hC.eventually (Iio_mem_nhds hxy')
    filter_upwards [he] with x' hx'
    exact (posBallAvg_compare_bigger g hr hs (ball_subset_ball hrs.le) hsc).trans_le
      (posAvg_le_max hs hx'.le)

theorem posMax_measurable {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α) (g:X d→ℝ≥0∞):
    Measurable (posMax α g):=(posMax_lowerSemicontinuous hα g).measurable

end
end R136

end

/-! ## R136.BVStrongApproximation -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1200000

lemma mollification_constant_error {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (n:ℕ) (x:BVSpace d) (L:ℝ):
    ENNReal.ofReal |mollification u n x-L|≤
      ∫⁻ y,ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y))*ENNReal.ofReal |u y-L| := by
  let φ:=shrinkingBump d n
  let k:=φ.normed (volume:Measure (BVSpace d))
  have hkC:Continuous k:=(φ.contDiff_normed (μ:=volume) (n:=0)).continuous
  have hkS:HasCompactSupport k:=φ.hasCompactSupport_normed (μ:=volume)
  have hkI:Integrable k volume:=hkC.integrable_of_hasCompactSupport hkS
  have hI:Integrable (fun y=>u y*k (x-y)) volume:=hkS.convolutionExists_right (lsmul ℝ ℝ) hu hkC x
  have hI':Integrable (fun y=>L*k (x-y)) volume:=hkS.convolutionExists_right (lsmul ℝ ℝ) (locallyIntegrable_const _) hkC x
  have hE:Integrable (fun y=>(u y-L)*k (x-y)) volume := by
    have he : (fun y => (u y-L)*k (x-y)) = (fun y => u y*k (x-y)) - (fun y => L*k (x-y)) := by
      funext y; rw [Pi.sub_apply,sub_mul]
    rw [he]; exact hI.sub hI'
  have hK:(∫ y,k (x-y))=1:=by
    rw [←integral_neg_eq_self]
    simp only [sub_neg_eq_add,integral_add_left_eq_self]
    exact φ.integral_normed
  have heq:mollification u n x-L=∫ y,(u y-L)*k (x-y):=by
    simp_rw [sub_mul]
    rw [integral_sub hI hI',integral_const_mul,hK,mul_one]
    rfl
  rw [heq,←Real.norm_eq_abs]
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hE.norm (Eventually.of_forall fun _=>norm_nonneg _)]
  apply lintegral_congr
  intro y
  rw [norm_mul,Real.norm_of_nonneg (φ.nonneg_normed (μ:=volume) _),Real.norm_eq_abs,
    ← ENNReal.ofReal_mul (φ.nonneg_normed (μ:=volume) _),mul_comm]

lemma mollification_near_mean {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (n:ℕ) (x y:BVSpace d) (L:ℝ) (hxy:dist x y≤(shrinkingBump d n).rOut):
    ENNReal.ofReal |mollification u n x-L|≤
      (4:ℝ≥0∞)^d*posBallAvg (fun z=>ENNReal.ofReal |u z-L|) y (2*(shrinkingBump d n).rOut) := by
  let φ:=shrinkingBump d n
  let R:=φ.rOut
  let k:=φ.normed (volume:Measure (BVSpace d))
  let E:=fun z:BVSpace d=>ENNReal.ofReal |u z-L|
  have hR:0< R:=φ.rOut_pos
  have hR2:0<2*R:=by positivity
  let V:=volume (ball (0:BVSpace d) R)
  have hV0:V≠0:=(measure_ball_pos volume _ hR).ne'
  have hVt:V≠⊤:=measure_ball_lt_top.ne
  have hK(z:BVSpace d):ENNReal.ofReal (k (x-z))≤(2:ℝ≥0∞)^d/V :=by
    have H:=φ.normed_le_div_measure_closedBall_rOut (μ:=volume) 2 (shrinkingBump_ratio d n) (x-z)
    rw [finrank_euclideanSpace,Fintype.card_fin,Measure.real_def,Measure.addHaar_closedBall_eq_addHaar_ball] at H
    change k (x-z)≤(2:ℝ)^d/V.toReal at H
    have H':=ENNReal.ofReal_le_ofReal H
    rwa [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hV0 hVt),ENNReal.ofReal_toReal hVt,
      ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at H'
  have hpt(z:BVSpace d):ENNReal.ofReal (k (x-z))*E z≤
      (2:ℝ≥0∞)^d/V*(ball y (2*R)).indicator E z :=by
    by_cases hz:z∈ball y (2*R)
    · rw [indicator_of_mem hz]
      exact mul_le_mul_left (hK z) _
    · have hker:k (x-z)=0:=by
        by_contra hkn
        have hS:x-z∈Function.support k:=hkn
        change x-z∈Function.support (φ.normed volume) at hS
        rw [φ.support_normed_eq,mem_ball,dist_zero_right,←dist_eq_norm,dist_comm] at hS
        exact hz (by
          change dist z y<2*R
          exact (dist_triangle z x y).trans_lt (by linarith [show dist x y≤ R from hxy]))
      rw [hker,ENNReal.ofReal_zero,zero_mul]
      exact zero_le
  have hVol:volume (ball y (2*R))=(2:ℝ≥0∞)^d*V:=by
    unfold V
    rw [volume_ball_scale y hR2,volume_ball_scale (0:BVSpace d) hR,mul_pow,
      ENNReal.ofReal_mul (by positivity :0≤(2:ℝ)^d),ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,mul_assoc]
  have hEV:AEMeasurable ((ball y (2*R)).indicator E) volume:=
    ((hu.aestronglyMeasurable.aemeasurable.sub aemeasurable_const).abs.ennreal_ofReal).indicator measurableSet_ball
  calc
    _≤∫⁻ z,ENNReal.ofReal (k (x-z))*E z:=mollification_constant_error hu n x L
    _≤∫⁻ z,(2:ℝ≥0∞)^d/V*(ball y (2*R)).indicator E z:=lintegral_mono hpt
    _=(2:ℝ≥0∞)^d/V*(∫⁻ z in ball y (2*R),E z):=by
      rw [lintegral_const_mul'' _ hEV,lintegral_indicator measurableSet_ball]
    _=(2:ℝ≥0∞)^d/V*(posBallAvg E y (2*R)*((2:ℝ≥0∞)^d*V)):=by rw [←hVol,posAvg_mul_vol E y hR2]
    _=_:=by
      change (2:ℝ≥0∞)^d/V*(posBallAvg E y (2*R)*((2:ℝ≥0∞)^d*V))=4^d*posBallAvg E y (2*R)
      simp only [div_eq_mul_inv]
      rw [show (4:ℝ≥0∞)^d=2^d*2^d by rw [←mul_pow];norm_num]
      calc
        _ = (2^d*2^d*posBallAvg E y (2*R))*(V*V⁻¹) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel hV0 hVt,mul_one]

def strongApproxValue {d:ℕ} (u:BVSpace d→ℝ) (y:BVSpace d) (L:ℝ):Prop:=
  Tendsto (fun r:ℝ=>posBallAvg (fun z=>ENNReal.ofReal |u z-L|) y r) (𝓝[>] 0) (𝓝 0)

theorem mollification_uniform_at_strongApproxValue {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (y:BVSpace d) (L:ℝ) (hL:strongApproxValue u y L)
    {δ:ℝ} (hδ:0<δ):
    ∀ᶠ n:ℕ in atTop,∀ x:BVSpace d,dist x y≤(shrinkingBump d n).rOut→
       |mollification u n x-L|<δ := by
  have hT:Tendsto (fun n:ℕ=>2*(shrinkingBump d n).rOut) atTop (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n=>mul_pos (by norm_num) (shrinkingBump d n).rOut_pos⟩
    simpa using (tendsto_const_nhds (x:=(2:ℝ))).mul (shrinkingBump_radius_tends d)
  have H:=(ENNReal.continuous_const_mul (by simp:(4:ℝ≥0∞)^d≠⊤)).continuousAt.tendsto.comp (hL.comp hT)
  have H':∀ᶠ n:ℕ in atTop,(4:ℝ≥0∞)^d*posBallAvg (fun z=>ENNReal.ofReal |u z-L|) y (2*(shrinkingBump d n).rOut)< ENNReal.ofReal δ:=by
    have HH:(4:ℝ≥0∞)^d*0< ENNReal.ofReal δ:=by simp [ENNReal.ofReal_pos.mpr hδ]
    exact H.eventually (Iio_mem_nhds HH)
  filter_upwards [H'] with n hn x hx
  exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp ((mollification_near_mean hu n x y L hx).trans_lt hn)

end
end R136

end

/-! ## R136.SoftTruncation -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical Interval
noncomputable section
set_option maxHeartbeats 800000

def clipSlope (l δ t:ℝ):ℝ:=max 0 (min 1 ((l-δ-t)/δ))
def softMin (l δ t:ℝ):ℝ:=l-2*δ+∫ s in (l-2*δ)..t,clipSlope l δ s

lemma clipSlope_continuous (l δ:ℝ):Continuous (clipSlope l δ):=by
  unfold clipSlope
  fun_prop
lemma clipSlope_nonneg (l δ t:ℝ):0≤ clipSlope l δ t:=le_max_left _ _
lemma clipSlope_le_one (l δ t:ℝ):clipSlope l δ t≤1:=max_le (by norm_num) (min_le_left _ _)
lemma clipSlope_below {l δ t:ℝ} (hδ:0<δ) (ht:t≤ l-2*δ):
    clipSlope l δ t=1 := by
  unfold clipSlope
  rw [min_eq_left ((le_div_iff₀ hδ).mpr (by linarith)),max_eq_right (by norm_num)]
lemma clipSlope_above {l δ t:ℝ} (hδ:0<δ) (ht:l-δ≤ t):
    clipSlope l δ t=0 := by
  unfold clipSlope
  have H:(l-δ-t)/δ≤0:=div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [max_eq_left ((min_le_right _ _).trans H)]

lemma softMin_hasDerivAt (l δ t:ℝ):HasDerivAt (softMin l δ) (clipSlope l δ t) t := by
  unfold softMin
  have H:=intervalIntegral.integral_hasDerivAt_right (a:=l-2*δ) (b:=t)
    ((clipSlope_continuous l δ).intervalIntegrable _ _)
    ((clipSlope_continuous l δ).stronglyMeasurableAtFilter _ _) (clipSlope_continuous l δ).continuousAt
  exact H.const_add _

lemma softMin_contDiff (l δ:ℝ):ContDiff ℝ 1 (softMin l δ):=by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun t=>(softMin_hasDerivAt l δ t).differentiableAt,by
    have h:(deriv (softMin l δ))=clipSlope l δ:=funext (fun t=>(softMin_hasDerivAt l δ t).deriv)
    rw [h]
    exact clipSlope_continuous l δ⟩

lemma softMin_deriv_bound (l δ t:ℝ):|deriv (softMin l δ) t|≤1 := by
  rw [(softMin_hasDerivAt l δ t).deriv,abs_of_nonneg (clipSlope_nonneg _ _ _)]
  exact clipSlope_le_one _ _ _

lemma softMin_deriv_zero {l δ t:ℝ} (hδ:0<δ) (ht:l-δ≤ t):
    deriv (softMin l δ) t=0:= (softMin_hasDerivAt l δ t).deriv.trans (clipSlope_above hδ ht)

lemma softMin_lipschitz (l δ:ℝ):LipschitzWith 1 (softMin l δ):=by
  apply lipschitzWith_of_nnnorm_deriv_le (fun t=>(softMin_hasDerivAt l δ t).differentiableAt)
  intro t
  exact_mod_cast (softMin_deriv_bound l δ t)

lemma softMin_eq_below {l δ t:ℝ} (hδ:0<δ) (ht:t≤ l-2*δ):
    softMin l δ t=t := by
  unfold softMin
  have hI:∫ s in (l-2*δ)..t,clipSlope l δ s=∫ _s in (l-2*δ)..t,1 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_ge ht] at hs
    exact clipSlope_below hδ hs.2
  rw [hI,intervalIntegral.integral_const,smul_eq_mul,mul_one]
  ring

lemma softMin_eq_above {l δ t:ℝ} (hδ:0<δ) (ht:l-δ≤ t):
    softMin l δ t=softMin l δ (l-δ) := by
  unfold softMin
  have hI:∫ s in (l-δ)..t,clipSlope l δ s=0 := by
    have E:∫ s in (l-δ)..t,clipSlope l δ s=∫ _s in (l-δ)..t,0 := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht] at hs
      exact clipSlope_above hδ hs.1
    rw [E,intervalIntegral.integral_zero]
  rw [←intervalIntegral.integral_add_adjacent_intervals
    ((clipSlope_continuous l δ).intervalIntegrable (l-2*δ) (l-δ))
    ((clipSlope_continuous l δ).intervalIntegrable (l-δ) t),hI,add_zero]

lemma softMin_middle_bounds {l δ t:ℝ} (hδ:0<δ) (ht1:l-2*δ≤ t) (ht2:t≤ l-δ):
    l-2*δ≤ softMin l δ t ∧ softMin l δ t≤ t := by
  unfold softMin
  have h1:0≤∫ s in (l-2*δ)..t,clipSlope l δ s:=
    intervalIntegral.integral_nonneg ht1 (fun _ _=>clipSlope_nonneg _ _ _)
  have h2:∫ s in (l-2*δ)..t,clipSlope l δ s≤∫ _s in (l-2*δ)..t,1:=by
    apply intervalIntegral.integral_mono_on ht1 ((clipSlope_continuous l δ).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
    intro s hs
    exact clipSlope_le_one _ _ _
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at h2
  exact ⟨by linarith,by linarith⟩

theorem softMin_uniform_error {l δ:ℝ} (hδ:0<δ) (t:ℝ):
    |softMin l δ t-min t l|≤2*δ := by
  by_cases h1:t≤ l-2*δ
  · rw [softMin_eq_below hδ h1,min_eq_left (by linarith),sub_self,abs_zero]
    linarith
  · by_cases h2:t≤ l-δ
    · obtain ⟨hl,hu⟩:=softMin_middle_bounds hδ (le_of_not_ge h1) h2
      rw [min_eq_left (by linarith),abs_le]
      constructor <;> linarith
    · rw [softMin_eq_above hδ (le_of_not_ge h2)]
      obtain ⟨hl,hu⟩:=softMin_middle_bounds hδ (by linarith: l-2*δ≤ l-δ) le_rfl
      rw [abs_le]
      constructor
      · have H:min t l≤ l:=min_le_right _ _
        linarith
      · have H:l-δ ≤ min t l:=le_min (by linarith) (by linarith)
        linarith

end
end R136

end

/-! ## R136.BVDistributionLimit -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1100000

lemma test_derivative_bounded {d:ℕ} (φ:BVSpace d→ℝ)
    (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    ∃ B:ℝ,0≤ B ∧ ∀ x,‖fderiv ℝ φ x v‖≤ B := by
  have hc:Continuous (fun x=>fderiv ℝ φ x v):=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  obtain ⟨B,hB⟩:=(hK.fderiv_apply ℝ v).exists_bound_of_continuous hc
  exact ⟨max 0 B,le_max_left _ _,fun x=>(hB x).trans (le_max_right _ _)⟩

lemma distribution_test_product_integrable {d:ℕ} {f:BVSpace d→ℝ}
    (hf:Integrable f volume) (φ:BVSpace d→ℝ)
    (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    Integrable (fun x=>f x*fderiv ℝ φ x v) volume := by
  obtain ⟨B,hB,hb⟩:=test_derivative_bounded φ hφ hK v
  have hc:Continuous (fun x=>fderiv ℝ φ x v):=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  apply (hf.norm.mul_const B).mono' (hf.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  change ‖f x*fderiv ℝ φ x v‖ ≤ ‖f x‖*B
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)

theorem distribution_test_continuous_L1 {d:ℕ} {f:BVSpace d→ℝ} {fseq:ℕ→BVSpace d→ℝ}
    (hf:Integrable f volume) (hseq:∀ n,Integrable (fseq n) volume)
    (hL1:Tendsto (fun n=>∫ x,‖fseq n x-f x‖ ∂volume) atTop (𝓝 0))
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ)
    (v:BVSpace d):
    Tendsto (fun n=>∫ x,fseq n x*fderiv ℝ φ x v ∂volume) atTop
      (𝓝 (∫ x,f x*fderiv ℝ φ x v ∂volume)) := by
  obtain ⟨B,hB,hb⟩:=test_derivative_bounded φ hφ hK v
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _=>norm_nonneg _) (g:=fun n=>B*(∫ x,‖fseq n x-f x‖ ∂volume))
  · intro n
    rw [←integral_sub (distribution_test_product_integrable (hseq n) φ hφ hK v)
      (distribution_test_product_integrable hf φ hφ hK v)]
    simp_rw [←sub_mul]
    exact (norm_integral_le_integral_norm _).trans (by
      rw [←integral_const_mul]
      apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _)
        (((hseq n).sub hf).norm.const_mul B)
      apply Eventually.of_forall
      intro x
      change ‖(fseq n x-f x)*fderiv ℝ φ x v‖≤ B*‖fseq n x-f x‖
      rw [norm_mul,mul_comm B]
      exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))
  · simpa using (tendsto_const_nhds (x:=B)).mul hL1

/-- If the distributional test actions of a true L1-convergent sequence are
bounded in magnitude by a vanishing scalar times a test-dependent constant,
the limiting function has exactly zero distributional gradient on D. -/
theorem distribution_zero_of_vanishing_test_actions {d:ℕ} {D:Set (BVSpace d)}
    {f:BVSpace d→ℝ} {fseq:ℕ→BVSpace d→ℝ}
    (hf:Integrable f volume) (hseq:∀ n,Integrable (fseq n) volume)
    (hL1:Tendsto (fun n=>∫ x,‖fseq n x-f x‖ ∂volume) atTop (𝓝 0))
    (ε:ℕ→ℝ) (hε:Tendsto ε atTop (𝓝 0))
    (hbound:∀ (φ:BVSpace d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→tsupport φ⊆D→
      ∀ v:BVSpace d,∃ B:ℝ,0≤ B ∧ ∀ n,‖∫ x,fseq n x*fderiv ℝ φ x v ∂volume‖≤ B*ε n):
    zeroDistributionOn D f := by
  intro φ hφ hK hD v
  obtain ⟨B,hB,hb⟩:=hbound φ hφ hK hD v
  have H:=distribution_test_continuous_L1 hf hseq hL1 φ hφ hK v
  have H0:Tendsto (fun n=>∫ x,fseq n x*fderiv ℝ φ x v ∂volume) atTop (𝓝 0):=
    squeeze_zero_norm hb (by simpa using (tendsto_const_nhds (x:=B)).mul hε)
  exact tendsto_nhds_unique H H0

end
end R136

end

/-! ## R136.SmoothTestIBP -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1000000

lemma mollification_contDiff {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (n:ℕ):
    ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (mollification u n) :=
  (shrinkingBump d n).hasCompactSupport_normed.contDiff_convolution_right (lsmul ℝ ℝ) hu
    ((shrinkingBump d n).contDiff_normed (μ:=volume))

lemma continuous_mul_compact_integrable {d:ℕ} {f g:BVSpace d→ℝ}
    (hf:Continuous f) (hg:Continuous g) (hK:HasCompactSupport g):
    Integrable (fun x=>f x*g x) volume := by
  apply (hf.mul hg).integrable_of_hasCompactSupport
  exact hK.mul_left

lemma smooth_test_ibp {d:ℕ} {f φ:BVSpace d→ℝ} (hf:ContDiff ℝ 1 f)
    (hφ:ContDiff ℝ 1 φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    (∫ x,f x*fderiv ℝ φ x v) = -(∫ x,fderiv ℝ f x v*φ x) := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume)
  · exact continuous_mul_compact_integrable ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const) hφ.continuous hK
  · exact continuous_mul_compact_integrable hf.continuous ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const) (hK.fderiv_apply ℝ v)
  · exact continuous_mul_compact_integrable hf.continuous hφ.continuous hK
  · intro x hx; exact hf.differentiable (by norm_num) x
  · intro x hx; exact hφ.differentiable (by norm_num) x

lemma local_test_product_integrable {d:ℕ} {f:BVSpace d→ℝ} (hf:LocallyIntegrable f volume)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ 1 φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    Integrable (fun x=>f x*fderiv ℝ φ x v) volume := by
  simpa only [smul_eq_mul,mul_comm] using hf.integrable_smul_left_of_hasCompactSupport
    ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const) (hK.fderiv_apply ℝ v)

lemma local_test_continuous_L1 {d:ℕ} {f:BVSpace d→ℝ} {fs:ℕ→BVSpace d→ℝ}
    (hf:LocallyIntegrable f volume) (hfs:∀ n,LocallyIntegrable (fs n) volume)
    (hL1:∀ n,Integrable (fun x=>fs n x-f x) volume)
    (hT:Tendsto (fun n=>∫ x,‖fs n x-f x‖ ∂volume) atTop (𝓝 0))
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    Tendsto (fun n=>∫ x,fs n x*fderiv ℝ φ x v) atTop (𝓝 (∫ x,f x*fderiv ℝ φ x v)) := by
  obtain ⟨B,hB,hb⟩:=test_derivative_bounded φ hφ hK v
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _=>norm_nonneg _) (g:=fun n=>B*(∫ x,‖fs n x-f x‖ ∂volume))
  · intro n
    rw [←integral_sub (local_test_product_integrable (hfs n) φ (hφ.of_le (by norm_num)) hK v)
      (local_test_product_integrable hf φ (hφ.of_le (by norm_num)) hK v)]
    simp_rw [←sub_mul]
    exact (norm_integral_le_integral_norm _).trans (by
      rw [←integral_const_mul]
      apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _)
        ((hL1 n).norm.const_mul B)
      apply Eventually.of_forall
      intro x
      change ‖(fs n x-f x)*fderiv ℝ φ x v‖≤ B*‖fs n x-f x‖
      rw [norm_mul,mul_comm B]
      exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))
  · simpa using (tendsto_const_nhds (x:=B)).mul hT
end
end R136

end

/-! ## R136.TruncationKernel -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1500000

lemma normedBump_shift_integral {d:ℕ} (n:ℕ) (y:BVSpace d):
    (∫⁻ x,ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y)))=1 := by
  let φ:=shrinkingBump d n
  have hm:Measurable (φ.normed (volume:Measure (BVSpace d))):=(φ.contDiff_normed (μ:=volume) (n:=0)).continuous.measurable
  rw [(measurePreserving_sub_right volume y).lintegral_comp hm.ennreal_ofReal,
    ←ofReal_integral_eq_lintegral_ofReal ((φ.contDiff_normed (μ:=volume) (n:=0)).continuous.integrable_of_hasCompactSupport (φ.hasCompactSupport_normed (μ:=volume)))
    (Eventually.of_forall (φ.nonneg_normed (μ:=volume))),φ.integral_normed,ENNReal.ofReal_one]

def truncKernel {d:ℕ} (u φ:BVSpace d→ℝ) (l δ:ℝ) (n:ℕ) (y:BVSpace d):ℝ≥0∞:=
  ∫⁻ x,ENNReal.ofReal (clipSlope l δ (mollification u n x))*ENNReal.ofReal |φ x| *
    ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y))

lemma truncKernel_measurable {d:ℕ} {u φ:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (hφ:Continuous φ) (l δ:ℝ) (n:ℕ):
    Measurable (truncKernel u φ l δ n) := by
  have h:Measurable (fun z:BVSpace d×BVSpace d=>ENNReal.ofReal (clipSlope l δ (mollification u n z.2))*
      ENNReal.ofReal |φ z.2| *ENNReal.ofReal ((shrinkingBump d n).normed volume (z.2-z.1))) := by
    exact (((clipSlope_continuous l δ).comp (mollification_contDiff hu n).continuous).measurable.comp measurable_snd).ennreal_ofReal.mul
      ((hφ.measurable.comp measurable_snd).abs.ennreal_ofReal) |>.mul
      ((((shrinkingBump d n).contDiff_normed (μ:=volume) (n:=0)).continuous.measurable.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal)
  exact h.lintegral_prod_right

lemma truncKernel_bound {d:ℕ} (u φ:BVSpace d→ℝ) {B:ℝ} (hb:∀ x,|φ x| ≤ B)
    (l δ:ℝ) (n:ℕ) (y:BVSpace d):truncKernel u φ l δ n y ≤ ENNReal.ofReal B:=by
  unfold truncKernel
  calc
    _ ≤ ∫⁻ x,ENNReal.ofReal B*ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y)) :=by
      apply lintegral_mono
      intro x
      apply mul_le_mul_left
      calc
        _ ≤ ENNReal.ofReal 1*ENNReal.ofReal B:=mul_le_mul' (ENNReal.ofReal_le_ofReal (clipSlope_le_one _ _ _)) (ENNReal.ofReal_le_ofReal (hb x))
        _=_:=by simp
    _=_:=by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,normedBump_shift_integral,mul_one]

lemma truncKernel_eventually_zero_good {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (φ:BVSpace d→ℝ) {l δ L:ℝ} (hδ:0<δ) (hL:l ≤ L)
    (y:BVSpace d) (hy:strongApproxValue u y L):
    ∀ᶠ n:ℕ in atTop,truncKernel u φ l δ n y=0 :=by
  filter_upwards [mollification_uniform_at_strongApproxValue hu y L hy hδ] with n hn
  unfold truncKernel
  have heq:(fun x:BVSpace d=>ENNReal.ofReal (clipSlope l δ (mollification u n x))*ENNReal.ofReal |φ x| *
      ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y)))=0 :=by
    funext x
    by_cases hx:dist x y ≤ (shrinkingBump d n).rOut
    · have H:=hn x hx
      have ht:l-δ ≤ mollification u n x:=by
        have H': -δ< mollification u n x-L:=(abs_lt.mp H).1
        linarith
      simp [clipSlope_above hδ ht]
    · have hker:(shrinkingBump d n).normed volume (x-y)=0 :=by
        by_contra H
        have H':x-y∈Function.support ((shrinkingBump d n).normed volume):=H
        rw [(shrinkingBump d n).support_normed_eq,mem_ball,dist_zero_right,←dist_eq_norm] at H'
        exact hx H'.le
      simp [hker]
  rw [heq]
  exact lintegral_zero_fun

lemma truncKernel_eventually_zero_outside {d:ℕ} (u φ:BVSpace d→ℝ) (l δ:ℝ)
    (y:BVSpace d) (hy:y∉tsupport φ):
    ∀ᶠ n:ℕ in atTop,truncKernel u φ l δ n y=0 :=by
  obtain ⟨ε,hε,hsub⟩:=Metric.isOpen_iff.mp (isClosed_tsupport φ).isOpen_compl y hy
  filter_upwards [(shrinkingBump_radius_tends d).eventually (Iio_mem_nhds hε)] with n hn
  unfold truncKernel
  have heq:(fun x:BVSpace d=>ENNReal.ofReal (clipSlope l δ (mollification u n x))*ENNReal.ofReal |φ x| *
      ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y)))=0 :=by
    funext x
    by_cases hx:dist x y ≤ (shrinkingBump d n).rOut
    · have H:x∉tsupport φ:=hsub (by exact hx.trans_lt hn)
      simp [image_eq_zero_of_notMem_tsupport H]
    · have hker:(shrinkingBump d n).normed volume (x-y)=0 :=by
        by_contra H
        have H':x-y∈Function.support ((shrinkingBump d n).normed volume):=H
        rw [(shrinkingBump d n).support_normed_eq,mem_ball,dist_zero_right,←dist_eq_norm] at H'
        exact hx H'.le
      simp [hker]
  rw [heq]
  exact lintegral_zero_fun

lemma truncKernel_good_integral_zero {d:ℕ} [Nonempty (Fin d)] {u φ:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (hφ:Continuous φ) {B l δ:ℝ} (hb:∀ x,|φ x| ≤ B)
    (hδ:0<δ) (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] {D A:Set (BVSpace d)}
    (hD:MeasurableSet D) (hA:MeasurableSet A) (hs:tsupport φ⊆D)
    (hgood:∀ y∈A,∃ L:ℝ,l ≤ L ∧ strongApproxValue u y L):
    Tendsto (fun n=>∫⁻ y in (D\A)ᶜ,truncKernel u φ l δ n y ∂μ) atTop (𝓝 0) :=by
  have H:=tendsto_lintegral_of_dominated_convergence (μ:=μ.restrict (D\A)ᶜ)
    (fun _=>ENNReal.ofReal B) (fun n=>truncKernel_measurable hu hφ l δ n)
    (fun n=>Eventually.of_forall (truncKernel_bound u φ hb l δ n))
    (by rw [lintegral_const]; exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne) (f:=fun _=>0) ?_
  · simpa using H
  · filter_upwards [ae_restrict_mem (hD.diff hA).compl] with y hy
    have E:∀ᶠ n:ℕ in atTop,truncKernel u φ l δ n y=0 :=by
      by_cases h:y∈D
      · have h':y∈A:= by
          by_contra hn
          exact hy ⟨h,hn⟩
        obtain ⟨L,hL,hap⟩:=hgood y h'
        exact truncKernel_eventually_zero_good hu φ hδ hL y hap
      · exact truncKernel_eventually_zero_outside u φ l δ y (fun ht=>h (hs ht))
    exact tendsto_const_nhds.congr' (E.mono fun _ hn=>hn.symm)

end
end R136

end

/-! ## R136.BVLocalTranslation -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1700000

lemma smoothKernel_ball_integral {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u)
    (n:ℕ) (c:BVSpace d) {r R:ℝ} (hR:r+(shrinkingBump d n).rOut  ≤  R):
    (∫⁻ x in ball c r,smoothKernel G n x)  ≤  G.mass (ball c R):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let φ:=shrinkingBump d n
  unfold smoothKernel
  have hm:Measurable (fun z:BVSpace d×BVSpace d=>ENNReal.ofReal (φ.normed volume (z.1-z.2))):=
    (((φ.contDiff_normed (μ:=volume) (n:=0)).continuous.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have H(y:BVSpace d):(∫⁻ x in ball c r,ENNReal.ofReal (φ.normed volume (x-y)))  ≤  (ball c R).indicator (fun _=>1) y:=by
    by_cases hy:y∈ball c R
    · rw [indicator_of_mem hy]
      exact (lintegral_mono' (Measure.restrict_le_self) (le_refl _)).trans_eq (normedBump_shift_integral n y)
    · rw [indicator_of_notMem hy]
      apply le_of_eq
      have Hz:∀ᵐ x ∂volume.restrict (ball c r),ENNReal.ofReal (φ.normed volume (x-y))=0 :=by
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=c) (ε:=r))] with x hx
        have hker:φ.normed volume (x-y)=0 :=by
          by_contra hn
          have H':x-y∈Function.support (φ.normed volume):=hn
          rw [φ.support_normed_eq,mem_ball,dist_zero_right,←dist_eq_norm,dist_comm] at H'
          apply hy
          exact (dist_triangle y x c).trans_lt (by linarith [show dist x c< r from hx,show r+φ.rOut  ≤  R from hR])
        simp [hker]
      exact (lintegral_congr_ae Hz).trans lintegral_zero
  exact (lintegral_mono H).trans_eq (by rw [lintegral_indicator measurableSet_ball];simp)

/-- Starting points and their translates both remain in the same ball. -/
def translationDomain {d:ℕ} (c v:BVSpace d) (r:ℝ):Set (BVSpace d):=
  ball c r ∩ (fun x=>x+v) ⁻¹' (ball c r)

lemma translationDomain_measurable {d:ℕ} (c v:BVSpace d) (r:ℝ):MeasurableSet (translationDomain c v r):=
  measurableSet_ball.inter (measurableSet_ball.preimage (measurable_id.add measurable_const))

lemma translationDomain_segment {d:ℕ} (c v:BVSpace d) (r:ℝ) {x:BVSpace d} (hx:x∈translationDomain c v r)
    {t:ℝ} (ht:t∈Icc (0:ℝ) 1): x+t•v∈ball c r:=by
  have H: (1-t)•x+t•(x+v)∈ball c r:= (convex_ball c r) hx.1 hx.2 (by linarith [ht.2]) ht.1 (by ring)
  rw [smul_add,←add_assoc,←add_smul,sub_add_cancel,one_smul] at H
  exact H

lemma smooth_translation_local {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ) (c v:BVSpace d) {r R:ℝ}
    (hR:r+(shrinkingBump d n).rOut  ≤  R):
    (∫⁻ x in translationDomain c v r,ENNReal.ofReal |mollification u n (x+v)-mollification u n x|)  ≤ 
      ENNReal.ofReal ‖v‖*G.mass (ball c R) :=by
  let D:=translationDomain c v r
  calc
    _ ≤ ∫⁻ x in D,∫⁻ t in Ioc (0:ℝ) 1,ENNReal.ofReal ‖v‖*smoothKernel G n (x+t•v):=
      lintegral_mono fun x=>smooth_pointwise_translation hu G n x v
    _=∫⁻ t in Ioc (0:ℝ) 1,∫⁻ x in D,ENNReal.ofReal ‖v‖*smoothKernel G n (x+t•v):=by
      apply lintegral_lintegral_swap
      exact (measurable_const.mul ((smoothKernel_measurable G n).comp
        (measurable_fst.add (measurable_snd.smul measurable_const)))).aemeasurable
    _ ≤ ∫⁻ t in Ioc (0:ℝ) 1,ENNReal.ofReal ‖v‖*G.mass (ball c R) :=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply mul_le_mul_right
      have hM:Measurable (smoothKernel G n):=smoothKernel_measurable G n
      have hD:MeasurableSet D:=translationDomain_measurable c v r
      have hsub:D⊆(fun x:BVSpace d=>x+t•v) ⁻¹' ball c r:=
        fun _ hx=>translationDomain_segment c v r hx ⟨ht.1.le,ht.2⟩
      calc
        _ ≤ ∫⁻ x in (fun x:BVSpace d=>x+t•v) ⁻¹' ball c r,smoothKernel G n (x+t•v):=
          lintegral_mono' (Measure.restrict_mono hsub (le_refl _)) (le_refl _)
        _=∫⁻ x in ball c r,smoothKernel G n x:=by
          have hP:MeasurableSet ((fun x:BVSpace d=>x+t•v) ⁻¹' ball c r):=measurableSet_ball.preimage (measurable_id.add measurable_const)
          rw [←lintegral_indicator hP,←lintegral_indicator measurableSet_ball]
          have eq:(fun x:BVSpace d=>((fun x:BVSpace d=>x+t•v) ⁻¹' ball c r).indicator
            (fun x=>smoothKernel G n (x+t•v)) x)=fun x=>((ball c r).indicator (smoothKernel G n)) (x+t•v):=by
            funext x
            by_cases hx:x+t•v∈ball c r
            · rw [indicator_of_mem (show x∈(fun x:BVSpace d=>x+t•v) ⁻¹' ball c r from hx),indicator_of_mem hx]
            · rw [indicator_of_notMem (show x∉(fun x:BVSpace d=>x+t•v) ⁻¹' ball c r from hx),indicator_of_notMem hx]
          rw [eq]
          exact (measurePreserving_add_right volume (t•v)).lintegral_comp (hM.indicator measurableSet_ball)
        _ ≤ _:=smoothKernel_ball_integral G n c hR
    _=_:=by rw [setLIntegral_const,Real.volume_Ioc];simp

/-- Local translation bound with outer radius R (open ball). -/
theorem bv_translation_local {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c v:BVSpace d) {r R:ℝ} (hR:r< R):
    (∫⁻ x in translationDomain c v r,ENNReal.ofReal |u (x+v)-u x|) ≤ ENNReal.ofReal ‖v‖*G.mass (ball c R) :=by
  let F:ℕ→BVSpace d→ℝ≥0∞:=fun n x=>ENNReal.ofReal |mollification u n (x+v)-mollification u n x|
  have hm(n:ℕ):Measurable (F n):=by
    exact (((mollification_continuous hu n).comp (continuous_id.add continuous_const)).sub
      (mollification_continuous hu n)).abs.measurable.ennreal_ofReal
  have ha:=mollification_ae_tends hu
  have ha':∀ᵐ x ∂volume,Tendsto (fun n=>mollification u n (x+v)) atTop (𝓝 (u (x+v))) :=
    (measurePreserving_add_right volume v).quasiMeasurePreserving.ae ha
  have hlim:∀ᵐ x ∂volume,liminf (fun n=>F n x) atTop=ENNReal.ofReal |u (x+v)-u x| :=by
    filter_upwards [ha,ha'] with x hx hx'
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx'.sub hx).abs).liminf_eq
  have hlim':(fun x=>liminf (fun n=>F n x) atTop)=ᵐ[volume.restrict (translationDomain c v r)]fun x=>ENNReal.ofReal |u (x+v)-u x| :=ae_restrict_of_ae hlim
  have hSmall:∀ᶠ n:ℕ in atTop,r+(shrinkingBump d n).rOut  ≤  R:=by
    filter_upwards [(shrinkingBump_radius_tends d).eventually (Iio_mem_nhds (by linarith:0< R-r))] with n hn
    linarith
  calc
    _ = ∫⁻ x in translationDomain c v r,liminf (fun n=>F n x) atTop :=lintegral_congr_ae hlim'.symm
    _  ≤  liminf (fun n=>∫⁻ x in translationDomain c v r,F n x) atTop :=lintegral_liminf_le hm
    _  ≤  _:=liminf_le_of_le (h:=fun b hb=>by
      obtain ⟨n,hn,hs⟩:=(hb.and hSmall).exists
      exact hn.trans (smooth_translation_local hu G n c v hs))

end
end R136

end

/-! ## R136.BVPoincarePair -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1500000

lemma ball_pair_integral {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r R:ℝ} (hr:0< r) (hR:r< R):
    (∫⁻ x in ball c r,∫⁻ y in ball c r,ENNReal.ofReal |u y-u x|) ≤
      volume (ball (0:BVSpace d) (2*r)) * (ENNReal.ofReal (2*r)*G.mass (ball c R)):=by
  let B:=ball c r
  let E:=fun z:BVSpace d×BVSpace d=>ENNReal.ofReal |u (z.1+z.2)-u z.1|
  have hq:QuasiMeasurePreserving (fun z:BVSpace d×BVSpace d=>z.1+z.2)
      ((volume:Measure (BVSpace d)).prod volume) (volume:Measure (BVSpace d)):=
    quasiMeasurePreserving_fst.comp (measurePreserving_add_prod volume volume).quasiMeasurePreserving
  have hE:AEMeasurable E (volume.prod volume):=
    ((hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving hq).sub
      (hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_fst)).abs.ennreal_ofReal
  have hB:MeasurableSet B:=measurableSet_ball
  let K:Set (BVSpace d×BVSpace d):={z|z.1∈B ∧ z.1+z.2∈B}
  have hK:MeasurableSet K:=(hB.preimage measurable_fst).inter (hB.preimage (measurable_fst.add measurable_snd))
  have hfun:AEMeasurable (K.indicator E) (volume.prod volume):=hE.indicator hK
  have eq1(x:BVSpace d):(∫⁻ y in B,ENNReal.ofReal |u y-u x|)=
      (∫⁻ v in (fun v:BVSpace d=>x+v) ⁻¹' B,ENNReal.ofReal |u (x+v)-u x|):=by
    have hP:MeasurableSet ((fun v:BVSpace d=>x+v) ⁻¹' B):=hB.preimage (measurable_const.add measurable_id)
    rw [←lintegral_indicator hB,←lintegral_indicator hP]
    let f:=B.indicator (fun y:BVSpace d=>ENNReal.ofReal |u y-u x|)
    have hm:AEMeasurable f volume:=((hu.aestronglyMeasurable.aemeasurable.sub aemeasurable_const).abs.ennreal_ofReal).indicator hB
    have hf:(fun v:BVSpace d=>((fun v:BVSpace d=>x+v) ⁻¹' B).indicator (fun v=>ENNReal.ofReal |u (x+v)-u x|) v)=f ∘ (fun v=>x+v):=by
      funext v
      change ((fun v:BVSpace d=>x+v) ⁻¹' B).indicator (fun v=>ENNReal.ofReal |u (x+v)-u x|) v=B.indicator (fun y=>ENNReal.ofReal |u y-u x|) (x+v)
      by_cases hv:x+v∈B
      · rw [indicator_of_mem (show v∈(fun v:BVSpace d=>x+v) ⁻¹' B from hv),indicator_of_mem hv]
      · rw [indicator_of_notMem (show v∉(fun v:BVSpace d=>x+v) ⁻¹' B from hv),indicator_of_notMem hv]
    rw [hf]
    exact ((measurePreserving_add_left volume x).lintegral_comp_emb (MeasurableEquiv.addLeft x).measurableEmbedding f).symm
  calc
    _=∫⁻ x in B,∫⁻ v in (fun v:BVSpace d=>x+v) ⁻¹' B,E (x,v):=by
      apply lintegral_congr
      exact eq1
    _=∫⁻ x,∫⁻ v,K.indicator E (x,v):=by
      rw [←lintegral_indicator hB]
      apply lintegral_congr
      intro x
      have hP:MeasurableSet ((fun v:BVSpace d=>x+v) ⁻¹' B):=hB.preimage (measurable_const.add measurable_id)
      by_cases hx:x∈B
      · rw [indicator_of_mem hx,←lintegral_indicator hP]
        apply lintegral_congr
        intro v
        by_cases hv:x+v∈B
        · rw [indicator_of_mem (show v∈(fun v:BVSpace d=>x+v) ⁻¹' B from hv),indicator_of_mem (show (x,v)∈K from ⟨hx,hv⟩)]
        · rw [indicator_of_notMem (show v∉(fun v:BVSpace d=>x+v) ⁻¹' B from hv),indicator_of_notMem (show (x,v)∉K from fun h=>hv h.2)]
      · rw [indicator_of_notMem hx]
        have H:(fun v:BVSpace d=>K.indicator E (x,v))=fun _=>0:=by
          funext v;rw [indicator_of_notMem (show (x,v)∉K from fun h=>hx h.1)]
        rw [H,lintegral_zero]
    _=∫⁻ v,∫⁻ x,K.indicator E (x,v):=lintegral_lintegral_swap hfun
    _=∫⁻ v,∫⁻ x in translationDomain c v r,ENNReal.ofReal |u (x+v)-u x|:=by
      apply lintegral_congr
      intro v
      rw [←lintegral_indicator (translationDomain_measurable c v r)]
      apply lintegral_congr
      intro x
      by_cases hx:x∈translationDomain c v r
      · rw [indicator_of_mem hx,indicator_of_mem (show (x,v)∈K from hx)]
      · rw [indicator_of_notMem hx,indicator_of_notMem (show (x,v)∉K from hx)]
    _≤∫⁻ v,(ball (0:BVSpace d) (2*r)).indicator (fun _=>ENNReal.ofReal (2*r)*G.mass (ball c R)) v:=by
      apply lintegral_mono
      intro v
      by_cases hv:v∈ball (0:BVSpace d) (2*r)
      · rw [indicator_of_mem hv]
        refine (bv_translation_local hu G c v hR).trans ?_
        apply mul_le_mul_left
        have H:‖v‖<2*r:=by simpa [mem_ball,dist_zero_right] using hv
        exact ENNReal.ofReal_le_ofReal H.le
      · rw [indicator_of_notMem hv]
        have hEmpty:translationDomain c v r=∅:=by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          apply hv
          rw [mem_ball,dist_zero_right]
          have hx1:dist x c< r:=hx.1
          have hx2:dist (x+v) c< r:=hx.2
          have H:=dist_triangle (x+v) c x
          rw [show dist (x+v) x=‖v‖ by rw [dist_eq_norm];congr 1;abel,dist_comm c x] at H
          linarith
        change (∫⁻ x in translationDomain c v r,ENNReal.ofReal |u (x+v)-u x|) ≤ 0
        rw [hEmpty,Measure.restrict_empty,lintegral_zero_measure]
    _=_:=by rw [lintegral_indicator measurableSet_ball,setLIntegral_const,mul_comm]

end
end R136

end

/-! ## R136.BVPoincare -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1700000

def realBallMean {d:ℕ} (u:BVSpace d→ℝ) (c:BVSpace d) (r:ℝ):ℝ:=
  (volume (ball c r)).toReal⁻¹*(∫ x in ball c r,u x)

lemma localIntegrable_ball {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (c:BVSpace d) (r:ℝ):
    IntegrableOn u (ball c r) volume :=
  (hu.integrableOn_isCompact (isCompact_closedBall c r)).mono_set ball_subset_closedBall

lemma mean_deviation_bound {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (c x:BVSpace d) {r:ℝ} (hr:0< r):
    ENNReal.ofReal |u x-realBallMean u c r| ≤ (volume (ball c r))⁻¹*(∫⁻ y in ball c r,ENNReal.ofReal |u y-u x|):=by
  let μ:=volume.restrict (ball c r)
  let v:ℝ≥0∞:=volume (ball c r)
  have hv0:v≠0:=(measure_ball_pos volume c hr).ne'
  have hvt:v≠⊤:=measure_ball_lt_top.ne
  have hv:0< v.toReal:=ENNReal.toReal_pos hv0 hvt
  letI:IsFiniteMeasure μ:=⟨by simpa [μ,v] using (measure_ball_lt_top (μ:=volume) (x:=c) (r:=r))⟩
  have hI:Integrable u μ:=localIntegrable_ball hu c r
  have hE:Integrable (fun y=>u y-u x) μ:=hI.sub (integrable_const _)
  have heq:realBallMean u c r-u x=v.toReal⁻¹*(∫ y,u y-u x ∂μ):=by
    rw [integral_sub hI (integrable_const _),integral_const,smul_eq_mul]
    simp only [μ,Measure.real_def,Measure.restrict_apply_univ]
    unfold realBallMean
    change v.toReal⁻¹*(∫ y,u y ∂μ)-u x=v.toReal⁻¹*((∫ y,u y ∂μ)-v.toReal*u x)
    field_simp [hv.ne']
  rw [abs_sub_comm,heq,abs_mul,abs_of_nonneg (inv_nonneg.mpr hv.le),ENNReal.ofReal_mul (inv_nonneg.mpr hv.le),ENNReal.ofReal_inv_of_pos hv,ENNReal.ofReal_toReal hvt]
  apply mul_le_mul_right
  rw [←Real.norm_eq_abs]
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hE.norm (Eventually.of_forall fun _=>norm_nonneg _)]
  simp only [Real.norm_eq_abs,μ]

/-- Genuine ball BV Poincaré estimate: the mean on the inner open ball is
used and the variation is measured on any strictly larger open ball. -/
theorem bv_poincare_ball {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (c:BVSpace d)
    {r R:ℝ} (hr:0< r) (hR:r< R):
    (∫⁻ x in ball c r,ENNReal.ofReal |u x-realBallMean u c r|) ≤
      (2:ℝ≥0∞)^d*ENNReal.ofReal (2*r)*G.mass (ball c R):=by
  let V:=volume (ball c r)
  have hV0:V≠0:=(measure_ball_pos volume c hr).ne'
  have hVt:V≠⊤:=measure_ball_lt_top.ne
  have hV:volume (ball (0:BVSpace d) (2*r))=(2:ℝ≥0∞)^d*V:=by
    unfold V
    rw [volume_ball_scale (0:BVSpace d) (by positivity:0<2*r),volume_ball_scale c hr,mul_pow,
      ENNReal.ofReal_mul (by positivity:0≤ (2:ℝ)^d),ENNReal.ofReal_pow (by norm_num:0≤ (2:ℝ)),ENNReal.ofReal_ofNat,mul_assoc]
  calc
    _≤ ∫⁻ x in ball c r,V⁻¹*(∫⁻ y in ball c r,ENNReal.ofReal |u y-u x|):=lintegral_mono (mean_deviation_bound hu c · hr)
    _=V⁻¹*(∫⁻ x in ball c r,∫⁻ y in ball c r,ENNReal.ofReal |u y-u x|):=
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hV0)
    _≤ V⁻¹*((2:ℝ≥0∞)^d*V*(ENNReal.ofReal (2*r)*G.mass (ball c R))):=by
      apply mul_le_mul_right
      rw [←hV]
      exact ball_pair_integral hu G c hr hR
    _=_:=by
      calc
        _=(V⁻¹*V)*((2:ℝ≥0∞)^d*ENNReal.ofReal (2*r)*G.mass (ball c R)):=by ac_rfl
        _=_:=by rw [ENNReal.inv_mul_cancel hV0 hVt,one_mul]

end
end R136

end

/-! ## R136.BVLocalApproximation -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1600000

/-- Approximate on a strictly smaller ball using only variation in the outer
ball; no global variation bound is needed for the estimate. -/
theorem bv_mollification_local_error {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ) (c:BVSpace d) {r R:ℝ}
    (hR:r+(shrinkingBump d n).rOut < R):
    (∫⁻ x in ball c r,ENNReal.ofReal |mollification u n x-u x|) ≤
      ENNReal.ofReal (shrinkingBump d n).rOut*G.mass (ball c R) :=by
  let φ:=shrinkingBump d n
  let k:=φ.normed (volume:Measure (BVSpace d))
  have hkC:Continuous k:=(φ.contDiff_normed (μ:=volume) (n:=0)).continuous
  have hkS:HasCompactSupport k:=φ.hasCompactSupport_normed (μ:=volume)
  have hkI:Integrable k volume:=hkC.integrable_of_hasCompactSupport hkS
  have hm:Measurable k:=hkC.measurable
  have hsub:QuasiMeasurePreserving (fun z:BVSpace d×BVSpace d=>z.1-z.2)
      ((volume:Measure (BVSpace d)).prod volume) (volume:Measure (BVSpace d)):=
    quasiMeasurePreserving_fst.comp (measurePreserving_sub_prod volume volume).quasiMeasurePreserving
  have hprod:AEMeasurable (fun z:BVSpace d×BVSpace d=>ENNReal.ofReal (k z.2)*
      ENNReal.ofReal |u (z.1-z.2)-u z.1|) (volume.prod volume) := by
    exact (hm.comp measurable_snd).ennreal_ofReal.aemeasurable.mul
      ((hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving hsub).sub
        (hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_fst)).abs.ennreal_ofReal
  have hprod':AEMeasurable (fun z:BVSpace d×BVSpace d=>ENNReal.ofReal (k z.2)*
      ENNReal.ofReal |u (z.1-z.2)-u z.1|) ((volume.restrict (ball c r)).prod volume):=by
    rw [Measure.restrict_prod_eq_prod_univ (μ:=volume) (ν:=volume) (ball c r)]
    exact hprod.mono_measure Measure.restrict_le_self
  calc
    _ ≤ ∫⁻ x in ball c r,∫⁻ y,ENNReal.ofReal (k y)*ENNReal.ofReal |u (x-y)-u x|:=lintegral_mono fun x=>mollification_error_bound_ae hu n x
    _=∫⁻ y,∫⁻ x in ball c r,ENNReal.ofReal (k y)*ENNReal.ofReal |u (x-y)-u x|:=lintegral_lintegral_swap hprod'
    _ ≤ ∫⁻ y,ENNReal.ofReal (k y)*(ENNReal.ofReal φ.rOut*G.mass (ball c R)):=by
      apply lintegral_mono
      intro y
      change (∫⁻ x in ball c r,ENNReal.ofReal (k y)*ENNReal.ofReal |u (x-y)-u x|) ≤ ENNReal.ofReal (k y)*(ENNReal.ofReal φ.rOut*G.mass (ball c R))
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      by_cases hy:y∈Function.support k
      · have hy':‖y‖<φ.rOut:=by
          change y∈Function.support (φ.normed volume) at hy
          rw [φ.support_normed_eq,mem_ball,dist_zero_right] at hy
          exact hy
        apply mul_le_mul_right
        have hB:ball c r⊆translationDomain c (-y) (r+φ.rOut):=by
          intro x hx
          refine ⟨?_,?_⟩
          · exact (show dist x c< r from hx).trans (lt_add_of_pos_right _ φ.rOut_pos)
          · change dist (x+ -y) c< r+φ.rOut
            have H:=dist_triangle (x+ -y) x c
            rw [show dist (x+ -y) x=‖y‖ by rw [dist_eq_norm,add_sub_cancel_left,norm_neg]] at H
            exact H.trans_lt (by linarith [show dist x c< r from hx])
        calc
          _ ≤ ∫⁻ x in translationDomain c (-y) (r+φ.rOut),ENNReal.ofReal |u (x-y)-u x|:=
            lintegral_mono' (Measure.restrict_mono hB (le_refl _)) (le_refl _)
          _ ≤ ENNReal.ofReal ‖y‖*G.mass (ball c R):=by
            simpa only [sub_eq_add_neg,norm_neg] using bv_translation_local hu G c (-y) hR
          _ ≤ _:=mul_le_mul_left (ENNReal.ofReal_le_ofReal hy'.le) _
      · have hky:k y=0:=by
          by_contra h
          exact hy h
        simp [hky]
    _ = _ := by
      rw [lintegral_mul_const _ hm.ennreal_ofReal,←ofReal_integral_eq_lintegral_ofReal hkI
        (Eventually.of_forall (φ.nonneg_normed (μ:=volume))),φ.integral_normed,ENNReal.ofReal_one,one_mul]

end
end R136

end

/-! ## R136.BVSmoothedCompact -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1800000

lemma mollification_eq_cutoff {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (c x:BVSpace d) (n:ℕ) {r s:ℝ} (hx:x∈closedBall c r) (hs:r+(shrinkingBump d n).rOut< s):
    mollification u n x=mollification ((ball c s).indicator u) n x :=by
  simp only [mollification,convolution_def]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change u y*(shrinkingBump d n).normed volume (x-y)=(ball c s).indicator u y*(shrinkingBump d n).normed volume (x-y)
  by_cases hy:y∈ball c s
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy]
    have hz:(shrinkingBump d n).normed volume (x-y)=0:=by
      by_contra h
      have H:x-y∈Function.support ((shrinkingBump d n).normed volume):=h
      rw [(shrinkingBump d n).support_normed_eq,mem_ball,dist_zero_right,←dist_eq_norm,dist_comm] at H
      apply hy
      exact (dist_triangle y x c).trans_lt (by linarith [show dist x c ≤ r from hx])
    simp [hz]

lemma normalized_bump_bounds (d n:ℕ):∃ K L:ℝ,0 ≤ K ∧ 0 ≤ L ∧
    (∀ y:BVSpace d,‖(shrinkingBump d n).normed volume y‖ ≤ K) ∧
    (∀ x y:BVSpace d,‖(shrinkingBump d n).normed volume x-(shrinkingBump d n).normed volume y‖ ≤ L*dist x y):=by
  let φ:=shrinkingBump d n
  let k:=φ.normed (volume:Measure (BVSpace d))
  have hc:ContDiff ℝ 1 k:=φ.contDiff_normed (μ:=volume)
  have hK:HasCompactSupport k:=φ.hasCompactSupport_normed (μ:=volume)
  obtain ⟨K,hk⟩:=hK.exists_bound_of_continuous hc.continuous
  obtain ⟨L,hl⟩:=(hK.fderiv ℝ).exists_bound_of_continuous (hc.continuous_fderiv (by norm_num))
  let L':ℝ≥0:=⟨max L 0,le_max_right _ _⟩
  have hLip:LipschitzWith L' k:=by
    apply lipschitzWith_of_nnnorm_fderiv_le (hc.differentiable (by norm_num))
    intro x
    exact_mod_cast (hl x).trans (le_max_left _ _)
  refine ⟨max K 0,L',le_max_right _ _,L'.coe_nonneg,fun y=>(hk y).trans (le_max_left _ _),?_⟩
  intro x y
  simpa [Real.dist_eq,Real.norm_eq_abs] using hLip.dist_le_mul x y

lemma integral_mollification_bound {d:ℕ} {g:BVSpace d→ℝ} (hg:Integrable g volume)
    (n:ℕ) {K:ℝ} (hK:∀ y:BVSpace d,‖(shrinkingBump d n).normed volume y‖ ≤ K) (x:BVSpace d):
    ‖mollification g n x‖ ≤ K*(∫ y,‖g y‖) :=by
  let k:BVSpace d→ℝ:=(shrinkingBump d n).normed volume
  simp only [mollification,convolution_def]
  change ‖∫ y,g y*k (x-y)‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) (hg.norm.const_mul K)
  apply Eventually.of_forall
  intro y
  change ‖g y*k (x-y)‖ ≤ K*‖g y‖
  rw [norm_mul,mul_comm K]
  exact mul_le_mul_of_nonneg_left (hK _) (norm_nonneg _)

lemma integral_mollification_lip {d:ℕ} {g:BVSpace d→ℝ} (hg:Integrable g volume)
    (n:ℕ) {L:ℝ} (hL:∀ x y:BVSpace d,‖(shrinkingBump d n).normed volume x-(shrinkingBump d n).normed volume y‖ ≤ L*dist x y) (x z:BVSpace d):
    ‖mollification g n x-mollification g n z‖ ≤ L*(∫ y,‖g y‖)*dist x z :=by
  let φ:=shrinkingBump d n
  let k:BVSpace d→ℝ:=φ.normed volume
  have hkC:Continuous k:=(φ.contDiff_normed (μ:=volume) (n:=0)).continuous
  have hkS:HasCompactSupport k:=φ.hasCompactSupport_normed (μ:=volume)
  have hI(w:BVSpace d):Integrable (fun y=>g y*k (w-y)) volume:=hkS.convolutionExists_right (lsmul ℝ ℝ) hg.locallyIntegrable hkC w
  simp only [mollification,convolution_def]
  change ‖(∫ y,g y*k (x-y))-(∫ y,g y*k (z-y))‖ ≤ _
  rw [←integral_sub (hI x) (hI z)]
  simp_rw [←mul_sub]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [mul_comm L, mul_assoc,←integral_mul_const]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) (hg.norm.mul_const _)
  apply Eventually.of_forall
  intro y
  change ‖g y*(k (x-y)-k (z-y))‖ ≤ ‖g y‖*(L*dist x z)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (hL (x-y) (z-y)).trans_eq (by rw [dist_sub_right])

/-- Uniform value and Lipschitz bounds on an inner closed ball at a fixed
positive smoothing radius, from an outer L¹ bound only. -/
theorem local_mollification_uniform_bounds {d:ℕ} (us:ℕ→BVSpace d→ℝ)
    (hu:∀ j,LocallyIntegrable (us j) volume) (c:BVSpace d) (n:ℕ) {r s M:ℝ}
    (hs:r+(shrinkingBump d n).rOut< s) (hM:0 ≤ M)
    (hBound:∀ j,(∫ y in ball c s,‖us j y‖) ≤ M):
    ∃ K L:ℝ,0 ≤ K ∧ 0 ≤ L ∧
      (∀ j x, x∈closedBall c r→‖mollification (us j) n x‖ ≤ K) ∧
      (∀ j x z,x∈closedBall c r→z∈closedBall c r→‖mollification (us j) n x-mollification (us j) n z‖ ≤ L*dist x z):=by
  obtain ⟨K,L,hK,hL,hKB,hLB⟩:=normalized_bump_bounds d n
  have hI(j:ℕ):Integrable ((ball c s).indicator (us j)) volume:=
    (integrable_indicator_iff measurableSet_ball).mpr (localIntegrable_ball (hu j) c s)
  have hN(j:ℕ):(∫ y,‖((ball c s).indicator (us j)) y‖) ≤ M:=by
    rw [show (fun y=>‖((ball c s).indicator (us j)) y‖)=(ball c s).indicator (fun y=>‖us j y‖) by
      funext y;by_cases hy:y∈ball c s <;> simp [hy],integral_indicator measurableSet_ball]
    exact hBound j
  refine ⟨K*M,L*M,mul_nonneg hK hM,mul_nonneg hL hM,?_,?_⟩
  · intro j x hx
    rw [mollification_eq_cutoff (hu j) c x n hx hs]
    exact (integral_mollification_bound (hI j) n hKB x).trans (mul_le_mul_of_nonneg_left (hN j) hK)
  · intro j x z hx hz
    rw [mollification_eq_cutoff (hu j) c x n hx hs,mollification_eq_cutoff (hu j) c z n hz hs]
    exact (integral_mollification_lip (hI j) n hLB x z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hN j) hL) (dist_nonneg))

end
end R136

end

/-! ## R136.BVFiniteSmoothedNet -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Uniform approximation at a fixed mollification scale by finitely many
members of the same smoothed family on the inner closed ball. -/
theorem molllification_finite_net {d:ℕ} (us:ℕ→BVSpace d→ℝ)
    (hu:∀ j,LocallyIntegrable (us j) volume) (c:BVSpace d) (n:ℕ) {r s M:ℝ}
    (hs:r+(shrinkingBump d n).rOut< s) (hM:0 ≤ M)
    (hBound:∀ j,(∫ y in ball c s,‖us j y‖) ≤ M) {ε:ℝ} (hε:0<ε):
    ∃ J:Set ℕ,J.Finite ∧ ∀ j,∃ k∈J,∀ x∈closedBall c r,‖mollification (us j) n x-mollification (us k) n x‖  ≤  ε:=by
  obtain ⟨K,L,hK,hL,hKB,hLB⟩:=local_mollification_uniform_bounds us hu c n hs hM hBound
  let B:=closedBall c r
  letI:CompactSpace B:=(isCompact_iff_compactSpace.mp (isCompact_closedBall c r))
  let F:ℕ→(BoundedContinuousFunction B ℝ):=fun j=>BoundedContinuousFunction.mkOfCompact
    ⟨(fun x:B=>mollification (us j) n x),((mollification_contDiff (hu j) n).continuous.comp continuous_subtype_val)⟩
  have hVal(j:ℕ) (x:B):F j x=mollification (us j) n x:=rfl
  have hValBound(f:BoundedContinuousFunction B ℝ) (x:B) (hf:f∈range F):f x∈Icc (-K) K:=by
    obtain ⟨j,rfl⟩:=hf
    rw [hVal]
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using hKB j x x.property)
  have hEqui:Equicontinuous (fun f:range F=>fun x:B=>f.val x):=by
    intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro δ hδ
    refine ⟨δ/(L+1),by positivity,?_⟩
    intro y hy f
    obtain ⟨j,hj⟩:=f.property
    have H:dist (F j x) (F j y)  ≤  L*dist x y:=by
      rw [hVal,hVal,Real.dist_eq,←Real.norm_eq_abs]
      exact hLB j x y x.property y.property
    change dist (f.val x) (f.val y)< δ
    rw [←hj]
    refine H.trans_lt ?_
    rw [dist_comm] at hy
    have HH:dist x y*(L+1)< δ:=(lt_div_iff₀ (by positivity:L+1>0)).mp hy
    nlinarith [dist_nonneg (x:=x) (y:=y)]
  have hC:=BoundedContinuousFunction.arzela_ascoli (Icc (-K) K) isCompact_Icc (range F) hValBound hEqui
  have hTot:TotallyBounded (range F):=hC.totallyBounded.subset subset_closure
  obtain ⟨T,hT,hTf,hCover⟩:=Metric.finite_approx_of_totallyBounded hTot ε hε
  choose pick hpick using fun t:T=>hT t.property
  let J:=range pick
  letI:Finite T:=hTf.to_subtype
  have hJ:J.Finite:=Set.finite_range pick
  refine ⟨J,hJ,?_⟩
  intro j
  obtain ⟨g,hg,hjg⟩:=mem_iUnion₂.mp (hCover (mem_range_self j))
  let k:=pick ⟨g,hg⟩
  refine ⟨k,mem_range_self (f:=pick) (⟨g,hg⟩:T),?_⟩
  intro x hx
  have H:dist (F j) (F k)< ε:=by rw [hpick ⟨g,hg⟩];exact hjg
  have H':dist (F j ⟨x,hx⟩) (F k ⟨x,hx⟩) ≤ dist (F j) (F k):=
    BoundedContinuousFunction.dist_coe_le_dist (f:=F j) (g:=F k) (⟨x,hx⟩:B)
  exact (by simpa [hVal,Real.dist_eq,Real.norm_eq_abs] using H'.trans H.le)

end
end R136

end

/-! ## R136.BVCompactness -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 250000

lemma l1_dist_integral {d:ℕ} {μ:Measure (BVSpace d)} {f g:BVSpace d→ℝ}
    (hf:Integrable f μ) (hg:Integrable g μ):
    dist (hf.toL1 f) (hg.toL1 g)=∫ x,‖f x-g x‖ ∂μ :=by
  apply (ENNReal.ofReal_eq_ofReal_iff dist_nonneg (integral_nonneg fun _=>norm_nonneg _)).mp
  rw [←edist_dist,Integrable.edist_toL1_toL1]
  change (∫⁻ x,edist (f x) (g x) ∂μ)=ENNReal.ofReal (∫ x,‖(f-g) x‖ ∂μ)
  rw [ofReal_integral_norm_eq_lintegral_enorm (hf.sub hg)]
  simp only [edist_eq_enorm_sub,Pi.sub_apply]

/-- Genuine local BV compactness on strictly inner balls. The gradients are
actual global certificates, but the uniform variation/L¹ bounds are local.
The limit is an actual integrable function on the inner ball. -/
theorem bv_local_compactness {d:ℕ} (us:ℕ→BVSpace d→ℝ)
    (hu:∀ j,LocallyIntegrable (us j) volume) (G:∀ j,PolarGradient univ (us j))
    (c:BVSpace d) {r s R M N:ℝ} (hrs:r< s) (hsR:s ≤ R) (hM:0 ≤ M) (hN:0 ≤ N)
    (hL1:∀ j,(∫ y in ball c s,‖us j y‖) ≤ M)
    (hVar:∀ j,(G j).mass (ball c R) ≤ ENNReal.ofReal N):
    ∃ (u:BVSpace d→ℝ) (ι:ℕ→ℕ), StrictMono ι ∧ IntegrableOn u (ball c r) volume ∧
      Tendsto (fun j=>∫ x in ball c r,‖us (ι j) x-u x‖) atTop (𝓝 0) :=by
  let μ:=volume.restrict (ball c r)
  let hI:∀ j,Integrable (us j) μ:=fun j=>localIntegrable_ball (hu j) c r
  let F:ℕ→(BVSpace d→₁[μ]ℝ):=fun j=>(hI j).toL1 (us j)
  have hTot:TotallyBounded (range F):=by
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    let V:ℝ:=(volume (ball c r)).toReal
    have hV:0 ≤ V:=ENNReal.toReal_nonneg
    have hVt:volume (ball c r)≠⊤:=measure_ball_lt_top.ne
    let η:=ε/(4*(V+1))
    have hη:0<η:=by dsimp [η];positivity
    have hε4:0< ε/4:=by positivity
    have hδ:0< min (s-r) (ε/(4*(N+1))):=lt_min (by linarith) (by positivity)
    obtain ⟨n,hn⟩:=((shrinkingBump_radius_tends d).eventually (Iio_mem_nhds hδ)).exists
    have hn1:r+(shrinkingBump d n).rOut< s:=by linarith [show (shrinkingBump d n).rOut< s-r from hn.trans_le (min_le_left _ _)]
    have hn2:(shrinkingBump d n).rOut*N< ε/4:=by
      have H: (shrinkingBump d n).rOut< ε/(4*(N+1)):=hn.trans_le (min_le_right _ _)
      have H':(shrinkingBump d n).rOut*(4*(N+1))< ε:=(lt_div_iff₀ (by positivity:0<4*(N+1))).mp H
      nlinarith [(shrinkingBump d n).rOut_pos]
    have hApprox(j:ℕ):(∫ x in ball c r,‖mollification (us j) n x-us j x‖)< ε/4:=by
      have hI':Integrable (fun x=>mollification (us j) n x-us j x) μ:=
        (localIntegrable_ball (mollification_contDiff (hu j) n).continuous.locallyIntegrable c r).sub (hI j)
      apply (ENNReal.ofReal_lt_ofReal_iff hε4).mp
      rw [ofReal_integral_norm_eq_lintegral_enorm hI']
      simp only [Real.eNorm_eq_ofReal_abs]
      refine (bv_mollification_local_error (hu j) (G j) n c (hn1.trans_le hsR)).trans_lt ?_
      exact ((mul_le_mul_right (hVar j) _).trans_eq (by rw [←ENNReal.ofReal_mul (shrinkingBump d n).rOut_pos.le])).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hε4).mpr hn2)
    obtain ⟨J,hJ,hJnet⟩:=molllification_finite_net us hu c n hn1 hM hL1 hη
    refine ⟨F '' J,hJ.image F,?_⟩
    rintro _ ⟨j,rfl⟩
    obtain ⟨k,hk,hjk⟩:=hJnet j
    refine mem_iUnion₂.mpr ⟨F k,⟨k,hk,rfl⟩,?_⟩
    rw [mem_ball]
    change dist ((hI j).toL1 (us j)) ((hI k).toL1 (us k))< ε
    rw [l1_dist_integral]
    have hjI:Integrable (mollification (us j) n) μ:=
      localIntegrable_ball (mollification_contDiff (hu j) n).continuous.locallyIntegrable c r
    have hkI:Integrable (mollification (us k) n) μ:=
      localIntegrable_ball (mollification_contDiff (hu k) n).continuous.locallyIntegrable c r
    have hmid: (∫ x,‖mollification (us j) n x-mollification (us k) n x‖ ∂μ)  ≤  η*V:=by
      have H:∫ x,‖mollification (us j) n x-mollification (us k) n x‖ ∂μ  ≤  ∫ _x,η ∂μ:=by
        letI:IsFiniteMeasure μ:=⟨by simpa [μ] using (measure_ball_lt_top (μ:=volume) (x:=c) (r:=r))⟩
        apply integral_mono_ae (hjI.sub hkI).norm (integrable_const _)
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=c) (ε:=r))] with x hx
        exact hjk x (ball_subset_closedBall hx)
      simpa [integral_const,μ,V,Measure.real_def,mul_comm] using H
    have hjError:Integrable (fun x=>‖us j x-mollification (us j) n x‖) μ:=(hI j).sub hjI |>.norm
    have hkError:Integrable (fun x=>‖mollification (us k) n x-us k x‖) μ:=hkI.sub (hI k) |>.norm
    have hintegral:(∫ x,‖us j x-us k x‖ ∂μ)  ≤ 
        (∫ x,‖us j x-mollification (us j) n x‖ ∂μ)+(∫ x,‖mollification (us j) n x-mollification (us k) n x‖ ∂μ)+
        (∫ x,‖mollification (us k) n x-us k x‖ ∂μ) :=by
      have hmidI:Integrable (fun x=>‖mollification (us j) n x-mollification (us k) n x‖) μ:=(hjI.sub hkI).norm
      rw [←integral_add hjError hmidI]
      change (∫ x,‖us j x-us k x‖ ∂μ) ≤ (∫ x,((fun x=>‖us j x-mollification (us j) n x‖)+(fun x=>‖mollification (us j) n x-mollification (us k) n x‖)) x ∂μ)+(∫ x,‖mollification (us k) n x-us k x‖ ∂μ)
      rw [←integral_add (hjError.add hmidI) hkError]
      apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) ((hjError.add (hjI.sub hkI).norm).add hkError)
      apply Eventually.of_forall
      intro x
      change ‖us j x-us k x‖ ≤ ‖us j x-mollification (us j) n x‖+‖mollification (us j) n x-mollification (us k) n x‖+‖mollification (us k) n x-us k x‖
      exact (norm_sub_le_norm_sub_add_norm_sub _ (mollification (us k) n x) _).trans
        (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ (mollification (us j) n x) _) _)
    have h1:(∫ x,‖us j x-mollification (us j) n x‖ ∂μ)< ε/4:=by simpa [μ,norm_sub_rev] using hApprox j
    have h2:(∫ x,‖mollification (us k) n x-us k x‖ ∂μ)< ε/4:=hApprox k
    have hmid':η*V< ε/4:=by
      dsimp [η]
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ (by positivity:0<4*(V+1))).mpr
      nlinarith
    linarith
  have hCompact:IsCompact (closure (range F)):=isCompact_iff_totallyBounded_isComplete.mpr ⟨hTot.closure,isClosed_closure.isComplete⟩
  obtain ⟨f,hf,ι,hι,hconv⟩:=hCompact.tendsto_subseq (fun j=>subset_closure (mem_range_self j))
  let u:BVSpace d→ℝ:=f
  have hu':Integrable u μ:=L1.integrable_coeFn f
  refine ⟨u,ι,hι,hu',?_⟩
  have H:Tendsto (fun j=>dist (F (ι j)) f) atTop (𝓝 0):=by simpa using hconv.dist (tendsto_const_nhds (x:=f))
  have eq(j:ℕ):dist (F (ι j)) f=(∫ x in ball c r,‖us (ι j) x-u x‖):=by
    change dist ((hI (ι j)).toL1 (us (ι j))) f=_
    rw [←Integrable.toL1_coeFn f hu',l1_dist_integral]
  simp_rw [eq] at H
  exact H

end
end R136

end

/-! ## R136.ActualWeakType -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

lemma radius_level_bound {d:ℕ} (hd:0< d) [Nonempty (Fin d)] (g:X d→ℝ≥0∞)
    (hg:(∫⁻ z,g z)≠⊤) {c:ℝ≥0∞} (hc:0< c) (hct:c≠⊤)
    {r:ℝ} (hr:0< r) (x:X d) (h:c< posBallAvg g x r):
    r ≤ max 1 ((∫⁻ z,g z).toReal/(c.toReal*(unitVolume d).toReal)) := by
  have hh:=((lt_posBallAvg_iff g x hr).mp h).le.trans
    (lintegral_mono' (Measure.restrict_le_self (s:=ball x r)) le_rfl)
  have hB:0<(unitVolume d).toReal:=ENNReal.toReal_pos (unitVolume_pos d).ne' (unitVolume_ne_top d)
  have hC:0< c.toReal:=ENNReal.toReal_pos hc.ne' hct
  have H:=ENNReal.toReal_mono hg hh
  rw [volume_ball_scale x hr,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity :0≤ r^d)] at H
  by_cases h1:r≤1
  · exact h1.trans (le_max_left _ _)
  · have h1':1≤ r:=le_of_not_ge h1
    have H2:r≤ r^d:=le_self_pow₀ h1' hd.ne'
    apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ (mul_pos hC hB)).mpr
    have H3:=mul_le_mul_of_nonneg_right H2 (mul_nonneg hC.le hB.le)
    nlinarith only [H,H3]

theorem centered_weak_11 {d:ℕ} (hd:0< d) (g:X d→ℝ≥0∞) (hg:(∫⁻ z,g z)≠⊤)
    {c:ℝ≥0∞} (hc:0< c) (hct:c≠⊤):
    volume {x:X d|c< posMax 0 g x}≤(3:ℝ≥0∞)^d*(∫⁻ z,g z)/c := by
  letI : Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  let T:Set (X d×ℝ):={a|0< a.2 ∧ c< posBallAvg g a.1 a.2}
  let R:=max 1 ((∫⁻ z,g z).toReal/(c.toReal*(unitVolume d).toReal))
  obtain ⟨U,hUT,hdisj,hcov⟩:=Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun a:X d×ℝ=>ball a.1 a.2) T Prod.snd 2 (by norm_num)
    (fun a ha=>ha.1.le) R
    (fun a ha=>radius_level_bound hd g hg hc hct ha.1 a.1 ha.2)
    (fun a ha=>⟨a.1,mem_ball_self ha.1⟩)
  have hcount:U.Countable:=hdisj.countable_of_isOpen (fun _ _=>isOpen_ball)
    (fun a ha=>⟨a.1,mem_ball_self (hUT ha).1⟩)
  have hcoverage:{x:X d|c< posMax 0 g x}⊆⋃ a∈U,ball a.1 (3*a.2) := by
    intro x hx
    obtain ⟨r,hr,y,hxy,ha⟩:=posMax_witness hx
    have hy:y=x:=dist_eq_zero.mp (le_antisymm (by simpa using hxy) dist_nonneg)
    subst y
    obtain ⟨b,hb,hint,hR⟩:=hcov (x,r) ⟨hr,ha⟩
    obtain ⟨z,hzx,hzb⟩:=hint
    refine mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hb,?_⟩⟩
    change dist x b.1<3*b.2
    have H:=dist_triangle x z b.1
    rw [dist_comm x z] at H
    change dist z x< r at hzx
    change dist z b.1< b.2 at hzb
    change r≤2*b.2 at hR
    linarith only [H,hzx,hzb,hR]
  have hScale (a: X d×ℝ) (ha:a∈U):
      volume (ball a.1 (3*a.2))=(3:ℝ≥0∞)^d*volume (ball a.1 a.2) := by
    have hp:0< a.2:=(hUT ha).1
    rw [volume_ball_scale a.1 (by positivity :0<3*a.2),volume_ball_scale a.1 hp,mul_pow,
      ENNReal.ofReal_mul (by positivity:0≤(3:ℝ)^d),ENNReal.ofReal_pow (by norm_num:0≤(3:ℝ))]
    norm_num
    rw [mul_assoc]
  have hBudget:(∑' a:U,c*volume (ball a.1.1 a.1.2))≤∫⁻ z,g z := by
    have H:(∑' a:U,c*volume (ball a.1.1 a.1.2))≤
        ∑' a:U,(∫⁻ z in ball a.1.1 a.1.2,g z):=
      ENNReal.tsum_le_tsum fun a=>((lt_posBallAvg_iff g a.1.1 (hUT a.2).1).mp (hUT a.2).2).le
    rw [← lintegral_biUnion hcount (fun _ _=>measurableSet_ball) hdisj] at H
    exact H.trans (lintegral_mono' (Measure.restrict_le_self (s:=⋃a∈U,ball a.1 a.2)) le_rfl)
  have hSum:∑' a:U,volume (ball a.1.1 a.1.2)≤(∫⁻ z,g z)/c := by
    rw [ENNReal.tsum_mul_left] at hBudget
    exact (ENNReal.le_div_iff_mul_le (Or.inl hc.ne') (Or.inl hct)).mpr (by simpa [mul_comm] using hBudget)
  calc
    volume {x:X d|c< posMax 0 g x}≤ volume (⋃a∈U,ball a.1 (3*a.2)):=measure_mono hcoverage
    _≤∑' a:U,volume (ball a.1.1 (3*a.1.2)):=measure_biUnion_le volume hcount _
    _=(3:ℝ≥0∞)^d*(∑' a:U,volume (ball a.1.1 a.1.2)):=by
      rw [← ENNReal.tsum_mul_left]
      congr 1;funext a;exact hScale a.1 a.2
    _≤_:=by rw [mul_div_assoc];exact mul_le_mul_right hSum _

end
end R136

end
