module

public import Mathlib
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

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
/-! ## R136.StepGeometry -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 250000

def highHalf {d:ℕ} (x e:X d):Set (X d):={y|0<@inner ℝ _ _ (y-x) e}
def capSet {d:ℕ} (β:ℝ) (e:X d):Set (X d):=ball 0 1∩{z| -β<@inner ℝ _ _ z e}
def capRate {d:ℕ} (β:ℝ) (e:X d):ℝ≥0∞:=volume (capSet β e)/unitVolume d

def stepData {d:ℕ} (a b:ℝ≥0∞) (x e:X d) (y:X d):ℝ≥0∞:=
  a+(b-a)*(highHalf x e).indicator (fun _=>1) y

lemma measurableSet_highHalf {d:ℕ} (x e:X d):MeasurableSet (highHalf x e) := by
  unfold highHalf
  exact measurableSet_lt measurable_const (by fun_prop)
lemma measurableSet_capSet {d:ℕ} (β:ℝ) (e:X d):MeasurableSet (capSet β e) :=
  measurableSet_ball.inter (measurableSet_lt measurable_const (by fun_prop))
lemma stepData_measurable {d:ℕ} (a b:ℝ≥0∞) (x e:X d):Measurable (stepData a b x e) :=
  measurable_const.add (measurable_const.mul (measurable_const.indicator (measurableSet_highHalf x e)))

lemma capRate_mono {d:ℕ} (e:X d) {a b:ℝ} (h:a≤ b):capRate a e≤ capRate b e := by
  unfold capRate
  apply ENNReal.div_le_div_right
  apply measure_mono
  intro y hy
  exact ⟨hy.1,(neg_le_neg h).trans_lt hy.2⟩

lemma capRate_le_one {d:ℕ} (β:ℝ) (e:X d):capRate β e≤1 := by
  unfold capRate
  apply (ENNReal.div_le_iff_le_mul (Or.inl (unitVolume_pos d).ne') (Or.inl (unitVolume_ne_top d))).mpr
  rw [one_mul]
  exact measure_mono inter_subset_left

lemma capRate_eq_one {d:ℕ} {α:ℝ} (hα:1≤α) (e:X d) (he:‖e‖=1):capRate α e=1 := by
  have hC:capSet α e=ball 0 1:=sphericalCap_eq_ball_of_ge_one hα he.le
  unfold capRate
  rw [hC]
  exact ENNReal.div_self (unitVolume_pos d).ne' (unitVolume_ne_top d)

lemma step_cap_preimage {d:ℕ} (x y e:X d) {r:ℝ} (hr:0< r):
    (fun z:X d=> y+r•z) ⁻¹' (ball y r∩highHalf x e)=capSet (@inner ℝ _ _ (y-x) e/r) e := by
  ext z
  change (dist (y+r•z) y< r ∧ 0<@inner ℝ _ _ (y+r•z-x) e) ↔
    (dist z 0<1 ∧ -(@inner ℝ _ _ (y-x) e/r)<@inner ℝ _ _ z e)
  rw [dist_eq_norm,show y+r•z-y=r•z by abel, norm_smul,Real.norm_of_nonneg hr.le,
    dist_zero_right,mul_lt_iff_lt_one_right hr,
    show y+r•z-x=(y-x)+r•z by abel,inner_add_left,real_inner_smul_left]
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨h1,?_⟩
    rw [← neg_div,(div_lt_iff₀ hr)]
    nlinarith only [h2]
  · rintro ⟨h1,h2⟩
    refine ⟨h1,?_⟩
    rw [← neg_div,(div_lt_iff₀ hr)] at h2
    nlinarith only [h2]

end
end R136

end

/-! ## R136.AffineVolume -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 250000

lemma affine_preimage_volume {d:ℕ} (x:X d) (r:ℝ) (hr:0< r) (S:Set (X d)):
    volume ((fun z:X d=>x+r•z) ⁻¹' S)=(ENNReal.ofReal (r^d))⁻¹*volume S := by
  have hD:Module.finrank ℝ (X d)=d:=by simp [X]
  have hE:ENNReal.ofReal |(r ^ Module.finrank ℝ (X d))⁻¹|=(ENNReal.ofReal (r^d))⁻¹:=by
    rw [hD,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le d)),ENNReal.ofReal_inv_of_pos (pow_pos hr d)]
  calc
    volume ((fun z:X d=>x+r•z) ⁻¹' S)=volume
      ((fun z:X d=>r•z) ⁻¹' ((fun z:X d=>x+z) ⁻¹' S)):=rfl
    _ = ENNReal.ofReal |(r ^ Module.finrank ℝ (X d))⁻¹| *
       volume ((fun z:X d=>x+z) ⁻¹' S) :=
       Measure.addHaar_preimage_smul volume hr.ne' _
    _ = _ := by rw [hE,measure_preimage_add]

end
end R136

end

/-! ## R136.StepVolume -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 250000

lemma step_cap_volume {d:ℕ} (x y e:X d) {r:ℝ} (hr:0< r):
    volume (ball y r∩highHalf x e)=ENNReal.ofReal (r^d)*volume (capSet (@inner ℝ _ _ (y-x) e/r) e) := by
  have H:=affine_preimage_volume y r hr (ball y r∩highHalf x e)
  rw [step_cap_preimage x y e hr] at H
  have hN:ENNReal.ofReal (r^d)≠0:=ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr _)
  have hT:ENNReal.ofReal (r^d)≠⊤:=ENNReal.ofReal_ne_top
  nth_rw 1 [←one_mul (volume (ball y r∩highHalf x e)),←ENNReal.mul_inv_cancel hN hT,mul_assoc]
  exact congrArg (fun q:ℝ≥0∞=>ENNReal.ofReal (r^d)*q) H.symm

end
end R136

end

/-! ## R136.ActualStep -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 250000

theorem step_ball_average {d:ℕ} [Nonempty (Fin d)] (a b:ℝ≥0∞) (x y e:X d)
    {r:ℝ} (hr:0< r):
    posBallAvg (stepData a b x e) y r =
      a+(b-a)*capRate (@inner ℝ _ _ (y-x) e/r) e := by
  have hB0:volume (ball y r)≠0:=(measure_ball_pos volume y hr).ne'
  have hBt:volume (ball y r)≠⊤:=measure_ball_lt_top.ne
  have hR:ENNReal.ofReal (r^d)≠0:=ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr _)
  unfold posBallAvg stepData
  rw [lintegral_add_left measurable_const,lintegral_const_mul _ (measurable_const.indicator (measurableSet_highHalf x e)),
    setLIntegral_const,lintegral_indicator_const (measurableSet_highHalf x e),Measure.restrict_apply (measurableSet_highHalf x e),inter_comm,ENNReal.add_div,
    ENNReal.mul_div_cancel_right hB0 hBt]
  -- cancellation after splitting the quotient into two nonnegative terms
  rw [mul_div_assoc,step_cap_volume x y e hr,volume_ball_scale y hr,one_mul,ENNReal.mul_div_mul_left _ _ hR ENNReal.ofReal_ne_top,capRate]

lemma step_average_low_bound {d:ℕ} [Nonempty (Fin d)] {α:ℝ}
    (a b:ℝ≥0∞) (x y z e:X d) (he:‖e‖=1) {r:ℝ} (hr:0< r)
    (hxy:@inner ℝ _ _ (y-x) e≤0) (hzy:dist z y≤α*r):
    posBallAvg (stepData a b x e) z r≤ a+(b-a)*capRate α e := by
  rw [step_ball_average a b x z e hr]
  apply add_le_add_right
  apply mul_le_mul_right
  apply capRate_mono
  apply (div_le_iff₀ hr).mpr
  rw [show z-x=(z-y)+(y-x) by abel,inner_add_left]
  have H:=real_inner_le_norm (z-y) e
  rw [he,mul_one,←dist_eq_norm] at H
  linarith

lemma step_average_exact_shift {d:ℕ} [Nonempty (Fin d)] (a b:ℝ≥0∞)
    (x e:X d) (he:‖e‖=1) {r α:ℝ} (hr:0< r):
    posBallAvg (stepData a b x e) (x+(α*r)•e) r=a+(b-a)*capRate α e := by
  rw [step_ball_average a b x (x+(α*r)•e) e hr,
    show x+(α*r)•e-x=(α*r)•e by abel,real_inner_smul_left,real_inner_self_eq_norm_sq,he]
  congr 2
  field_simp

end
end R136

end

/-! ## R136.ActualMaximalComparison -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 900000

lemma posBallAvg_mono {d:ℕ} {g h:X d→ℝ≥0∞} (x:X d) (r:ℝ) (hh:g≤ h):
    posBallAvg g x r≤ posBallAvg h x r :=
  ENNReal.div_le_div_right (lintegral_mono hh) _

lemma posBallAvg_add {d:ℕ} (g h:X d→ℝ≥0∞) (hg:Measurable g) (x:X d) (r:ℝ):
    posBallAvg (fun z=>g z+h z) x r=posBallAvg g x r+posBallAvg h x r := by
  unfold posBallAvg
  rw [lintegral_add_left hg,ENNReal.add_div]

lemma posBallAvg_dilate_compare {d:ℕ} [Nonempty (Fin d)] (g:X d→ℝ≥0∞)
    {x y:X d} {r s:ℝ} (hr:0< r) (hs:0< s) (hB:ball x r⊆ball y s):
    posBallAvg g x r≤ ENNReal.ofReal ((s/r)^d)*posBallAvg g y s := by
  have Hr:ENNReal.ofReal (r^d)≠0:=ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr _)
  have Hs:ENNReal.ofReal (s^d)≠0:=ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hs _)
  have Hc:(volume (ball y s))/(volume (ball x r))=ENNReal.ofReal ((s/r)^d):=by
    rw [volume_ball_scale y hs, volume_ball_scale x hr, mul_comm (ENNReal.ofReal (s^d)),
      mul_comm (ENNReal.ofReal (r^d)),ENNReal.mul_div_mul_left _ _ (unitVolume_pos d).ne' (unitVolume_ne_top d)]
    rw [div_pow,ENNReal.ofReal_div_of_pos (pow_pos hr _)]
  have Hy:volume (ball y s)≠0:=(measure_ball_pos volume y hs).ne'
  have Hyt:volume (ball y s)≠⊤:=measure_ball_lt_top.ne
  calc
    posBallAvg g x r = (∫⁻ z in ball x r,g z)/volume (ball x r) := rfl
    _ ≤ (∫⁻ z in ball y s,g z)/volume (ball x r) :=
        ENNReal.div_le_div_right (lintegral_mono_set hB) _
    _ = (volume (ball y s)/volume (ball x r))*posBallAvg g y s := by
      rw [←posAvg_mul_vol g y hs]
      simp only [div_eq_mul_inv]
      ac_rfl
    _ = _ := congrArg (fun q:ℝ≥0∞=>q*posBallAvg g y s) Hc

lemma posApertureAvg_le_centered {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α)
    (g:X d→ℝ≥0∞) {r:ℝ} (hr:0< r) (x y:X d) (hxy:dist y x≤α*r):
    posBallAvg g y r≤ ENNReal.ofReal ((1+α)^d)*posMax 0 g x := by
  have hs:0<(1+α)*r:=by positivity
  have hB:ball y r⊆ball x ((1+α)*r):=by
    intro z hz
    have H:=dist_triangle z y x
    change dist z x<(1+α)*r
    nlinarith only [H,hxy,show dist z y< r from hz]
  have H:=posBallAvg_dilate_compare g hr hs hB
  rw [show (1+α)*r/r=1+α by field_simp] at H
  exact H.trans (mul_le_mul_right (posAvg_le_max hs (by simp)) _)

theorem posMax_le_centered {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α)
    (g:X d→ℝ≥0∞) (x:X d):
    posMax α g x≤ ENNReal.ofReal ((1+α)^d)*posMax 0 g x := by
  unfold posMax posApertureAvg
  apply iSup_le;intro r;apply iSup_le;intro y
  split_ifs with h
  · exact posApertureAvg_le_centered hα g h.1 x y h.2
  · exact bot_le

/-- Uniform large-radius comparison using an enlarged admitting ball at x.
Unlike the original manuscript's BV translation route, this works for every
nonnegative measurable datum and directly preserves the actual supremum. -/
lemma large_radius_control {d:ℕ} [Nonempty (Fin d)] {α t r:ℝ} (hα:0<α) (ht:0< t) (hr:t≤ r)
    (g:X d→ℝ≥0∞) (x y z:X d) (hzy:dist z y≤α*r):
    posBallAvg g z r≤ ENNReal.ofReal ((1+dist y x/(α*t))^d)*posMax α g x := by
  have hr0:0< r:=ht.trans_le hr
  let s:=r+dist y x/α
  have hdist:0≤ dist y x:=dist_nonneg
  have hshift:0≤ dist y x/α:=div_nonneg hdist hα.le
  have hs:0< s:=add_pos_of_pos_of_nonneg hr0 hshift
  have hrs:r≤ s:=le_add_of_nonneg_right hshift
  have hzx:dist z x≤α*s:=by
    calc
      dist z x≤ dist z y+dist y x:=dist_triangle _ _ _
      _≤α*r+dist y x:=add_le_add_left hzy _
      _=α*s:=by unfold s;field_simp [hα.ne'] <;> ring
  have H:=posBallAvg_dilate_compare g hr0 hs (ball_subset_ball hrs (x:=z))
  have hS:s/r≤1+dist y x/(α*t):=by
    calc
      s/r=1+(dist y x/α)/r:=by unfold s;rw [add_div,div_self hr0.ne']
      _≤1+(dist y x/α)/t:=add_le_add_right (div_le_div_of_nonneg_left hshift ht hr) _
      _=_:=by ring
  refine H.trans (mul_le_mul (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hS _))
      (posAvg_le_max hs hzx) (zero_le) (zero_le))

end
end R136

end

/-! ## R136.ActualWeakAperture -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 900000

theorem aperture_weak_11 {d:ℕ} (hd:0< d) {α:ℝ} (hα:0≤α)
    (g:X d→ℝ≥0∞) (hg:(∫⁻ z,g z)≠⊤) {c:ℝ≥0∞} (hc:0< c) (hct:c≠⊤):
    volume {x:X d|c< posMax α g x}≤
      ENNReal.ofReal ((1+α)^d)*(3:ℝ≥0∞)^d*(∫⁻ z,g z)/c := by
  letI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  let K:=ENNReal.ofReal ((1+α)^d)
  have hk:0< K:=ENNReal.ofReal_pos.mpr (by positivity)
  have hKt:K≠⊤:=ENNReal.ofReal_ne_top
  have hdiv:0< c/K:=ENNReal.div_pos hc.ne' hKt
  have hdivt:c/K≠⊤:=ENNReal.div_ne_top hct hk.ne'
  have hsub:{x:X d|c< posMax α g x}⊆{x:X d|c/K< posMax 0 g x}:=by
    intro x hx
    have H:=hx.trans_le (posMax_le_centered hα g x)
    change c/K< posMax 0 g x
    exact (ENNReal.div_lt_iff (Or.inl hk.ne') (Or.inl hKt)).mpr (by simpa [mul_comm,K] using H)
  calc
    _ ≤ volume {x:X d|c/K< posMax 0 g x}:=measure_mono hsub
    _ ≤ (3:ℝ≥0∞)^d*(∫⁻ z,g z)/(c/K):=centered_weak_11 hd g hg hdiv hdivt
    _ = _ :=by
      have hInv:(c/K)⁻¹=c⁻¹*K:=by
        rw [div_eq_mul_inv,ENNReal.mul_inv (Or.inl hc.ne') (Or.inl hct),inv_inv]
      change (3:ℝ≥0∞)^d*(∫⁻ z,g z)/(c/K)=K*3^d*(∫⁻ z,g z)/c
      rw [div_eq_mul_inv,hInv,div_eq_mul_inv]
      ac_rfl

theorem apertureMax_ae_finite {d:ℕ} (hd:0< d) {α:ℝ} (hα:0≤α)
    (g:X d→ℝ≥0∞) (hg:(∫⁻ z,g z)≠⊤):
    ∀ᵐ x ∂volume,posMax α g x≠⊤ := by
  let S:Set (X d):={x|posMax α g x=⊤}
  let C:=ENNReal.ofReal ((1+α)^d)*(3:ℝ≥0∞)^d*(∫⁻ z,g z)
  have hCt:C≠⊤:=ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)) hg
  have H(n:ℕ):volume S*(n:ℝ≥0∞)≤ C := by
    by_cases hn:n=0
    · simp [hn]
    have hn':0<(n:ℝ≥0∞):=by exact_mod_cast (Nat.pos_of_ne_zero hn)
    have H:=aperture_weak_11 hd hα g hg hn' (by simp:(n:ℝ≥0∞)≠⊤)
    have hsub:S⊆{x:X d|(n:ℝ≥0∞)< posMax α g x}:=by
      intro x hx
      change posMax α g x=⊤ at hx
      change (n:ℝ≥0∞)< posMax α g x
      rw [hx]
      simp
    exact (ENNReal.le_div_iff_mul_le (Or.inl hn'.ne') (Or.inl (by simp))).mp ((measure_mono hsub).trans H)
  have hh:volume S*⊤≤ C := by
    rw [←ENNReal.iSup_natCast,ENNReal.mul_iSup]
    exact iSup_le H
  have hz:volume S=0 := by
    by_contra hne
    rw [ENNReal.mul_top hne] at hh
    exact hCt (top_le_iff.mp hh)
  rw [ae_iff]
  simpa [S] using hz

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

