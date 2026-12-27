module

public import Mathlib
public import R210.ActualManuscriptAuxiliary
public import R210.ActualPairExpansion

/-!
# Endpoint bounds for regular polygon multipliers

The three numbered statements of Peng, Tang and Zheng, Hexagon 2612.07290v2.
The inverse Fourier phase is +2πi x·ξ. Multipliers are bounded extensions
from Schwartz functions to the whole space at the specified exponent.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal ContDiff

namespace PalomarR210

/-- The Euclidean plane with its canonical volume. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Complex Lᵖ on the plane. -/
abbrev LP (p : ℝ≥0∞) := Lp ℂ p (volume : Measure Plane)

/-- Complex linear maps at a fixed exponent. Boundedness is imposed in realizes. -/
abbrev Operator (p : ℝ≥0∞) := LP p →ₗ[ℂ] LP p

/-- A bounded operator with the prescribed Fourier symbol on Schwartz data. -/
def realizes (p : ℝ≥0∞) (m : Plane → ℂ) (T : Operator p) : Prop :=
  (∃ B : ℝ, 0 ≤ B ∧ ∀ f : LP p, ‖T f‖ ≤ B * ‖f‖) ∧
  ∀ f : SchwartzMap Plane ℂ, ∀ᵐ x : Plane ∂volume,
    T (f.toLp p volume) x = (𝓕⁻ (fun ξ : Plane => m ξ * (𝓕 f) ξ)) x

/-- The exact operator norm of a bounded Fourier multiplier at exponent p. -/
def hasNorm (p : ℝ≥0∞) (m : Plane → ℂ) (r : ℝ) : Prop :=
  ∃ T : Operator p, realizes p m T ∧
    IsLeast {b : ℝ | 0 ≤ b ∧ ∀ f : LP p, ‖T f‖ ≤ b * ‖f‖} r

/-- The outward unit normal at angle θ. -/
def normal (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

/-- The positively oriented tangent at angle θ. -/
def tangent (θ : ℝ) : Plane := !₂[-Real.sin θ, Real.cos θ]

/-- A regular inscribed polygon, allowing arbitrary rotations of the first vertex. -/
def polygon (N : ℕ) (α : ℝ) : Set Plane :=
  convexHull ℝ (Set.range (fun j : Fin N =>
    normal (α + 2 * Real.pi * (j.val : ℝ) / (N : ℝ))))

/-- The sharp polygon symbol with value one on the closed polygon. -/
def polygonSymbol (N : ℕ) (α : ℝ) : Plane → ℂ :=
  (polygon N α).indicator (fun _ => (1 : ℂ))

/-- The logarithmic factor log(2+M). -/
def logFactor (M : ℕ) : ℝ := Real.log (2 + (M : ℝ))

open R210.Actual (Symbol Spectrum T TLinear PLp Cutoff spectrumOfSchwartz
  rotateSymbol coord tac kernelP finiteMax finiteMax_ge translatedMax convMax
  pointwiseT pointwiseT_ae rotate_compact vectorRoot vectorNorm squareEnergy squareProfile)

set_option maxHeartbeats 3200000

/-- A Schwartz input is the inverse transform of its genuine Schwartz spectrum. -/
theorem schwartzSpectrum (f : SchwartzMap Plane ℂ) :
    (spectrumOfSchwartz (𝓕 f)).l2 = f.toLp 2 volume := by
  let s := spectrumOfSchwartz (𝓕 f)
  have he : s.inverse = ⇑f := by
    change 𝓕⁻ (⇑(𝓕 f : SchwartzMap Plane ℂ) : Plane → ℂ) = ⇑f
    rw [SchwartzMap.fourierInv_coe,fourierInv_fourier_eq]
  apply Lp.ext
  apply s.inverse_ae.symm.trans
  rw [he]
  exact (f.coeFn_toLp (p := 2) (by norm_num) volume).symm

/-- The L² action on Schwartz inputs is given by ordinary Fourier inversion. -/
theorem multiplierAgreement (m : Symbol) (f : SchwartzMap Plane ℂ) :
    T m (f.toLp 2 volume) =ᵐ[volume] 𝓕⁻ (fun ξ : Plane => m ξ * (𝓕 f) ξ) := by
  rw [← schwartzSpectrum, Spectrum.T_eq]
  exact ((spectrumOfSchwartz (𝓕 f)).apply m).inverse_ae.symm

/-- Every Lᵖ extension agreeing on the common domain realizes the specified symbol. -/
theorem realizesExtension {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : Symbol)
    (A : LP p →L[ℂ] LP p)
    (hA : ∀ (g : LP 2) (hg : MemLp g p volume), A (hg.toLp g) =ᵐ[volume] T m g) :
    realizes p m.fn A.toLinearMap := by
  refine ⟨⟨‖A‖,norm_nonneg _,A.le_opNorm⟩,?_⟩
  intro f
  have hp : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  let g := f.toLp 2 volume
  have hgf : ⇑g =ᵐ[volume] ⇑f := f.coeFn_toLp (by norm_num) volume
  have hg : MemLp g p volume := (f.memLp p hp volume).ae_eq hgf.symm
  have he : f.toLp p volume = hg.toLp g := by
    apply Lp.ext
    exact (f.coeFn_toLp hp volume).trans (hgf.symm.trans hg.coeFn_toLp.symm)
  rw [he]
  exact (hA g hg).trans (multiplierAgreement m f)

/-- The least norm bound of an extension is the operator norm. -/
theorem exactNorm {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : Symbol)
    (A : LP p →L[ℂ] LP p)
    (hA : ∀ (g : LP 2) (hg : MemLp g p volume), A (hg.toLp g) =ᵐ[volume] T m g) :
    hasNorm p m.fn ‖A‖ :=
  ⟨A.toLinearMap, realizesExtension m A hA, ⟨norm_nonneg _,A.le_opNorm⟩,
    fun _ h => A.opNorm_le_bound h.1 h.2⟩

/-- The original rotation labels the first edge normal. Subtract half the
angular step to label the first vertex instead. -/
theorem polygonAgreement {N : ℕ} (hN : 3 ≤ N) (α : ℝ) :
    polygonSymbol N α = (R210.Actual.polygonSymbol N (α - Real.pi / N)).fn := by
  have he : polygon N α = R210.Actual.polygon N (α - Real.pi / N) := by
    rw [R210.Actual.polygon_eq_convexHull hN]
    unfold polygon R210.Actual.polygonVertices
    apply congrArg (convexHull ℝ)
    apply congrArg Set.range
    funext j
    unfold R210.Actual.vertex R210.Actual.normalAngle R210.Actual.angleStep
    have hang : α + 2 * Real.pi * (j.val : ℝ) / (N : ℝ) =
        α - Real.pi / N + 2 * Real.pi / N * ((j.val : ℤ) : ℝ) + Real.pi / N := by
      push_cast
      ring
    rw [hang]
    rfl
  unfold polygonSymbol
  rw [he]
  rfl

/-- Theorem 1.1. The two strong endpoint norms coincide and have logarithmic
growth with constants independent of the side count and rotation. -/
theorem polygonEndpoints :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 3 ≤ N → ∀ α : ℝ, ∃ r : ℝ,
      c * logFactor N ≤ r ∧ hasNorm 4 (polygonSymbol N α) r ∧
      hasNorm (4 / 3) (polygonSymbol N α) r ∧ r ≤ C * logFactor N := by
  letI : Fact (1 ≤ ENNReal.ofReal (4 : ℝ)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ ENNReal.ofReal (4 / 3 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨c,C,hc,hC,H⟩ := R210.Actual.paper_R210_theorem_full_Lp
  refine ⟨c,C,hc,hC,?_⟩
  intro N hN α
  obtain ⟨_,A,B,hA,hB,hl,he,hu⟩ := H N hN (α - Real.pi / N)
  let m := R210.Actual.polygonSymbol N (α - Real.pi / N)
  have ha := exactNorm m A hA
  have hb := exactNorm m B hB
  have hp : ENNReal.ofReal (4 / 3 : ℝ) = (4 / 3 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  refine ⟨‖A‖,hl,?_,?_,he.le.trans hu⟩
  · rw [polygonAgreement hN]
    rw [← show ENNReal.ofReal (4 : ℝ) = 4 by norm_num]
    exact ha
  · rw [polygonAgreement hN,he]
    rw [← hp]
    exact hb

/-- A real even smooth compactly supported one-dimensional cutoff. -/
def isCutoff (β : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ ∀ s : ℝ, β (-s) = β s

/-- The localized symbol B, optionally followed by the normal Hilbert transform. -/
def localized (β γ : ℝ → ℝ) (a b θ : ℝ) (hilbert : Bool) (ξ : Plane) : ℂ :=
  let B := β (inner ℝ (tangent θ) ξ / a) * γ (inner ℝ (normal θ) ξ / b)
  if hilbert then -Complex.I * (Real.sign (inner ℝ (normal θ) ξ) : ℂ) * (B : ℂ)
  else (B : ℂ)

/-- Translation zθ(u,v), with tangential and normal widths a and b. -/
def shift (a b θ u v : ℝ) : Plane :=
  (u / a) • tangent θ + (v / b) • normal θ

/-- The positive anisotropic convolution kernel P at angle θ. -/
def weight (a b θ : ℝ) (z : Plane) : ℝ :=
  a * b / (1 + a * |inner ℝ z (tangent θ)| + b * |inner ℝ z (normal θ)|) ^ 6

/-- Extended L² norm of a finite pointwise maximum of nonnegative functions. -/
def maxNorm {M : ℕ} (F : Fin M → Plane → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x : Plane, (⨆ j : Fin M, F j x) ^ 2) ^ (1 / 2 : ℝ)

/-- The positive convolution of P with the modulus of a function, allowing infinity. -/
def smoothed (a b θ : ℝ) (f : LP 2) (x : Plane) : ℝ≥0∞ :=
  ∫⁻ z : Plane, ENNReal.ofReal (weight a b θ z * ‖f (x - z)‖)

/-- Sort a finite list after reduction to one turn, then extend by the last value. -/
theorem sortAngles {n : ℕ} (θ : Fin (n+1) → ℝ) :
    ∃ (e : Equiv.Perm (Fin (n+1))) (φ : ℕ → ℝ), Monotone φ ∧
      (∀ j, φ j ∈ Set.Icc 0 (2 * Real.pi)) ∧ ∀ j : Fin (n+1),
      normal (φ j) = normal (θ (e j)) ∧ tangent (φ j) = tangent (θ (e j)) := by
  let p := 2 * Real.pi
  have hp : 0 < p := by unfold p; positivity
  let a (i : Fin (n+1)) := θ i - (⌊θ i / p⌋ : ℝ) * p
  have ha (i) : a i ∈ Set.Icc 0 p := by
    have hl := (le_div_iff₀ hp).mp (Int.floor_le (θ i / p))
    have hu := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (θ i / p))
    unfold a
    exact ⟨by linarith,by linarith⟩
  let e := Tuple.sort a
  let idx (j : ℕ) : Fin (n+1) := ⟨min j n,by omega⟩
  refine ⟨e,fun j => a (e (idx j)),?_,fun j => ha _,?_⟩
  · intro i j hij
    apply Tuple.monotone_sort a
    exact show min i n ≤ min j n by omega
  · intro j
    have hi : idx j.val = j := Fin.ext (min_eq_left (Nat.le_of_lt_succ j.isLt))
    dsimp only
    rw [hi]
    simp [a,p,normal,tangent,Real.cos_sub_int_mul_two_pi,Real.sin_sub_int_mul_two_pi]

/-- Translate the original weight from a negative integer power to a quotient. -/
theorem weightAgreement (a b φ θ : ℝ) (hn : normal φ = normal θ)
    (ht : tangent φ = tangent θ) (z : Plane) :
    weight a b θ z = kernelP a b φ z := by
  unfold weight kernelP
  rw [← ht,← hn,real_inner_comm (tangent φ) z,real_inner_comm (normal φ) z]
  rw [show inner ℝ (tangent φ) z = tac φ z from R210.Actual.tangent_inner φ z,
      show inner ℝ (normal φ) z = coord φ z from R210.Actual.normal_inner φ z,
      show (-6 : ℤ) = -(↑(6 : ℕ) : ℤ) by decide,zpow_neg,zpow_natCast,div_eq_mul_inv]

/-- Local symbols are unchanged under the sorted angular representation. -/
theorem localizedAgreement (β γ : Cutoff) (a b φ θ : ℝ) (H : Bool)
    (hn : normal φ = normal θ) (ht : tangent φ = tangent θ) :
    localized β.fn γ.fn a b θ H = (rotateSymbol β γ a b φ 0 0 H).fn := by
  have hs (s : ℝ) : Real.sign s = R210.realSign s := by
    unfold Real.sign R210.realSign
    split_ifs <;> first | rfl | linarith
  funext ξ
  change localized β.fn γ.fn a b θ H ξ = R210.Actual.rotateWave β γ a b φ 0 0 H ξ
  unfold localized R210.Actual.rotateWave R210.Actual.wave R210.Actual.phase
  rw [← ht,← hn,show inner ℝ (tangent φ) ξ = tac φ ξ from R210.Actual.tangent_inner φ ξ,
      show inner ℝ (normal φ) ξ = coord φ ξ from R210.Actual.normal_inner φ ξ]
  cases H <;> simp [R210.hilbertSymbol,hs] <;> ring

/-- The actual L² multiplier is a bounded realization on the Schwartz core. -/
theorem realizesTwo (m : Symbol) : realizes 2 m.fn (TLinear m) := by
  obtain ⟨B,hB⟩ := m.bounded
  exact ⟨⟨B,(norm_nonneg _).trans (hB 0),R210.Actual.T_norm_le m hB⟩,multiplierAgreement m⟩

/-- Recover an extended L² bound from the integrated square of a real majorant. -/
theorem maxFromMajorant {M : ℕ} {F : Fin M → Plane → ℝ≥0∞} {g : Plane → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hi : Integrable (fun x => g x ^ 2) volume)
    (hb : (∫ x, g x ^ 2) ≤ r ^ 2)
    (hm : ∀ j, ∀ᵐ x ∂volume, F j x ≤ ENNReal.ofReal (g x)) :
    maxNorm F ≤ ENNReal.ofReal r := by
  have hsq : (∫⁻ x : Plane, (⨆ j, F j x) ^ 2) ≤ ENNReal.ofReal (r ^ 2) := by
    apply le_trans _ (ENNReal.ofReal_le_ofReal hb)
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    apply lintegral_mono_ae
    filter_upwards [ae_all_iff.2 hm] with x hx
    exact (pow_le_pow_left' (iSup_le hx) 2).trans (by
      by_cases hg : 0 ≤ g x
      · rw [ENNReal.ofReal_pow hg]
      · simp [ENNReal.ofReal_of_nonpos (le_of_not_ge hg)])
  unfold maxNorm
  apply (ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1/2)).trans_eq
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
    ← Real.sqrt_eq_rpow,Real.sqrt_sq hr]

/-- The extended positive convolution agrees with the integrable convolution
of the continuous compact-frequency output, at every center. -/
theorem smoothAgreement {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {φ θ : ℝ} (hn : normal φ = normal θ) (ht : tangent φ = tangent θ)
    (m : Symbol) (hm : R210.Actual.CompactFrequency m) (f : LP 2) (x : Plane) :
    smoothed a b θ (T m f) x =
      ENNReal.ofReal (∫ z, kernelP a b φ z * ‖pointwiseT m f (x - z)‖) := by
  have hcont : Continuous (fun z => ‖pointwiseT m f (x-z)‖) :=
    ((R210.Actual.pointwiseT_continuous m hm f).comp (continuous_const.sub continuous_id)).norm
  have hi : Integrable (fun z => kernelP a b φ z * ‖pointwiseT m f (x-z)‖) volume := by
    apply (R210.Actual.kernelP_integrable ha hb φ).mul_bdd hcont.aestronglyMeasurable
      (c := ∫ ξ, ‖m ξ * R210.Actual.F f ξ‖)
    filter_upwards with z
    rw [norm_norm]
    exact R210.Actual.pointwiseT_bound m hm f _
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun z =>
    mul_nonneg (R210.Actual.kernelP_nonneg ha hb φ z) (norm_nonneg _))]
  apply lintegral_congr_ae
  have hP : MeasurePreserving (fun z : Plane => x-z) volume volume := by
    simpa [Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_left (volume : Measure Plane) x).comp (Measure.measurePreserving_neg (volume : Measure Plane))
  have he : ∀ᵐ z : Plane ∂volume, pointwiseT m f (x-z) = T m f (x-z) :=
    hP.quasiMeasurePreserving.ae (pointwiseT_ae m hm f)
  filter_upwards [he] with z hz
  rw [weightAgreement a b φ θ hn ht,hz]

/-- The nonnegative logarithm grows when switching from last index to list size. -/
theorem logStep (n : ℕ) : 0 ≤ Real.log (2 + (n : ℝ)) ∧
    Real.log (2 + (n : ℝ)) ≤ logFactor (n+1) :=
  ⟨Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]),
   Real.log_le_log (by positivity) (by push_cast; linarith)⟩

/-- Lemma 2.1. Both translated and smoothed maximal estimates hold for either
choice of localized operator with a constant depending only on the cutoffs. -/
theorem localizedMaximal (β γ : ℝ → ℝ) (hβ : isCutoff β) (hγ : isCutoff γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 0 < a → 0 < b → ∀ M : ℕ, 1 ≤ M →
      ∀ (θ : Fin M → ℝ) (hilbert : Bool), ∃ S : Fin M → Operator 2,
        (∀ j, realizes 2 (localized β γ a b (θ j) hilbert) (S j)) ∧
        ∀ h : LP 2,
          (∀ u v : ℝ,
            maxNorm (fun j x => ENNReal.ofReal ‖S j h (x - shift a b (θ j) u v)‖) ≤
              ENNReal.ofReal (C * (1 + |u| + |v|) * logFactor M * ‖h‖)) ∧
          maxNorm (fun j => smoothed a b (θ j) (S j h)) ≤
            ENNReal.ofReal (C * logFactor M * ‖h‖) := by
  let B : Cutoff := ⟨β,hβ.1.of_le (by simp),hβ.2.1⟩
  let G : Cutoff := ⟨γ,hγ.1.of_le (by simp),hγ.2.1⟩
  obtain ⟨C,D,hC,hD,Ht,Hs⟩ := R210.Actual.paper_R210_lemma_2_1 B G
  refine ⟨max C D,hC.trans_le (le_max_left _ _),?_⟩
  intro a b ha hb M hM θ H
  cases M with
  | zero => omega
  | succ n =>
    obtain ⟨e,φ,hφ,hφ',he⟩ := sortAngles θ
    let m (i : Fin (n+1)) := rotateSymbol B G a b (φ i) 0 0 H
    have hm (i : Fin (n+1)) : R210.Actual.CompactFrequency (m i) :=
      rotate_compact B G ha hb _ _ _ _
    have hn (j : Fin (n+1)) : normal (φ (e.symm j)) = normal (θ j) ∧
        tangent (φ (e.symm j)) = tangent (θ j) := by
      simpa only [Equiv.apply_symm_apply] using he (e.symm j)
    refine ⟨fun j => TLinear (m (e.symm j)),?_,?_⟩
    · intro j
      have hx := localizedAgreement B G a b _ _ H (hn j).1 (hn j).2
      change realizes 2 (localized B.fn G.fn a b (θ j) H) _
      rw [hx]
      exact realizesTwo _
    intro f
    obtain ⟨hl,hl'⟩ := logStep n
    have hlog := hl.trans hl'
    have hmax := hC.le.trans (le_max_left C D)
    constructor
    · intro u v
      obtain ⟨hi,hb'⟩ := Ht a b u v ha hb H φ hφ hφ' n f
      refine maxFromMajorant (by positivity) hi ?_ ?_
      · apply hb'.trans
        gcongr <;> first | exact le_max_left _ _ | exact hl' | positivity
      intro j
      let i := e.symm j
      have hshift : shift a b (θ j) u v = R210.Actual.shift a b (φ i) u v := by
        unfold shift
        rw [← (hn j).1,← (hn j).2]
        rfl
      have hpt : ∀ᵐ x : Plane ∂volume,
          pointwiseT (m i) f (x - shift a b (θ j) u v) = T (m i) f (x - shift a b (θ j) u v) :=
        (measurePreserving_sub_right volume (shift a b (θ j) u v)).quasiMeasurePreserving.ae
          (pointwiseT_ae _ (hm i) f)
      filter_upwards [hpt] with x hx
      change ENNReal.ofReal ‖T (m i) f (x - shift a b (θ j) u v)‖ ≤ _
      rw [← hx,hshift]
      apply ENNReal.ofReal_le_ofReal
      exact finiteMax_ge (fun k y => ‖pointwiseT (rotateSymbol B G a b (φ k) 0 0 H)
        f (y - R210.Actual.shift a b (φ k) u v)‖) (Nat.le_of_lt_succ i.isLt) x
    · obtain ⟨hi,hb'⟩ := Hs a b ha hb H φ hφ hφ' n f
      refine maxFromMajorant (by positivity) hi ?_ ?_
      · apply hb'.trans
        gcongr <;> first | exact le_max_right _ _ | exact hl' | positivity
      intro j
      let i := e.symm j
      filter_upwards with x
      change smoothed a b (θ j) (T (m i) f) x ≤ _
      rw [smoothAgreement ha hb (hn j).1 (hn j).2 _ (hm i) f x]
      apply ENNReal.ofReal_le_ofReal
      exact finiteMax_ge (fun k y => ∫ z, kernelP a b (φ k) z *
        ‖pointwiseT (rotateSymbol B G a b (φ k) 0 0 H) f (y-z)‖)
          (Nat.le_of_lt_succ i.isLt) x

/-- Smooth symbol supported in the given rectangle, with inverse Fourier
kernel bounded by C₁ times P. -/
def admissible (C₀ C₁ a b θ : ℝ) (c : Plane) (A : Plane → ℂ) : Prop :=
  ContDiff ℝ ∞ A ∧
  (∀ ξ : Plane, A ξ ≠ 0 →
    |inner ℝ (ξ - c) (tangent θ)| ≤ C₀ * a ∧
    |inner ℝ (ξ - c) (normal θ)| ≤ C₀ * b) ∧
  ∀ z : Plane, ‖(𝓕⁻ A) z‖ ≤ C₁ * weight a b θ z

/-- The symbol of the composition of A with the closed half-space projection. -/
def cut (θ : ℝ) (c : Plane) (A : Plane → ℂ) (ξ : Plane) : ℂ :=
  if inner ℝ (ξ - c) (normal θ) ≤ 0 then A ξ else 0

/-- The L⁴ norm of the Euclidean square function of a finite family. -/
def squareNorm {M : ℕ} (X : Fin M → LP 4) : ℝ≥0∞ :=
  eLpNorm (fun x : Plane => Real.sqrt (∑ j, ‖X j x‖ ^ 2)) 4 volume

/-- Each admissible symbol defines an actual Schwartz spectrum at the sorted angle. -/
theorem spectralWitness {C₀ C₁ a b θ φ : ℝ} {c : Plane} {A : Plane → ℂ}
    (ha : 0 < a) (hb : 0 < b) (hn : normal φ = normal θ) (ht : tangent φ = tangent θ)
    (h : admissible C₀ C₁ a b θ c A) :
    ∃ s : Spectrum,
      (∀ ξ, ξ - c ∉ R210.Actual.rectangle a b φ C₀ → s ξ = 0) ∧
      (∀ z, ‖s.inverse z‖ ≤ C₁ * kernelP a b φ z) ∧
      (R210.Actual.cutSymbolSpectrum s φ c).symbol.fn = cut θ c A := by
  have hs (ξ : Plane) (hx : ξ - c ∉ R210.Actual.rectangle a b φ C₀) : A ξ = 0 := by
    by_contra hne
    apply hx
    have H := h.2.1 ξ hne
    rw [← hn,← ht,real_inner_comm (tangent φ) (ξ-c),real_inner_comm (normal φ) (ξ-c)] at H
    rw [show inner ℝ (tangent φ) (ξ-c) = tac φ (ξ-c) from R210.Actual.tangent_inner _ _,
      show inner ℝ (normal φ) (ξ-c) = coord φ (ξ-c) from R210.Actual.normal_inner _ _] at H
    exact H
  let s := R210.Actual.smoothRectangleSpectrum ha hb φ C₀ c h.1 hs
  refine ⟨s,hs,?_,?_⟩
  · intro z
    have H := h.2.2 z
    rw [weightAgreement a b φ θ hn ht] at H
    exact H
  · funext ξ
    change (if coord φ (ξ-c) ≤ 0 then (1 : ℂ) else 0) * A ξ = cut θ c A ξ
    unfold cut
    rw [← hn,real_inner_comm (normal φ) (ξ-c),
      show inner ℝ (normal φ) (ξ-c) = coord φ (ξ-c) from R210.Actual.normal_inner _ _]
    split <;> simp

/-- Identify the extended square-function norm with the finite vector norm. -/
theorem squareAgreement {M : ℕ} (X : Fin M → LP 4) :
    squareNorm X = ENNReal.ofReal (vectorNorm (fun j => ⇑(X j))) := by
  let g := fun j => ⇑(X j)
  have hm := R210.Actual.vectorRoot_mem (g := g) (fun j => Lp.memLp (X j))
  change _ = ENNReal.ofReal (eLpNorm (vectorRoot g) 4 volume).toReal
  rw [ENNReal.ofReal_toReal hm.eLpNorm_ne_top, ← eLpNorm_norm _ hm.aestronglyMeasurable]
  simp only [R210.Actual.vectorRoot_norm, squareProfile, squareNorm, g]

/-- Simultaneous permutation of a vector of L⁴ functions preserves its square norm. -/
theorem squarePermute {M : ℕ} (e : Equiv.Perm (Fin M)) (X : Fin M → LP 4) :
    squareNorm (fun i => X (e i)) = squareNorm X := by
  have he (x : Plane) : (∑ i, ‖X (e i) x‖ ^ 2) = ∑ i, ‖X i x‖ ^ 2 :=
    Equiv.sum_comp e (fun j => ‖X j x‖ ^ 2)
  simp only [squareNorm,he]

/-- Take the square root of the energy estimate and pass to extended norms. -/
theorem squareBound {n : ℕ} {C : ℝ} (hC : 0 < C) (Y X : Fin (n+1) → LP 4)
    (h : squareEnergy (fun j => ⇑(Y j)) ≤ C * Real.log (2 + (n : ℝ)) ^ 2 *
        squareEnergy (fun j => ⇑(X j))) :
    squareNorm Y ≤ ENNReal.ofReal (Real.sqrt C * logFactor (n+1)) * squareNorm X := by
  have hX := R210.Actual.vectorNorm_sq (g := fun j => ⇑(X j)) (fun j => Lp.memLp (X j))
  have hY := R210.Actual.vectorNorm_sq (g := fun j => ⇑(Y j)) (fun j => Lp.memLp (Y j))
  rw [← hX,← hY] at h
  obtain ⟨hl,hl'⟩ := logStep n
  have hlog := hl.trans hl'
  have hx := R210.Actual.vectorNorm_nonneg (fun j => ⇑(X j))
  have hy := R210.Actual.vectorNorm_nonneg (fun j => ⇑(Y j))
  rw [squareAgreement,squareAgreement,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply (pow_le_pow_iff_left₀ hy (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt hC.le]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hl' 2) hC.le) (sq_nonneg _))


/-- Proposition 3.1. The half-space cuts obey the L⁴ square estimate with
uniformity in the angles, centers, widths, admissible symbols and inputs. -/
theorem halfSpaceSquare (C₀ C₁ : ℝ) (h₀ : 0 ≤ C₀) (h₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 0 < a → 0 < b → ∀ M : ℕ, 1 ≤ M →
      ∀ (θ : Fin M → ℝ) (c : Fin M → Plane) (A : Fin M → Plane → ℂ),
        (∀ j, admissible C₀ C₁ a b (θ j) (c j) (A j)) →
        ∃ T : Fin M → Operator 4,
          (∀ j, realizes 4 (cut (θ j) (c j) (A j)) (T j)) ∧
          ∀ X : Fin M → LP 4, squareNorm (fun j => T j (X j)) ≤
            ENNReal.ofReal (C * logFactor M) * squareNorm X := by
  letI : Fact (1 ≤ ENNReal.ofReal (4 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨C,hC,H⟩ := R210.Actual.paper_R210_proposition_3_1_full C₀ C₁ h₁
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr hC,?_⟩
  intro a b ha hb M hM θ c A hA
  cases M with
  | zero => omega
  | succ n =>
    obtain ⟨e,φ,hφ,hφ',he⟩ := sortAngles θ
    choose s hs hK hm using fun i : Fin (n+1) =>
      spectralWitness ha hb (he i).1 (he i).2 (hA (e i))
    have hsorted :
        ∃ O : Fin (n+1) → Operator (ENNReal.ofReal (4 : ℝ)),
          (∀ i, realizes (ENNReal.ofReal (4 : ℝ)) (cut (θ (e i)) (c (e i)) (A (e i))) (O i)) ∧
          ∀ X : Fin (n+1) → LP (ENNReal.ofReal (4 : ℝ)),
            squareEnergy (fun j => ⇑(O j (X j))) ≤ C * Real.log (2 + (n : ℝ)) ^ 2 *
              squareEnergy (fun j => ⇑(X j)) := by
      obtain ⟨Op,hOp,hb'⟩ := H a b ha hb φ hφ hφ' n (fun i => c (e i)) s hs hK
      refine ⟨fun i => (Op i).toLinearMap,?_,hb'⟩
      intro i
      rw [← hm i]
      exact realizesExtension _ (Op i) (hOp i)
    rw [show ENNReal.ofReal (4 : ℝ) = 4 by norm_num] at hsorted
    obtain ⟨O,hO,hb'⟩ := hsorted
    refine ⟨fun j => O (e.symm j),?_,?_⟩
    · intro j
      simpa only [Equiv.apply_symm_apply] using hO (e.symm j)
    intro X
    have h := squareBound hC (fun i => O i (X (e i))) (fun i => X (e i))
      (hb' (fun i => X (e i)))
    rw [squarePermute e X] at h
    have hperm := squarePermute e (fun j => O (e.symm j) (X j))
    simp only [Equiv.symm_apply_apply] at hperm
    exact hperm.symm.le.trans h

end PalomarR210

