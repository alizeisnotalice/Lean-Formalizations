module

public import Mathlib
public import R366.PaperMainActual
public import R366.FrameLemmaGeneric
public import R366.GaussianZakActual
public import R366.TorusBoundary

/-!
# Gaussian Gabor phase retrieval at critical density

The four numbered results in Peng, Tang and Zheng, Hexagon 2612.07571v1.
The half-open unit square represents the torus with its probability measure.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ComplexConjugate Topology

namespace PalomarR366

/-- Complex signals on the real line, modulo almost everywhere equality. -/
abbrev Signal := Lp ℂ 2 (volume : Measure ℝ)

/-- The planar lattice point indexed by a pair of integers in the basis a,b. -/
def latticePoint (a b : ℝ × ℝ) (k : ℤ × ℤ) : ℝ × ℝ :=
  ((k.1 : ℝ) * a.1 + (k.2 : ℝ) * b.1, (k.1 : ℝ) * a.2 + (k.2 : ℝ) * b.2)

/-- Fundamental cell area, allowing either orientation. -/
def covolume (a b : ℝ × ℝ) : ℝ :=
  |a.1 * b.2 - a.2 * b.1|

/-- The character with positive two-pi phase. -/
def wave (s : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * s) * Complex.I)

/-- The normalized real Gaussian window. -/
def window (t : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * t ^ 2)

/-- Gaussian Gabor sample with the signal in the linear argument. -/
def sample (f : Signal) (z : ℝ × ℝ) : ℂ :=
  ∫ t : ℝ, f t * conj (wave (z.2 * t) * (window (t - z.1) : ℂ))

/-- Uniqueness up to phase against every competitor in the same space. -/
def uniquenessSet {H J : Type*} [SMul ℂ H] (T : H → J → ℂ) : Set H :=
  {f | ∀ h : H, (∀ j : J, ‖T h j‖ = ‖T f j‖) → ∃ ω : ℂ, ‖ω‖ = 1 ∧ h = ω • f}

/-- The uniqueness set for all samples on the lattice with basis a,b. -/
def uniqueSignals (a b : ℝ × ℝ) : Set Signal :=
  uniquenessSet (fun f k => sample f (latticePoint a b k))

/-- One magnitude is the convergent sum of all other magnitudes. -/
def hasDominantSample (a b : ℝ × ℝ) (f : Signal) : Prop :=
  ∃ j : ℤ × ℤ, HasSum
    (fun k : {k : ℤ × ℤ // k ≠ j} => ‖sample f (latticePoint a b k.val)‖)
    ‖sample f (latticePoint a b j)‖

set_option maxHeartbeats 1800000

/-- Measurements in the direct integer basis of the planar lattice. -/
def directSamples (a b : ℝ × ℝ) (f : Signal) (k : ℤ × ℤ) : ℂ :=
  sample f (latticePoint a b k)

/-- The normalized Gabor integral is the inner product with the actual L² atom. -/
theorem sampleIntegral (f : Signal) (z : ℝ × ℝ) :
    sample f z = inner ℂ
      (R366.realGaborAtom (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)
        R366.one_gamma_positive z.1 z.2) f := by
  rw [sample,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [R366.realGaborAtom_ae (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)
    R366.one_gamma_positive z.1 z.2] with t ht
  have he : wave (z.2 * t) * (window (t - z.1) : ℂ) =
      R366.realGaborFunction (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) 1 z.1 z.2 t := by
    unfold wave window R366.realGaborFunction
    rw [Complex.ofReal_mul (2 ^ (1/4 : ℝ)) (Real.exp _), Complex.ofReal_exp]
    have hp : (↑(2 * Real.pi * (z.2 * t)) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I * (z.2 : ℂ) * t := by push_cast; ring
    have hg : (↑(-Real.pi * (t - z.1) ^ 2) : ℂ) =
        -Real.pi * (1 : ℂ) * ((t : ℂ) - z.1) ^ 2 := by push_cast; ring
    rw [hp,hg]
    ring
  rw [ht, he, RCLike.inner_apply]

/-- Reindex the actual samples by the metaplectic proof's frequency convention. -/
theorem latticeAgreement (a b : ℝ × ℝ) :
    R366.latticeSamples (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) R366.one_gamma_positive
        (R366.planeMatrix a.1 b.1 a.2 b.2) =
      fun f k => directSamples a b f (R366.physicalIndexEquiv k) := by
  funext f k
  have h : R366.planeMatrix a.1 b.1 a.2 b.2 (R366.latticeIndex k) =
      latticePoint a b (R366.physicalIndexEquiv k) := by
    simp only [R366.planeMatrix, R366.latticeIndex, R366.physicalIndexEquiv,
      latticePoint, Equiv.coe_fn_mk]
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)
  unfold R366.latticeSamples directSamples
  rw [h,sampleIntegral]

/-- Dominance includes convergence, so the equality is exactly a HasSum statement. -/
theorem dominanceAgreement (a b : ℝ × ℝ) (f : Signal) :
    (∃ j, R366.DominantAt (fun k => directSamples a b f (R366.physicalIndexEquiv k)) j) ↔
      hasDominantSample a b f := by
  constructor
  · rintro ⟨j,hj⟩
    have h := (R366.dominant_reindex (directSamples a b f) R366.physicalIndexEquiv j).mp hj
    refine ⟨R366.physicalIndexEquiv j,?_⟩
    change HasSum (fun k : {k : ℤ × ℤ // k ≠ R366.physicalIndexEquiv j} =>
      ‖directSamples a b f k.val‖) ‖directSamples a b f (R366.physicalIndexEquiv j)‖
    rw [h.2]
    exact h.1.hasSum
  · rintro ⟨j,hj⟩
    obtain ⟨k,rfl⟩ := R366.physicalIndexEquiv.surjective j
    exact ⟨k,(R366.dominant_reindex (directSamples a b f) R366.physicalIndexEquiv k).mpr
      ⟨hj.summable,hj.tsum_eq.symm⟩⟩

/-- Theorem 1.1. The full lattice trichotomy, including the topology of the
uniqueness set and the exact equality criterion at covolume one. -/
theorem latticeTrichotomy (a b : ℝ × ℝ) (hfull : 0 < covolume a b) :
    (covolume a b < 1 →
      Dense (uniqueSignals a b) ∧ IsGδ (uniqueSignals a b) ∧
      Dense (uniqueSignals a b)ᶜ ∧ IsMeagre (uniqueSignals a b)ᶜ) ∧
    (covolume a b = 1 →
      IsClosed (uniqueSignals a b) ∧ IsNowhereDense (uniqueSignals a b) ∧
      (∃ f ∈ uniqueSignals a b, f ≠ 0) ∧ (0 : Signal) ∈ uniqueSignals a b ∧
      ∀ f : Signal, f ≠ 0 → (f ∈ uniqueSignals a b ↔ hasDominantSample a b f)) ∧
    (1 < covolume a b → uniqueSignals a b = ∅) := by
  have hd : a.1 * b.2 - b.1 * a.2 ≠ 0 := by
    unfold covolume at hfull
    rw [mul_comm b.1 a.2]
    exact abs_pos.mp hfull
  have H := R366.paper_main_theorem hd
  dsimp only at H
  rw [latticeAgreement a b,R366.uniqueness_reindex,mul_comm b.1 a.2] at H
  refine ⟨H.1,?_,H.2.2⟩
  intro hv
  obtain ⟨hc,hn,hz,⟨f,hf,hu⟩,hdm⟩ := H.2.1 hv
  refine ⟨hc,hn,⟨f,hu,hf⟩,hz,?_⟩
  intro g _
  exact (hdm g).trans (dominanceAgreement a b g)


/-- Lemma 2.1. A bounded linear measurement map bounded below on a separable
complex Hilbert space has a G-delta set of phase-unique vectors. -/
theorem frameUniquenessGdelta {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [Countable J] (T : H →L[ℂ] lp (fun _ : J => ℂ) 2)
    (hlower : ∃ c : ℝ, 0 < c ∧ ∀ f : H, c * ‖f‖ ≤ ‖T f‖) :
    IsGδ (uniquenessSet (fun (f : H) (j : J) => T f j)) := by
  obtain ⟨c,hc,hl⟩ := hlower
  apply R366.frame_generic_unique_Gdelta T (inv_pos.mpr hc)
  intro f
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hl f)

/-- Representatives of the flat unit torus. -/
def cell : Set (ℝ × ℝ) := Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1

/-- The flat torus distance to the center on the chosen cell. -/
def centerDistance (z : ℝ × ℝ) : ℝ :=
  Real.sqrt ((z.1 - 1 / 2) ^ 2 + (z.2 - 1 / 2) ^ 2)

/-- The k-th Zak summand of the transformed Gaussian window. -/
def zakTerm (γ C : ℂ) (z : ℝ × ℝ) (k : ℤ) : ℂ :=
  C * Complex.exp (-(Real.pi : ℂ) * γ * ((z.1 - (k : ℝ) : ℝ) : ℂ) ^ 2) *
    wave ((k : ℝ) * z.2)

/-- Match the explicit exponential in a Zak summand to the theta-series convention. -/
theorem zakTermAgreement (γ C : ℂ) (z : ℝ × ℝ) (k : ℤ) :
    zakTerm γ C z k =
      C * Complex.exp (-Real.pi * γ * ((z.1 : ℂ) - k) ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I * k * z.2) := by
  unfold zakTerm wave
  push_cast
  congr 2
  ring

/-- The actual Zak series is absolutely convergent at each point. -/
theorem zakConverges (γ C : ℂ) (hγ : 0 < γ.re) (z : ℝ × ℝ) :
    Summable (zakTerm γ C z) := by
  have hτ : 0 < (Complex.I * γ).im := by simpa using hγ
  have h := (R366.theta_summable _ ((z.2 : ℂ) - Complex.I * γ * z.1) hτ).mul_left
    (C * Complex.exp (-Real.pi * γ * (z.1 : ℂ) ^ 2))
  apply h.congr
  intro k
  rw [zakTermAgreement, R366.gaussian_series_term]

/-- The Zak sum is the amplitude times the normalized theta expression. -/
theorem zakSum (γ C : ℂ) (z : ℝ × ℝ) :
    (∑' k : ℤ, zakTerm γ C z k) =
      C * R366.gaussianZakC 1 γ ⟨z.1,z.2⟩ := by
  simp_rw [zakTermAgreement]
  rw [R366.gaussian_series_eq]
  change R366.gaussianZak C γ z.1 z.2 = C * R366.gaussianZak 1 γ z.1 z.2
  unfold R366.gaussianZak
  ring

/-- Lemma 3.1. The Zak modulus is comparable to the distance to the central
zero, uniformly in the nonzero complex amplitude and with constants depending on γ. -/
theorem zakSimpleZero (γ : ℂ) (hγ : 0 < γ.re) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ C : ℂ, C ≠ 0 → ∀ z ∈ cell,
      Summable (zakTerm γ C z) ∧
      a * ‖C‖ * centerDistance z ≤ ‖∑' k : ℤ, zakTerm γ C z k‖ ∧
      ‖∑' k : ℤ, zakTerm γ C z k‖ ≤ b * ‖C‖ * centerDistance z := by
  obtain ⟨a,b,ha,hb,h⟩ := R366.gaussianZakC_comparable (C := 1) one_ne_zero hγ
  refine ⟨a,b,ha,hb,?_⟩
  intro C _ z hz
  let w : ℂ := ⟨z.1,z.2⟩
  have hw : w ∈ R366.zakSquare := ⟨⟨hz.1.1,hz.1.2.le⟩,⟨hz.2.1,hz.2.2.le⟩⟩
  have hd : ‖w - R366.zakStar‖ = centerDistance z := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp [w, R366.zakStar, centerDistance, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]
    <;> ring_nf
  obtain ⟨hl,hu⟩ := h w hw
  rw [hd] at hl hu
  refine ⟨zakConverges γ C hγ z,?_⟩
  rw [zakSum, norm_mul]
  constructor
  · exact (show a * ‖C‖ * centerDistance z = ‖C‖ * (a * centerDistance z) by ring).le.trans
      (mul_le_mul_of_nonneg_left hl (norm_nonneg C))
  · exact (mul_le_mul_of_nonneg_left hu (norm_nonneg C)).trans_eq (by ring)

/-- The torus distance to the origin on the half-open cell. -/
def originDistance (z : ℝ × ℝ) : ℝ :=
  Real.sqrt ((min z.1 (1 - z.1)) ^ 2 + (min z.2 (1 - z.2)) ^ 2)

/-- Membership in the weighted range R of equation (3.1), with a null-point
value for division at the origin. -/
def inRange (h : ℝ × ℝ → ℂ) : Prop :=
  MemLp h 2 (volume.restrict cell) ∧
    MemLp (fun z => h z / (originDistance z : ℂ)) 2 (volume.restrict cell)

/-- Fourier coefficient with the negative two-pi phase and unit cell volume. -/
def coefficient (h : ℝ × ℝ → ℂ) (k : ℤ × ℤ) : ℂ :=
  ∫ z in cell, h z * wave (-((k.1 : ℝ) * z.1 + (k.2 : ℝ) * z.2))

/-- A Fourier coefficient multiplied by the heat weight at time t. -/
def heatTerm (h : ℝ × ℝ → ℂ) (t : ℝ) (k : ℤ × ℤ) : ℂ :=
  (Real.exp (-4 * Real.pi ^ 2 * t * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) : ℂ) *
    coefficient h k

/-- Probability measure used on each circle factor. -/
local instance unitCircleMeasure : MeasureSpace UnitAddCircle := ⟨R366.torusHaar⟩
/-- The normalized Haar measure is a probability measure. -/
local instance unitCircleProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Torus coordinates in the interval (0,1], equivalent modulo null sets to [0,1). -/
def reps (z : R366.Torus2) : ℝ × ℝ :=
  (R366.intRep 0 (z 0),R366.intRep 0 (z 1))

/-- Coordinate representatives carry torus probability measure to the unit cell. -/
theorem repsPreserve : MeasurePreserving reps volume (volume.restrict cell) := by
  have h : MeasurePreserving (R366.intRep 0) R366.torusHaar
      (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    rw [restrict_Ico_eq_restrict_Ioc]
    simpa only [zero_add] using R366.intRep_measurePreserving 0
  let E := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => UnitAddCircle)
  have hE : MeasurePreserving E volume (R366.torusHaar.prod R366.torusHaar) :=
    measurePreserving_piFinTwo (fun _ => R366.torusHaar)
  unfold cell
  rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  exact (h.prod h).comp hE

/-- Each representative determines its point on the torus uniquely. -/
theorem repsEmbed : MeasurableEmbedding reps := by
  apply repsPreserve.measurable.measurableEmbedding
  intro z w h
  have hc (u v : UnitAddCircle) (he : R366.intRep 0 u = R366.intRep 0 v) : u = v := by
    rw [← R366.intRep_coe 0 u, ← R366.intRep_coe 0 v, he]
  funext i
  fin_cases i
  · exact hc _ _ (congrArg Prod.fst h)
  · exact hc _ _ (congrArg Prod.snd h)

/-- Squared distance to zero in one circle coordinate via centered representatives. -/
theorem centeredSquare (u : UnitAddCircle) :
    R366.centerRep u ^ 2 = (min (R366.intRep 0 u) (1 - R366.intRep 0 u)) ^ 2 := by
  let x := R366.intRep 0 u
  have hx : x ∈ Set.Ioc (0 : ℝ) 1 := by simpa only [zero_add] using R366.intRep_mem 0 u
  change R366.centerRep u ^ 2 = (min x (1 - x)) ^ 2
  have hcoe : (x : UnitAddCircle) = u := R366.intRep_coe _ _
  by_cases h : x ≤ 1 / 2
  · have hm : x ∈ Set.Ioc (-1/2 : ℝ) (1/2) := ⟨by linarith [hx.1],h⟩
    rw [min_eq_left (by linarith : x ≤ 1 - x),← hcoe,R366.centerRep_ofReal hm]
  · have hm : x - 1 ∈ Set.Ioc (-1/2 : ℝ) (1/2) := ⟨by linarith,by linarith [hx.2]⟩
    have hc : ((x-1 : ℝ) : UnitAddCircle) = u := by
      rw [AddCircle.coe_sub,AddCircle.coe_period,sub_zero,hcoe]
    rw [min_eq_right (by linarith : 1 - x ≤ x), ← hc, R366.centerRep_ofReal hm]
    ring

/-- The torus radius in the weighted space equals the cell distance. -/
theorem radiusAgreement (z : R366.Torus2) :
    R366.torusRad z = originDistance (reps z) := by
  simp only [R366.torusRad, centeredSquare, originDistance, reps]

/-- The negative Fourier character on the torus has precisely the cell phase. -/
theorem waveAgreement (z : R366.Torus2) (k : ℤ × ℤ) :
    UnitAddTorus.mFourier (-(R366.z2Fin k)) z =
      wave (-((k.1 : ℝ) * (reps z).1 + (k.2 : ℝ) * (reps z).2)) := by
  have hc (u : UnitAddCircle) (n : ℤ) : AddCircle.fourier n u =
      Complex.exp (2 * Real.pi * Complex.I * n * R366.intRep 0 u) := by
    have h := AddCircle.fourier_coe_apply (T := 1) (n := n) (x := R366.intRep 0 u)
    rw [R366.intRep_coe,Complex.ofReal_one,div_one] at h
    exact h
  change (∏ i : Fin 2, AddCircle.fourier (-(R366.z2Fin k) i) (z i)) = _
  rw [Fin.prod_univ_two,hc,hc,← Complex.exp_add]
  unfold wave
  congr 1
  simp [R366.z2Fin,reps]
  <;> ring

/-- Pulling back a cell function identifies its coefficients with Haar Fourier coefficients. -/
theorem coefficientAgreement (h : ℝ × ℝ → ℂ) (f : R366.TorusL2)
    (he : ⇑f =ᵐ[volume] h ∘ reps) (k : ℤ × ℤ) :
    R366.torusFourier f k = coefficient h k := by
  rw [R366.torusFourier_apply,UnitAddTorus.mFourierCoeff,coefficient,
    ← repsPreserve.integral_comp repsEmbed]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  simp only [waveAgreement,hz,smul_eq_mul,Function.comp_apply,mul_comm]

/-- Lemma 4.1. The absolutely convergent heat sums of every element of R
tend to zero from positive times, without an unweighted summability hypothesis. -/
theorem heatBoundary (h : ℝ × ℝ → ℂ) (hh : inRange h) :
    (∀ t : ℝ, 0 < t → Summable (fun k => ‖heatTerm h t k‖)) ∧
    Tendsto (fun t => ∑' k : ℤ × ℤ, heatTerm h t k) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hm : MemLp (h ∘ reps) 2 volume := hh.1.comp_measurePreserving repsPreserve
  let f : R366.TorusL2 := hm.toLp (h ∘ reps)
  have he : ⇑f =ᵐ[volume] h ∘ reps := hm.coeFn_toLp
  have hw : R366.ToroidalWeightedRange f := by
    apply (hh.2.comp_measurePreserving repsPreserve).ae_eq
    filter_upwards [he] with z hz
    simp only [R366.weightedQuot, hz, radiusAgreement, Function.comp_apply]
  have H := R366.toroidal_abel_boundary f hw
  unfold R366.SatisfiesBoundaryIdentity at H
  simp_rw [coefficientAgreement h f he] at H
  exact ⟨fun t ht => (H.1 t ht).norm,H.2⟩

end PalomarR366

