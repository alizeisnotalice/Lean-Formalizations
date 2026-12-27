module

public import Mathlib
public import R506.VolumeLoss

/-!
# Positive spectral divergence of convex Wigner cutoffs in high dimension

Theorem 1.1 of Peng, Tang and Zheng, Hexagon 2612.08059v1. Both conclusions
use a signed Wigner integral of a single normalized Schwartz function.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace PalomarR506

/-- Configuration space with the Euclidean inner product and Lebesgue measure. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Phase space in position and momentum coordinates, with product Lebesgue measure. -/
abbrev Phase (d : ℕ) := Space d × Space d

/-- The closed Euclidean ball in phase space, using both squared coordinate norms. -/
def phaseBall (d : ℕ) (r : ℝ) : Set (Phase d) :=
  {z | Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ≤ r}

/-- The cross-Wigner distribution in the negative two-pi Fourier convention. -/
def wigner {d : ℕ} (f g : SchwartzMap (Space d) ℂ) (z : Phase d) : ℂ :=
  ∫ y : Space d, Complex.exp ((↑(-2 * Real.pi * inner ℝ y z.2) : ℂ) * Complex.I) *
    f (z.1 + (1 / 2 : ℝ) • y) * conj (g (z.1 - (1 / 2 : ℝ) • y))

/-- The signed real diagonal pairing with the Weyl symbol of the set. -/
def signedIntegral {d : ℕ} (E : Set (Phase d)) (f : SchwartzMap (Space d) ℂ) : ℝ :=
  (∫ z in E, wigner f f z).re

/-- Compact convex body with nonempty interior in the full phase space. -/
def isBody {d : ℕ} (E : Set (Phase d)) : Prop :=
  IsCompact E ∧ Convex ℝ E ∧ (interior E).Nonempty

/-- A regular real-analytic local sublevel description with positive outward
second fundamental form, tested on all nonzero tangent vectors. -/
def analyticPositiveBoundary {d : ℕ} (E : Set (Phase d)) : Prop :=
  ∀ z ∈ frontier E, ∃ φ : Phase d → ℝ,
    AnalyticAt ℝ φ z ∧ φ z = 0 ∧ fderiv ℝ φ z ≠ 0 ∧
    (∃ U : Set (Phase d), IsOpen U ∧ z ∈ U ∧ ∀ y ∈ U, (y ∈ E ↔ φ y ≤ 0)) ∧
    ∀ v : Phase d, v ≠ 0 → fderiv ℝ φ z v = 0 →
      0 < fderiv ℝ (fderiv ℝ φ) z v v

/-- The witness at radius R, with the coefficient of the radial loss left explicit. -/
def witness (d : ℕ) (R c loss : ℝ) (E : Set (Phase d)) (f : SchwartzMap (Space d) ℂ) : Prop :=
  isBody E ∧ phaseBall d (R - loss / R ^ 3) ⊆ E ∧ E ⊆ phaseBall d R ∧
    (∫ x : Space d, ‖f x‖ ^ 2) = (1 : ℝ) ∧
    c * R ^ ((d : ℝ) - 7 / 2) ≤ signedIntegral E f

set_option maxHeartbeats 1600000

/-- The canonical rearrangement of the two coordinate blocks. -/
abbrev splitPhase (d : ℕ) : PTZ.R506.Phase d ≃L[ℝ] Phase d :=
  EuclideanSpace.sumEquivProd

/-- The same rearrangement, retaining the Hilbert sum norm in the codomain. -/
abbrev hilbertSplit (d : ℕ) : PTZ.R506.Phase d ≃ₗᵢ[ℝ] WithLp 2 (Phase d) :=
  PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin d ⊕ Fin d => ℝ)

/-- Splitting coordinates does not change the normalization of Lebesgue measure. -/
theorem splitVolume (d : ℕ) : MeasurePreserving (splitPhase d) volume volume :=
  (WithLp.volume_preserving_ofLp (Space d) (Space d)).comp (hilbertSplit d).measurePreserving

/-- Closed Euclidean balls are carried to the specified radial sublevel sets. -/
theorem splitBall (d : ℕ) (r : ℝ) :
    splitPhase d '' Metric.closedBall 0 r = phaseBall d r := by
  ext z
  obtain ⟨y,rfl⟩ := (splitPhase d).surjective z
  rw [(splitPhase d).injective.mem_set_image, Metric.mem_closedBall, dist_zero_right]
  have h := WithLp.prod_norm_eq_of_L2 (hilbertSplit d y)
  rw [LinearIsometryEquiv.norm_map] at h
  change ‖y‖ ≤ r ↔ Real.sqrt (‖(hilbertSplit d y).fst‖ ^ 2 + ‖(hilbertSplit d y).snd‖ ^ 2) ≤ r
  rw [h]

/-- Negating the integration variable shows the diagonal Wigner distribution is real. -/
theorem diagonalReal {d : ℕ} (f : SchwartzMap (Space d) ℂ) (z : Phase d) :
    ((wigner f f z).re : ℂ) = wigner f f z := by
  apply Complex.conj_eq_iff_re.mp
  unfold wigner
  rw [← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with y
  simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
    starRingEnd_self_apply, inner_neg_left, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  have hh : ((↑(-2 * Real.pi * inner ℝ y z.2) : ℂ) * -Complex.I) =
      (↑(-2 * Real.pi * -inner ℝ y z.2) : ℂ) * Complex.I := by push_cast; ring
  rw [hh]
  ring

/-- Transfer the signed quadratic integral to product coordinates.
The real-valued integrand identity avoids any assumption on a complex integral. -/
theorem signedAgreement {d : ℕ} (E : Set (PTZ.R506.Phase d)) (f : SchwartzMap (Space d) ℂ) :
    signedIntegral (splitPhase d '' E) f = PTZ.R506.signedCutoff E f := by
  unfold signedIntegral
  rw [(splitVolume d).setIntegral_image_emb (splitPhase d).toHomeomorph.measurableEmbedding]
  have he : (fun z => wigner f f (splitPhase d z)) =
      (fun z => ((wigner f f (splitPhase d z)).re : ℂ)) :=
    funext fun z => (diagonalReal f _).symm
  rw [he,integral_complex_ofReal,Complex.ofReal_re]
  rfl

/-- Linear coordinate transport sends a regular analytic defining function to
another one, with its Hessian pulled back on both arguments. -/
theorem analyticTransport {d : ℕ} {E : Set (PTZ.R506.Phase d)}
    (h : PTZ.R506.regularAnalyticPositive E) :
    analyticPositiveBoundary (splitPhase d '' E) := by
  obtain ⟨F,hF,hE,hr⟩ := h
  let L := (splitPhase d).symm.toContinuousLinearMap
  let φ : Phase d → ℝ := F ∘ L
  have he : splitPhase d '' E = {x | φ x ≤ 0} := by
    ext x
    obtain ⟨y,rfl⟩ := (splitPhase d).surjective x
    rw [(splitPhase d).injective.mem_set_image, hE]
    change F y ≤ 0 ↔ F ((splitPhase d).symm (splitPhase d y)) ≤ 0
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have ha (x) : AnalyticAt ℝ φ x := (hF (L x)).comp (L.analyticAt x)
  have h₁ (x) : fderiv ℝ φ x = (fderiv ℝ F (L x)).comp L :=
    ((hF (L x)).differentiableAt.hasFDerivAt.comp x L.hasFDerivAt).fderiv
  let B := (ContinuousLinearMap.compL ℝ (Phase d) (PTZ.R506.Phase d) ℝ).flip L
  have h₂ (x v : Phase d) :
      fderiv ℝ (fderiv ℝ φ) x v v = fderiv ℝ (fderiv ℝ F) (L x) (L v) (L v) := by
    have hder : fderiv ℝ φ = B ∘ (fderiv ℝ F ∘ L) := funext h₁
    have ht := B.hasFDerivAt.comp x
      ((hF (L x)).fderiv.differentiableAt.hasFDerivAt.comp x L.hasFDerivAt)
    rw [hder,ht.fderiv]
    rfl
  rw [he]
  intro x hx
  have hzero : φ x = 0 := frontier_le_subset_eq
    (continuous_iff_continuousAt.mpr (fun y => (ha y).continuousAt)) continuous_const hx
  obtain ⟨hn,hp⟩ := hr (L x) hzero
  refine ⟨φ,ha x,hzero,?_,⟨Set.univ,isOpen_univ,Set.mem_univ _,fun _ _ => Iff.rfl⟩,?_⟩
  · intro hz
    apply hn
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨v,rfl⟩ := (splitPhase d).symm.surjective y
    change fderiv ℝ F (L x) (L v) = 0
    change ((fderiv ℝ F (L x)).comp L) v = 0
    rw [← h₁,hz]
    rfl
  · intro v hv ht
    rw [h₂]
    apply hp (L v)
    · exact fun heq => hv ((splitPhase d).symm.injective (heq.trans (map_zero (splitPhase d).symm).symm))
    · rw [h₁] at ht
      exact ht

/-- Transport a full-dimensional witness, obtaining interior from the inner ball. -/
theorem witnessTransport {d : ℕ} {E : Set (PTZ.R506.Phase d)} {R c loss : ℝ}
    {f : SchwartzMap (Space d) ℂ} (hc : IsCompact E) (hv : Convex ℝ E)
    (hp : 0 < R - loss / R ^ 3)
    (hi : Metric.closedBall 0 (R - loss / R ^ 3) ⊆ E)
    (ho : E ⊆ Metric.closedBall 0 R) (hn : PTZ.R506.mass f = 1)
    (hl : c * R ^ ((d : ℝ) - 7 / 2) ≤ PTZ.R506.signedCutoff E f) :
    witness d R c loss (splitPhase d '' E) f := by
  have h0 : (0 : PTZ.R506.Phase d) ∈ interior E :=
    interior_maximal (Metric.ball_subset_closedBall.trans hi) Metric.isOpen_ball
      (Metric.mem_ball_self hp)
  refine ⟨⟨hc.image (splitPhase d).continuous,hv.linear_image (splitPhase d).toLinearEquiv.toLinearMap,
    ?_⟩,?_,?_,hn,?_⟩
  · change (interior ((splitPhase d).toHomeomorph '' E)).Nonempty
    rw [← (splitPhase d).toHomeomorph.image_interior]
    exact ⟨_,Set.mem_image_of_mem _ h0⟩
  · rw [← splitBall]
    exact Set.image_mono hi
  · rw [← splitBall]
    exact Set.image_mono ho
  · rw [signedAgreement]
    exact hl

/-- Theorem 1.1. Both the compact convex and the analytic positively curved
families exist at every sufficiently large real radius, with dimension-only constants. -/
theorem positiveSpectralDivergence (d : ℕ) (hd : 4 ≤ d) :
    ∃ c c' R₀ : ℝ, 0 < c ∧ 0 < c' ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      (∃ (E : Set (Phase d)) (f : SchwartzMap (Space d) ℂ),
        witness d R c (1 / 10000) E f) ∧
      (∃ (E : Set (Phase d)) (f : SchwartzMap (Space d) ℂ),
        witness d R c' (2 / 10000) E f ∧ analyticPositiveBoundary E) := by
  obtain ⟨c,r,hc,hr,h⟩ := PTZ.R506.theorem_1_1 d hd
  obtain ⟨c',r',hc',hr',h'⟩ := PTZ.R506.theorem_1_1_analytic d hd
  refine ⟨c,c',max r r',hc,hc',hr.trans (le_max_left _ _),?_⟩
  intro R hR
  obtain ⟨hu,hu'⟩ := max_le_iff.mp hR
  obtain ⟨hp,hq⟩ := PTZ.R506.h_parameters (hr.trans hu)
  have he : PTZ.R506.hscale R = (1 / 10000) / R ^ 3 := by
    unfold PTZ.R506.hscale
    rw [show (-3 : ℤ) = -(↑(3 : ℕ) : ℤ) by decide,zpow_neg,zpow_natCast,div_eq_mul_inv _ (R ^ 3)]
  have he' : 2 * PTZ.R506.hscale R = (2 / 10000) / R ^ 3 := by rw [he]; ring
  constructor
  · obtain ⟨E,f,hK,hV,hi,ho,hn,hl⟩ := h R hu
    rw [he] at hi
    exact ⟨_,f,witnessTransport hK hV (by rw [← he]; linarith) hi ho hn hl⟩
  · obtain ⟨E,f,hK,hV,ha,hi,ho,hn,hl⟩ := h' R hu'
    rw [he'] at hi
    exact ⟨_,f,witnessTransport hK hV (by rw [← he']; linarith) hi ho hn hl,
      analyticTransport ha⟩


/-- The same coordinate transport preserves actual volume of every set. -/
theorem splitRealVolume {d : ℕ} (E : Set (PTZ.R506.Phase d)) :
    volume.real (splitPhase d '' E) = volume.real E := by
  have h := (splitVolume d).measure_preimage_emb
    (splitPhase d).toHomeomorph.measurableEmbedding (splitPhase d '' E)
  rw [Set.preimage_image_eq _ (splitPhase d).injective] at h
  exact congrArg ENNReal.toReal h.symm

/-- A positive signed integral rules out empty interior for the compact convex source body. -/
theorem signedBodyInterior {d : ℕ} {E : Set (PTZ.R506.Phase d)} (f : SchwartzMap (Space d) ℂ)
    (hK : IsCompact E) (hV : Convex ℝ E) (hp : 0 < PTZ.R506.signedCutoff E f) :
    (interior E).Nonempty := by
  by_contra hN
  have hE : interior E = ∅ := Set.not_nonempty_iff_eq_empty.mp hN
  have hZ : volume E = 0 := by
    simpa [frontier, hK.isClosed.closure_eq, hE] using hV.addHaar_frontier (volume : Measure (PTZ.R506.Phase d))
  have hr : (volume : Measure (PTZ.R506.Phase d)).restrict E = 0 := Measure.restrict_eq_zero.mpr hZ
  unfold PTZ.R506.signedCutoff at hp
  simp [hr] at hp

/-- Section 5: the exact critical volume power, with all large radii retained. -/
theorem criticalVolumeFamily (d : ℕ) (hd : 4 ≤ d) :
    ∃ c R₀ : ℝ, 0 < c ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∃ (E : Set (Phase d)) (f : SchwartzMap (Space d) ℂ),
        isBody E ∧ analyticPositiveBoundary E ∧
        phaseBall d (R - (2 / 10000 : ℝ) / R ^ 3) ⊆ E ∧ E ⊆ phaseBall d R ∧
        (∫ x : Space d, ‖f x‖ ^ 2) = (1 : ℝ) ∧
        c * (volume.real E) ^ ((2 * (d : ℝ) - 7) / (4 * d)) ≤ signedIntegral E f := by

  obtain ⟨c,R₀,hc,hR₀,h⟩ := PTZ.R506.critical_volume_family d hd
  refine ⟨c,R₀,hc,hR₀,?_⟩
  intro R hR
  obtain ⟨E,f,hK,hV,hA,hi,ho,hn,hl⟩ := h R hR
  have hR1 : 1 ≤ R := hR₀.trans hR
  have he : PTZ.R506.hscale R = (1 / 10000) / R ^ 3 := by
    unfold PTZ.R506.hscale
    rw [show (-3 : ℤ) = -(↑(3 : ℕ) : ℤ) by decide,zpow_neg,zpow_natCast,div_eq_mul_inv _ (R ^ 3)]
  have he' : 2 * PTZ.R506.hscale R = (2 / 10000) / R ^ 3 := by rw [he]; ring
  rw [he'] at hi
  have hp : 0 < R - (2 / 10000 : ℝ) / R ^ 3 := by
    rw [← he']
    linarith [(PTZ.R506.h_parameters hR1).2]
  have hNonneg : 0 ≤ PTZ.R506.signedCutoff E f := by
    exact le_trans (mul_nonneg hc.le (Real.rpow_nonneg MeasureTheory.measureReal_nonneg _)) hl
  have hW := witnessTransport (R:=R) (c:=0) (loss:=2/10000) hK hV hp hi ho hn
    (by simpa only [zero_mul] using hNonneg)
  refine ⟨splitPhase d '' E,f,hW.1,analyticTransport hA,hW.2.1,hW.2.2.1,hW.2.2.2.1,?_⟩
  rw [splitRealVolume,signedAgreement]
  exact hl

/-- Section 5: every smaller volume exponent fails with arbitrary positive prefactor. -/
theorem noVolumeLoss (d : ℕ) (hd : 4 ≤ d) (δ M : ℝ)
    (hδ : δ < (2 * (d : ℝ) - 7) / (4 * d)) (hM : 0 < M) :
    ∃ (E : Set (Phase d)) (f : SchwartzMap (Space d) ℂ),
      isBody E ∧ analyticPositiveBoundary E ∧
      (∫ x : Space d, ‖f x‖ ^ 2) = (1 : ℝ) ∧
      M * (volume.real E) ^ δ < signedIntegral E f := by

  obtain ⟨E,f,hK,hV,hA,hn,hl⟩ := PTZ.R506.no_volume_loss d hd δ M hδ hM
  have hPos : 0 < PTZ.R506.signedCutoff E f :=
    lt_of_le_of_lt (mul_nonneg hM.le (Real.rpow_nonneg MeasureTheory.measureReal_nonneg _)) hl
  have hIn := signedBodyInterior f hK hV hPos
  refine ⟨splitPhase d '' E,f,⟨hK.image (splitPhase d).continuous,
    hV.linear_image (splitPhase d).toLinearEquiv.toLinearMap,?_⟩,analyticTransport hA,hn,?_⟩
  · change (interior ((splitPhase d).toHomeomorph '' E)).Nonempty
    rw [← (splitPhase d).toHomeomorph.image_interior]
    exact hIn.image _
  · rw [splitRealVolume,signedAgreement]
    exact hl

end PalomarR506

