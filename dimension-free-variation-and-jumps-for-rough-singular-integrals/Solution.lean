module

public import Mathlib
public import R324.ActualSourceTailAllLp

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace PTZ.R324

/-- Euclidean space of dimension d. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Angular variables on the Euclidean unit sphere. -/
abbrev Direction (d : ℕ) := ↥(sphere (0 : Space d) 1)

/-- Surface probability from polar decomposition of Lebesgue measure. -/
def sigma (d : ℕ) : Measure (Direction d) :=
  let μ := (volume : Measure (Space d)).toSphere
  (μ univ)⁻¹ • μ

/-- Young function used for the L log L class. -/
def phi (u : ℝ) : ℝ := u * Real.log (Real.exp 1 + u)

variable {d : ℕ}

/-- Luxemburg norm. The infimum of an empty admissible set is infinity. -/
def lux (Ω : Direction d → ℂ) : ℝ≥0∞ :=
  ⨅ (a : ℝ) (_ : 0 < a)
    (_ : (∫⁻ θ, ENNReal.ofReal (phi (‖Ω θ‖ / a)) ∂sigma d) ≤ 1), ENNReal.ofReal a

/-- An angular L log L kernel satisfying mean zero. Real kernels embed into the complex ones. -/
def Angular (Ω : Direction d → ℂ) : Prop :=
  AEStronglyMeasurable Ω (sigma d) ∧ lux Ω < ∞ ∧ (∫ θ, Ω θ ∂sigma d) = 0

/-- The finite annular integral in (1), in polar coordinates. -/
def annulus (Ω : Direction d → ℂ) (f : Space d → ℂ) (x : Space d) (ε R : ℝ) : ℂ :=
  ∫ θ, Ω θ * (∫ r in Ioo ε R, r⁻¹ • f (x - r • (θ : Space d))) ∂sigma d

/-- The full tail above a positive cutoff. -/
def tail (Ω : Direction d → ℂ) (f : Space d → ℂ) (x : Space d) (ε : ℝ) : ℂ :=
  ∫ θ, Ω θ * (∫ r in Ioi ε, r⁻¹ • f (x - r • (θ : Space d))) ∂sigma d

/-- Absolute tail integrability at a point, simultaneously for all positive cutoffs. -/
def HasTails (Ω : Direction d → ℂ) (f : Space d → ℂ) (x : Space d) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Integrable (fun z : Direction d × ℝ => Ω z.1 * (z.2⁻¹ • f (x - z.2 • (z.1 : Space d))))
      ((sigma d).prod (volume.restrict (Ioi ε)))

/-- An ordered list of disjoint intervals, permitting a common endpoint. -/
def OrderedPairs {m : ℕ} (s t : Fin m → ℝ) : Prop :=
  (∀ i, 0 < s i ∧ s i < t i) ∧ ∀ i j, i < j → t i ≤ s j

/-- The q-variation of a scalar path on the positive real axis. -/
def variation (q : ℝ) (a : ℝ → ℂ) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (_ : 1 ≤ m) (s : Fin m → ℝ) (t : Fin m → ℝ) (_ : OrderedPairs s t),
    (∑ i : Fin m, ENNReal.ofReal ‖a (t i) - a (s i)‖ ^ q) ^ (1 / q)

/-- The strict disjoint-pair jump count, with the empty list contributing zero. -/
def jumps (lam : ℝ) (a : ℝ → ℂ) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (s : Fin m → ℝ) (t : Fin m → ℝ) (_ : OrderedPairs s t)
    (_ : ∀ i, lam < ‖a (t i) - a (s i)‖), (m : ℝ≥0∞)

/-- Lᵖ norm of the pointwise maximal annular truncation. -/
def maximalNorm (p : ℝ) (Ω : Direction d → ℂ) (f : Space d → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun x => ⨆ (ε : ℝ) (R : ℝ) (_ : 0 < ε) (_ : ε < R),
    ENNReal.ofReal ‖annulus Ω f x ε R‖) (ENNReal.ofReal p) volume

/-- Lᵖ norm of the variation of the path of tails. -/
def variationNorm (p q : ℝ) (Ω : Direction d → ℂ) (f : Space d → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun x => variation q (tail Ω f x)) (ENNReal.ofReal p) volume

/-- The jump supremum over thresholds is outside the Lᵖ norm. -/
def jumpNorm (p : ℝ) (Ω : Direction d → ℂ) (f : Space d → ℂ) : ℝ≥0∞ :=
  ⨆ (lam : ℝ) (_ : 0 < lam),
    eLpNorm (fun x => ENNReal.ofReal lam * jumps lam (tail Ω f x) ^ (1 / 2 : ℝ))
      (ENNReal.ofReal p) volume

set_option maxHeartbeats 2400000

/-- The extended Luxemburg infimum controls the angular L¹ integral, even before
a measurable representative is chosen. -/
lemma angular_mass (Ω : Direction d → ℂ) :
    (∫⁻ θ, ‖Ω θ‖ₑ ∂sigma d) ≤ lux Ω := by
  unfold lux
  refine le_iInf fun a => le_iInf fun ha => le_iInf fun hm => ?_
  have hle (θ : Direction d) :
      ‖Ω θ‖ₑ ≤ ENNReal.ofReal a * ENNReal.ofReal (phi (‖Ω θ‖ / a)) := by
    rw [← ofReal_norm,← ENNReal.ofReal_mul ha.le]
    apply ENNReal.ofReal_le_ofReal
    have hh := R324.le_Phi (div_nonneg (norm_nonneg (Ω θ)) ha.le)
    calc
      _ = a * (‖Ω θ‖ / a) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hh ha.le
  refine (lintegral_mono hle).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_of_le_one_right (by positivity) hm

/-- In particular the zero-mean equation in the frozen class is a genuine Bochner integral. -/
lemma angular_integrable {Ω : Direction d → ℂ} (h : Angular Ω) :
    Integrable Ω (sigma d) := ⟨h.1,(angular_mass Ω).trans_lt h.2.1⟩

/-- Both path conventions optimize over the same strictly ordered pairs and use a
strict jump threshold. The empty family contributes zero. -/
lemma jump_count_eq (a : ℝ → ℂ) (lam : ℝ) :
    jumps lam a = R324.sourceDisjointJumpCount a lam := by
  unfold jumps R324.sourceDisjointJumpCount
  apply le_antisymm
  · refine iSup_le fun m => iSup_le fun s => iSup_le fun t => iSup_le fun h =>
      iSup_le fun hLam => ?_
    cases m with
    | zero => simp
    | succ k =>
      let R : R324.SourceDisjointRadii k :=
        ⟨s,t,fun i => (h.1 i).1,fun i => (h.1 i).2,h.2⟩
      refine le_iSup_of_le k (le_iSup_of_le R ?_)
      rw [if_pos (show ∀ i, lam < ‖a (R.t i) - a (R.s i)‖ from hLam)]
      simp
  · refine iSup_le fun k => iSup_le fun R => ?_
    split_ifs with hLam
    · have h : OrderedPairs R.s R.t := ⟨fun i => ⟨R.pos i,R.within i⟩,R.separated⟩
      refine le_iSup_of_le (k+1) <| le_iSup_of_le R.s <| le_iSup_of_le R.t <|
        le_iSup_of_le h <| le_iSup_of_le hLam ?_
      simp
    · exact bot_le

/-- The squared path variation in the source equals the square of the frozen
variation. Both suprema range over arbitrary real radii, allowing adjacent endpoints. -/
lemma variation_sq_eq (a : ℝ → ℂ) {q : ℝ} (hq : 0 < q) :
    variation q a ^ (2 : ℝ) = R324.sourceDisjointVariationSq a q := by
  unfold variation R324.sourceDisjointVariationSq
  simp_rw [ENNReal.iSup_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.rpow_mul, show 1 / q * 2 = 2 / q by ring,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
  apply le_antisymm
  · refine iSup_le fun m => iSup_le fun hm => iSup_le fun s => iSup_le fun t =>
      iSup_le fun h => ?_
    cases m with
    | zero => omega
    | succ k =>
      let R : R324.SourceDisjointRadii k :=
        ⟨s,t,fun i => (h.1 i).1,fun i => (h.1 i).2,h.2⟩
      exact le_iSup_of_le k (le_iSup_of_le R le_rfl)
  · refine iSup_le fun k => iSup_le fun R => ?_
    have h : OrderedPairs R.s R.t := ⟨fun i => ⟨R.pos i,R.within i⟩,R.separated⟩
    exact le_iSup_of_le (k+1) <| le_iSup_of_le (by omega : 1 ≤ k + 1) <|
      le_iSup_of_le R.s <| le_iSup_of_le R.t <| le_iSup_of_le h le_rfl

/-- The moment identity for the current Mathlib norm, with the measurability
provided by the Lᵖ hypothesis. -/
lemma lp_moment {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    {p : ℝ} (hp : 0 < p) (hm : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ =
      (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp.le]
  simp_rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

/-- Finiteness of the input moment follows from genuine Lᵖ membership. -/
lemma lp_moment_finite {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂μ) < ⊤ := by
  have ht := hf.eLpNorm_lt_top
  rw [lp_moment hp hf.aestronglyMeasurable] at ht
  by_contra h
  rw [top_le_iff.mp (le_of_not_gt h), ENNReal.top_rpow_of_pos (by positivity : 0 < 1 / p)] at ht
  exact lt_irrefl _ ht

/-- In the source coordinate model, all three moment bounds hold with the exact
frozen path definitions. The outer truncation limit exists simultaneously at every
positive real cutoff, and the principal value belongs to Lᵖ with a q-free constant. -/
theorem coordinate_model_bounds {n : ℕ} {p q : ℝ} (hp : 1 < p) (hq : 2 < q)
    {Ω f : R324.Vec (n+2) → ℂ} (hmΩ : Measurable Ω) (hmf : Measurable f)
    (hZero : (∫ z, Ω z ∂R324.sphereLaw n) = 0) (hΩ : (R324.angularAdmissibleScale Ω).Nonempty)
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    let a := fun x r => R324.actualAngularTail Ω f r x
    let D := ENNReal.ofReal (R324.angularLuxemburgNorm Ω) * eLpNorm f (ENNReal.ofReal p) volume
    (∀ᵐ x ∂volume, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun R => R324.angularTruncation Ω f ε R x) atTop (𝓝 (a x ε))) ∧
    (∫⁻ x, R324.actualFullAngularMaxSq Ω f x ^ (p / 2)) ^ (1 / p) +
      (∫⁻ x, variation q (a x) ^ p) ^ (1 / p) +
      (⨆ (lam : ℝ) (_ : 0 < lam),
        (∫⁻ x, (ENNReal.ofReal lam * jumps lam (a x) ^ (1 / 2 : ℝ)) ^ p) ^ (1 / p))
      ≤ R324.sourceNormCpq p q * D ∧
    ∃ P : R324.Vec (n+2) → ℂ, MemLp P (ENNReal.ofReal p) volume ∧
      (∀ᵐ x ∂volume, Tendsto (a x) (𝓝[>] 0) (𝓝 (P x))) ∧
      eLpNorm P (ENNReal.ofReal p) volume ≤ R324.sourceMaxCp p ^ (1 / p) * D := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hfin := lp_moment_finite hp0 hf
  have h1 := R324.R324_Theorem2_1_tail_all_p hp hmΩ hmf hZero hΩ hfin
  have h2 := R324.R324_Theorem2_1_eq2_all_p hp hq hmΩ hmf hZero hΩ hfin
  have h3 := R324.R324_Theorem2_1_all_p hp hmΩ hmf hZero hΩ hfin hq
  obtain ⟨P,hP,hlim,hbound,_⟩ := h3.2.2.2
  dsimp only
  refine ⟨h1.mono (fun _ h => h.1),?_,?_⟩
  · have hv (a : ℝ → ℂ) :
        R324.sourceDisjointVariationSq a q ^ (p / 2) = variation q a ^ p := by
      rw [← variation_sq_eq a hq0,← ENNReal.rpow_mul,show 2 * (p / 2) = p by ring]
    have hj (lam : ℝ) (hlam : 0 < lam) (a : ℝ → ℂ) :
        (ENNReal.ofReal lam * jumps lam a ^ (1 / 2 : ℝ)) ^ p =
        (ENNReal.ofReal (lam^2) * R324.sourceDisjointJumpCount a lam) ^ (p/2) := by
      rw [jump_count_eq, ENNReal.ofReal_pow hlam.le,← ENNReal.rpow_two,
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * p = p / 2 by ring,show 2 * (p / 2) = p by ring]
    simp_rw [hv] at h2
    rw [lp_moment hp0 hf.aestronglyMeasurable, ← mul_assoc]
    refine le_trans ?_ h2
    apply add_le_add le_rfl
    refine iSup_le fun lam => iSup_le fun hlam => le_iSup_of_le ⟨lam,hlam⟩ ?_
    simp_rw [hj lam hlam] <;> exact le_rfl
  · have hmoment : (∫⁻ x, ENNReal.ofReal (‖P x‖ ^ p)) < ⊤ :=
      hbound.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (R324.sourceMaxCp_finite p)
        (ENNReal.mul_ne_top hfin.ne ENNReal.ofReal_ne_top)))
    refine ⟨P, ?_, hlim, ?_⟩
    · apply (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp0)).mpr
      rw [lp_moment hp0 hP.aestronglyMeasurable]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hmoment.ne
    · rw [lp_moment hp0 hP.aestronglyMeasurable,lp_moment hp0 hf.aestronglyMeasurable]
      refine (ENNReal.rpow_le_rpow hbound (by positivity : 0 ≤ 1 / p)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg (R324.angularLuxemburgNorm_nonneg hΩ) hp0.le,
        ← ENNReal.rpow_mul,show p * (1 / p) = 1 by field_simp, ENNReal.rpow_one]
      ring

end PTZ.R324

namespace PTZ.R324.Bridge

set_option maxHeartbeats 3600000
open scoped Classical Pointwise Matrix
open Matrix
variable {n d : ℕ}

/-- Physical space and coordinate space have the same volume normalization. -/
abbrev coord (d : ℕ) : Space d ≃ᵐ R324.Vec d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm

lemma coord_volume (d : ℕ) : MeasurePreserving (coord d) volume volume :=
  EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)

def directionCoord (θ : Direction d) : R324.Vec d := coord d θ.val

lemma direction_embedding : MeasurableEmbedding (directionCoord (d := d)) :=
  (coord d).measurableEmbedding.comp (MeasurableEmbedding.subtypeVal Metric.isClosed_sphere.measurableSet)

lemma norm_dot (x : Space d) : ‖x‖ ^ 2 = (coord d x) ⬝ᵥ (coord d x) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [sq, dotProduct] <;> rfl

lemma direction_unit (θ : Direction d) : directionCoord θ ⬝ᵥ directionCoord θ = 1 := by
  have h : ‖θ.val‖ = 1 := by simpa [Metric.mem_sphere] using θ.property
  unfold directionCoord
  rw [← norm_dot, h, one_pow]

def rotation (Q : R324.O d) : Space d ≃ₗᵢ[ℝ] Space d :=
  let L : Space d →ₗᵢ[ℝ] Space d :=
    { toLinearMap := Matrix.toEuclideanLin Q.val
      norm_map' := by
        intro x
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [norm_dot, norm_dot]
        exact R324.ortho_preserves_dot Q (coord d x) (coord d x) }
  L.toLinearIsometryEquiv rfl

def rotate (L : Space d ≃ₗᵢ[ℝ] Space d) (θ : Direction d) : Direction d :=
  ⟨L θ.val, by simpa [Metric.mem_sphere] using θ.property⟩

lemma rotate_measurable (L : Space d ≃ₗᵢ[ℝ] Space d) : Measurable (rotate L) :=
  (L.continuous.measurable.comp measurable_subtypeVal).subtype_mk

/-- Truncated cones commute with orthogonal changes of coordinates. The
    measure comparison below therefore works even for nonclosed patches. -/
lemma cone_preimage (L : Space d ≃ₗᵢ[ℝ] Space d) (s : Set (Direction d)) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (rotate L ⁻¹' s)) =
      L ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · rintro ⟨r, hr, y, ⟨θ, hθ, rfl⟩, rfl⟩
    exact ⟨r, hr, L θ.val, ⟨rotate L θ, hθ, rfl⟩, (map_smul L r θ.val).symm⟩
  · rintro ⟨r, hr, y, ⟨θ, hθ, rfl⟩, he⟩
    have hrot : rotate L (rotate L.symm θ) = θ := Subtype.ext (L.apply_symm_apply _)
    refine ⟨r, hr, L.symm θ.val, ⟨rotate L.symm θ, ?_, rfl⟩, ?_⟩
    · change rotate L (rotate L.symm θ) ∈ s
      rwa [hrot]
    · apply L.injective
      rw [map_smul, L.apply_symm_apply]
      exact he

lemma sigma_rotate (L : Space d ≃ₗᵢ[ℝ] Space d) :
    Measure.map (rotate L) (sigma d) = sigma d := by
  ext s hs
  rw [Measure.map_apply (rotate_measurable L) hs]
  simp only [sigma, Measure.smul_apply, smul_eq_mul]
  rw [Measure.toSphere_apply' _ ((rotate_measurable L) hs),
    Measure.toSphere_apply' _ hs, cone_preimage,
    L.measurePreserving.measure_preimage_emb L.toMeasurableEquiv.measurableEmbedding]

instance sigma_probability (n : ℕ) : IsProbabilityMeasure (sigma (n + 2)) := by
  let μ := (volume : Measure (Space (n + 2))).toSphere
  have hμ : μ Set.univ ≠ 0 := by
    rw [Ne, Measure.measure_univ_eq_zero]
    exact Measure.toSphere_ne_zero _
  constructor
  change ((μ Set.univ)⁻¹ • μ) Set.univ = 1
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ (measure_ne_top μ _)]

/-- Normalized polar surface measure pushes forward to the Haar orbit law.
    The proof uses the source's uniqueness theorem on the coordinate sphere. -/
lemma direction_law (n : ℕ) :
    MeasurePreserving (directionCoord (d := n + 2)) (sigma (n + 2)) (R324.sphereLaw n) := by
  let c := directionCoord (d := n + 2)
  have hc : Measurable c := direction_embedding.measurable
  letI : IsProbabilityMeasure (Measure.map c (sigma (n + 2))) :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  refine ⟨hc, R324.sphereLaw_unique n (Measure.map c (sigma (n + 2))) ?_ ?_⟩
  · rw [ae_map_iff hc.aemeasurable]
    · exact Eventually.of_forall direction_unit
    · exact measurableSet_eq_fun (by unfold dotProduct; fun_prop) measurable_const
  · intro Q
    rw [Measure.map_map (R324.ortho_vec_fixed_measurable Q) hc]
    change Measure.map (c ∘ rotate (rotation Q)) (sigma (n + 2)) = _
    rw [← Measure.map_map hc (rotate_measurable _), sigma_rotate]

lemma modular_eq {Ω : Direction (n + 2) → ℂ} {K : R324.Vec (n + 2) → ℂ}
    (he : Ω =ᵐ[sigma (n + 2)] K ∘ directionCoord) (a : ℝ) :
    (∫⁻ θ, ENNReal.ofReal (phi (‖Ω θ‖ / a)) ∂sigma (n + 2)) =
      R324.orliczModular (R324.sphereLaw n) K a := by
  unfold R324.orliczModular
  rw [← (direction_law n).lintegral_comp_emb direction_embedding]
  apply lintegral_congr_ae
  filter_upwards [he] with θ hθ
  rw [hθ] <;> rfl

/-- The old real infimum is used only after exhibiting a nonempty set of
    admissible scales. In particular this transport preserves a zero norm. -/
lemma lux_eq {Ω : Direction (n + 2) → ℂ} {K : R324.Vec (n + 2) → ℂ}
    (hΩ : Angular Ω) (he : Ω =ᵐ[sigma (n + 2)] K ∘ directionCoord) :
    (R324.angularAdmissibleScale K).Nonempty ∧
      lux Ω = ENNReal.ofReal (R324.angularLuxemburgNorm K) := by
  have hn : (R324.angularAdmissibleScale K).Nonempty := by
    by_contra H
    apply hΩ.2.1.ne
    apply top_unique
    unfold lux
    refine le_iInf fun a => le_iInf fun ha => le_iInf fun hm => ?_
    exact (H ⟨a, ha, (modular_eq he a).symm.trans_le hm⟩).elim
  refine ⟨hn, le_antisymm ?_ ?_⟩
  · apply (ENNReal.le_ofReal_iff_toReal_le hΩ.2.1.ne
      (R324.angularLuxemburgNorm_nonneg hn)).mpr
    apply le_csInf hn
    intro a ha
    apply (ENNReal.le_ofReal_iff_toReal_le hΩ.2.1.ne ha.1.le).mp
    unfold lux
    exact iInf_le_of_le a (iInf_le_of_le ha.1
      (iInf_le_of_le ((modular_eq he a).trans_le ha.2) le_rfl))
  · unfold lux
    refine le_iInf fun a => le_iInf fun ha => le_iInf fun hm => ?_
    apply ENNReal.ofReal_le_ofReal
    exact csInf_le (show BddBelow (R324.angularAdmissibleScale K) from
      ⟨0, fun _ hb => hb.1.le⟩) ⟨ha, (modular_eq he a).symm.trans_le hm⟩

theorem angular_representative {Ω : Direction (n + 2) → ℂ} (hΩ : Angular Ω) :
    ∃ K : R324.Vec (n + 2) → ℂ, Measurable K ∧
      Ω =ᵐ[sigma (n + 2)] K ∘ directionCoord ∧
      (∫ v, K v ∂R324.sphereLaw n) = 0 ∧
      (R324.angularAdmissibleScale K).Nonempty ∧
      lux Ω = ENNReal.ofReal (R324.angularLuxemburgNorm K) := by
  obtain ⟨K, hm, hk⟩ := direction_embedding.exists_measurable_extend
    hΩ.1.stronglyMeasurable_mk.measurable (fun _ => ⟨0⟩)
  have he : Ω =ᵐ[sigma (n + 2)] K ∘ directionCoord := by
    rw [hk]
    exact hΩ.1.ae_eq_mk
  refine ⟨K, hm, he, ?_, lux_eq hΩ he⟩
  rw [← (direction_law n).integral_comp direction_embedding K]
  exact (integral_congr_ae he.symm).trans hΩ.2.2

theorem physical_representative {p : ℝ} {f : Space d → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    ∃ F : R324.Vec d → ℂ, Measurable F ∧ f =ᵐ[volume] F ∘ coord d ∧
      MemLp F (ENNReal.ofReal p) volume ∧
      eLpNorm F (ENNReal.ofReal p) volume = eLpNorm f (ENNReal.ofReal p) volume := by
  let g := hf.aestronglyMeasurable.mk f
  have hg : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg' : MemLp g (ENNReal.ofReal p) volume := MemLp.ae_eq he hf
  refine ⟨g ∘ (coord d).symm, hg.comp (coord d).symm.measurable, ?_,
    hg'.comp_measurePreserving (coord_volume d).symm, ?_⟩
  · simpa only [Function.comp_assoc, MeasurableEquiv.symm_comp_self, Function.comp_id] using he
  · rw [eLpNorm_comp_measurePreserving hg'.aestronglyMeasurable (coord_volume d).symm, eLpNorm_congr_ae he]

/-- Translating a null set gives a null set for every (θ,r). A measurable
    null envelope allows Fubini even if the original input is not Borel. -/
lemma translated_ae {f g : Space (n + 2) → ℂ} (he : f =ᵐ[volume] g) :
    ∀ᵐ x ∂volume, ∀ᵐ z ∂(sigma (n + 2)).prod (volume : Measure ℝ),
      f (x - z.2 • z.1.val) = g (x - z.2 • z.1.val) := by
  let ν := (sigma (n + 2)).prod (volume : Measure ℝ)
  obtain ⟨N, hN, hm, h0⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  have hh : ∀ᵐ x ∂volume, ∀ᵐ z ∂ν, x - z.2 • z.1.val ∈ Nᶜ := by
    apply (Measure.ae_ae_comm (μ := volume) (ν := ν)
      (p := fun x z => x - z.2 • z.1.val ∈ Nᶜ)
      ((measurable_fst.sub (measurable_snd.snd.smul
        (measurable_subtypeVal.comp measurable_snd.fst))) hm.compl)).mpr
    exact Eventually.of_forall fun z =>
      (measurePreserving_sub_right volume (z.2 • z.1.val)).quasiMeasurePreserving.ae
        (show ∀ᵐ x ∂volume, x ∈ Nᶜ by simpa [ae_iff] using h0)
  filter_upwards [hh] with x hx
  filter_upwards [hx] with z hz
  by_contra h
  exact hz (hN h)

lemma annulus_of_coord {Ω : Direction (n + 2) → ℂ} {f : Space (n + 2) → ℂ}
    {K F : R324.Vec (n + 2) → ℂ}
    (hΩ : Ω =ᵐ[sigma (n + 2)] K ∘ directionCoord)
    (hf : f =ᵐ[volume] F ∘ coord (n + 2)) :
    ∀ᵐ x ∂volume, ∀ ε R : ℝ,
      annulus Ω f x ε R = R324.angularTruncation K F ε R (coord (n + 2) x) := by
  filter_upwards [translated_ae hf] with x hx
  intro ε R
  unfold annulus R324.angularTruncation
  rw [← (direction_law n).integral_comp direction_embedding]
  apply integral_congr_ae
  filter_upwards [hΩ, Measure.ae_ae_of_ae_prod hx] with θ hθ hθ'
  rw [hθ, Function.comp_apply, R324.radialResponse, integral_Ioc_eq_integral_Ioo]
  apply congrArg (fun z : ℂ => K (directionCoord θ) * z)
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hθ'] with r hr
  exact congrArg (fun v : ℂ => r⁻¹ • v) hr

def kernel (Ω : Direction d → ℂ) (f : Space d → ℂ) (x : Space d)
    (z : Direction d × ℝ) : ℂ := Ω z.1 * (z.2⁻¹ • f (x - z.2 • z.1.val))

def radial (Ω : Direction d → ℂ) (f : Space d → ℂ) (x : Space d) (r : ℝ) : ℂ :=
  ∫ θ, kernel Ω f x (θ, r) ∂sigma d

/-- Each ray visits a ball of radius R for at most 2R units of time.
    The majorizing interval depends on y but not on the direction. -/
lemma translated_ball (θ : Direction d) {ε R : ℝ} (hε : 0 < ε)
    {g : Space d → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x in ball (0 : Space d) R, ∫⁻ r in Ioi ε, g (x - r • θ.val)) ≤
      (∫⁻ y, g y) * ENNReal.ofReal (2 * R) := by
  let B := ball (0 : Space d) R
  let I (y : Space d) := Ioo (‖y‖ - R) (‖y‖ + R)
  let H (r : ℝ) (y : Space d) := (I y).indicator (fun _ => g y) r
  have hH : Measurable (Function.uncurry H) := by
    let S := {z : ℝ × Space d | ‖z.2‖ - R < z.1 ∧ z.1 < ‖z.2‖ + R}
    have hS : MeasurableSet S :=
      (measurableSet_lt (measurable_snd.norm.sub_const _) measurable_fst).inter
        (measurableSet_lt measurable_fst (measurable_snd.norm.add_const _))
    exact (hg.comp measurable_snd).indicator hS
  have hθ : ‖θ.val‖ = 1 := by simpa [Metric.mem_sphere] using θ.property
  rw [lintegral_lintegral_swap (f := fun x r => g (x - r • θ.val))
    (hg.comp (measurable_fst.fun_sub (measurable_snd.fun_smul measurable_const))).aemeasurable]
  calc
    _ ≤ ∫⁻ r in Ioi ε, ∫⁻ y, H r y := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr' : 0 < r := hε.trans hr
      have hB : MeasurableSet B := measurableSet_ball
      have hmG : Measurable (fun z : Space d => g (z - r • θ.val)) := by
        simpa only [Function.comp_def,id_eq] using hg.comp (measurable_id.sub_const (r • θ.val))
      rw [← lintegral_indicator hB,
        ← (measurePreserving_add_right volume (r • θ.val)).lintegral_comp (hmG.indicator hB)]
      apply lintegral_mono
      intro y
      by_cases h : y + r • θ.val ∈ B
      · have hh : ‖y + r • θ.val‖ < R := by simpa [B, Metric.mem_ball] using h
        have hv : ‖r • θ.val‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr'.le, hθ, mul_one]
        have h1 := norm_sub_le (y + r • θ.val) (r • θ.val)
        have h2 := norm_sub_le (y + r • θ.val) y
        rw [add_sub_cancel_right, hv] at h1
        rw [add_sub_cancel_left, hv] at h2
        have hi : r ∈ I y := ⟨by linarith, by linarith⟩
        simp only [H, Set.indicator_of_mem h, Set.indicator_of_mem hi, Function.comp_apply,
          id_eq, add_sub_cancel_right, le_refl]
      · change B.indicator (fun z=>g (z-r • θ.val)) (y+r • θ.val) ≤ H r y
        rw [Set.indicator_of_notMem h]
        exact bot_le
    _ = ∫⁻ y, ∫⁻ r in Ioi ε, H r y := lintegral_lintegral_swap hH.aemeasurable
    _ ≤ ∫⁻ y, g y * ENNReal.ofReal (2 * R) := by
      refine lintegral_mono fun y => ?_
      refine (setLIntegral_le_lintegral _ (H · y)).trans_eq ?_
      unfold H I
      rw [lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo,
        show ‖y‖ + R - (‖y‖ - R) = 2 * R by ring]
    _ = _ := lintegral_mul_const _ hg

lemma inverse_moment {ε q : ℝ} (hε : 0 < ε) (hq : 1 < q) :
    (∫⁻ r in Ioi ε, ‖r⁻¹‖ₑ ^ q) < ⊤ := by
  have hint : IntegrableOn (fun r : ℝ => r ^ (-q)) (Ioi ε) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hε
  refine lt_of_eq_of_lt ?_ hint.hasFiniteIntegral
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 < r := hε.trans hr
  change ‖r⁻¹‖ₑ ^ q = ‖r ^ (-q)‖ₑ
  rw [← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr hr'.le),
    ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hr'.le) (by linarith : 0 ≤ q),
    ← ofReal_norm, Real.rpow_neg_eq_inv_rpow,
    Real.norm_of_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hr'.le) q)]

/-- Hölder in (x,r) gives one bound valid for all directions, before
    integration against the L¹ angular kernel. -/
lemma ray_bound {p : ℝ} (hp : 1 < p) {f : Space d → ℂ}
    (hm : Measurable f) (hf : MemLp f (ENNReal.ofReal p) volume)
    {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ θ : Direction d,
      (∫⁻ x in ball (0 : Space d) R, ∫⁻ r in Ioi ε, ‖r⁻¹ • f (x - r • θ.val)‖ₑ) ≤ C := by
  have hp0 : 0 < p := by linarith
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := .conjExponent hp
  let μ := (volume : Measure (Space d)).restrict (ball 0 R)
  let ν := (volume : Measure ℝ).restrict (Ioi ε)
  let g (y : Space d) := ‖f y‖ₑ ^ p
  let w (z : Space d × ℝ) := ‖z.2⁻¹‖ₑ
  have hg : Measurable g := hm.eNorm.pow_const _
  have hw : Measurable w := measurable_snd.inv.eNorm
  have hgm : (∫⁻ y, g y) < ⊤ := by
    unfold g
    simp_rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpq.nonneg]
    exact lp_moment_finite hpq.pos hf
  have hwm : (∫⁻ z, w z ^ q ∂μ.prod ν) < ⊤ := by
    rw [lintegral_prod _ (hw.pow_const q).aemeasurable]
    change (∫⁻ _x, (∫⁻ r in Ioi ε, ‖r⁻¹‖ₑ ^ q) ∂μ) < ⊤
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (inverse_moment hε hpq.symm.lt)
      (by unfold μ; rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top)
  refine ⟨((∫⁻ y, g y) * ENNReal.ofReal (2 * R)) ^ (1 / p) *
    (∫⁻ z, w z ^ q ∂μ.prod ν) ^ (1 / q), ?_, ?_⟩
  · exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by have := hpq.pos; positivity)
        (ENNReal.mul_ne_top hgm.ne ENNReal.ofReal_ne_top))
      (ENNReal.rpow_lt_top_of_nonneg (by have := hpq.symm.pos; positivity) hwm.ne)
  intro θ
  let u (z : Space d × ℝ) := ‖f (z.1 - z.2 • θ.val)‖ₑ
  have hu : Measurable u :=
    (hm.comp (measurable_fst.sub (measurable_snd.smul measurable_const))).eNorm
  have hb := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.prod ν) hpq hu.aemeasurable hw.aemeasurable
  rw [lintegral_prod _ (hu.mul hw).aemeasurable,
    lintegral_prod _ (hu.pow_const p).aemeasurable] at hb
  have hfirst := translated_ball (R := R) θ hε hg
  refine le_trans ?_ (hb.trans (mul_le_mul_left
    (ENNReal.rpow_le_rpow hfirst (by positivity : 0 ≤ 1 / p)) _))
  refine lintegral_mono fun x => lintegral_mono fun r => ?_
  change ‖r⁻¹ • f (x - r • θ.val)‖ₑ ≤ ‖f (x - r • θ.val)‖ₑ * ‖r⁻¹‖ₑ
  rw [eNorm_smul, mul_comm]

lemma kernel_measurable {Ω : Direction d → ℂ} {f : Space d → ℂ}
    (hΩ : Measurable Ω) (hf : Measurable f) :
    Measurable (Function.uncurry (kernel Ω f)) := by
  unfold kernel Function.uncurry
  exact (hΩ.comp measurable_snd.fst).mul
    (measurable_snd.snd.inv.smul (hf.comp (measurable_fst.sub
      (measurable_snd.snd.smul (measurable_subtypeVal.comp measurable_snd.fst)))))

lemma local_integrable {Ω : Direction (n + 2) → ℂ} {f : Space (n + 2) → ℂ}
    {p : ℝ} (hp : 1 < p) (hmΩ : Measurable Ω) (hΩ : Integrable Ω (sigma (n + 2)))
    (hm : Measurable f) (hf : MemLp f (ENNReal.ofReal p) volume)
    {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    Integrable (Function.uncurry (kernel Ω f))
      ((volume.restrict (ball 0 R)).prod ((sigma (n + 2)).prod (volume.restrict (Ioi ε)))) := by
  let μ := (volume : Measure (Space (n + 2))).restrict (ball 0 R)
  let ν := (volume : Measure ℝ).restrict (Ioi ε)
  have hk := kernel_measurable hmΩ hm
  obtain ⟨C, hC, hθ⟩ := ray_bound hp hm hf hε R
  let L (x : Space (n + 2)) (θ : Direction (n + 2)) :=
    ∫⁻ r, ‖kernel Ω f x (θ, r)‖ₑ ∂ν
  have hL : Measurable (Function.uncurry L) := by
    have h : Measurable (fun z : (Space (n + 2) × Direction (n + 2)) × ℝ =>
        ‖kernel Ω f z.1.1 (z.1.2, z.2)‖ₑ) :=
      hk.eNorm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact h.lintegral_prod_right'
  refine ⟨hk.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [lintegral_prod _ hk.eNorm.aemeasurable]
  have heq (x : Space (n + 2)) :
      (∫⁻ z, ‖kernel Ω f x z‖ₑ ∂(sigma (n + 2)).prod ν) =
      ∫⁻ θ, L x θ ∂sigma (n + 2) :=
    lintegral_prod _ (hk.eNorm.comp measurable_prodMk_left).aemeasurable
  change (∫⁻ x, ∫⁻ z, ‖kernel Ω f x z‖ₑ ∂(sigma (n + 2)).prod ν ∂μ) < ⊤
  simp_rw [heq]
  rw [lintegral_lintegral_swap hL.aemeasurable]
  refine lt_of_le_of_lt (b := ∫⁻ θ, ‖Ω θ‖ₑ * C ∂sigma (n + 2)) ?_ ?_
  · refine lintegral_mono fun θ => ?_
    simp only [L, kernel, eNorm_mul]
    simp_rw [lintegral_const_mul' _ _ (eNorm_ne_top (x := Ω θ))]
    exact mul_le_mul_right (hθ θ) _
  · rw [lintegral_mul_const C hmΩ.eNorm]
    exact ENNReal.mul_lt_top hΩ.hasFiniteIntegral hC

lemma measurable_tails {Ω : Direction (n + 2) → ℂ} {f : Space (n + 2) → ℂ}
    {p : ℝ} (hp : 1 < p) (hmΩ : Measurable Ω) (hΩ : Integrable Ω (sigma (n + 2)))
    (hm : Measurable f) (hf : MemLp f (ENNReal.ofReal p) volume) :
    ∀ᵐ x ∂volume, HasTails Ω f x := by
  have h : ∀ᵐ x ∂volume, ∀ m k : ℕ, x ∈ ball (0 : Space (n + 2)) (k : ℝ) →
      Integrable (kernel Ω f x) ((sigma (n + 2)).prod
        (volume.restrict (Ioi (1 / ((m : ℝ) + 1))))) := by
    refine ae_all_iff.mpr fun m => ae_all_iff.mpr fun k => ?_
    exact (ae_restrict_iff' measurableSet_ball).mp
      (local_integrable hp hmΩ hΩ hm hf (by positivity : 0 < 1 / ((m : ℝ) + 1)) k).prod_right_ae
  filter_upwards [h] with x hx
  intro ε hε
  obtain ⟨m, hm'⟩ := exists_nat_ge ε⁻¹
  obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
  have he : 1 / ((m : ℝ) + 1) ≤ ε := by
    rw [one_div, inv_le_comm₀ (by positivity : 0 < (m : ℝ) + 1) hε]
    linarith
  apply (hx m k (by simpa [Metric.mem_ball] using hk)).mono_measure
  exact Measure.prod_mono le_rfl (Measure.restrict_mono (Ioi_subset_Ioi he) le_rfl)

/-- The common exceptional set for a change of representative does not
    depend on either endpoint or on the jump threshold. -/
lemma kernel_ae {Ω K : Direction (n + 2) → ℂ} {f F : Space (n + 2) → ℂ}
    (hΩ : Ω =ᵐ[sigma (n + 2)] K) (hf : f =ᵐ[volume] F) :
    ∀ᵐ x ∂volume, kernel Ω f x =ᵐ[(sigma (n + 2)).prod (volume : Measure ℝ)] kernel K F x := by
  filter_upwards [translated_ae hf] with x hx
  filter_upwards [hx, Measure.quasiMeasurePreserving_fst.ae hΩ] with z hz hθ
  unfold kernel
  rw [hz, hθ]

lemma all_tails {Ω : Direction (n + 2) → ℂ} {f : Space (n + 2) → ℂ}
    {p : ℝ} (hp : 1 < p) (hΩ : Angular Ω) (hf : MemLp f (ENNReal.ofReal p) volume) :
    ∀ᵐ x ∂volume, HasTails Ω f x := by
  have he := hΩ.1.ae_eq_mk
  have he' := hf.aestronglyMeasurable.ae_eq_mk
  have ht := measurable_tails hp hΩ.1.stronglyMeasurable_mk.measurable
    ((angular_integrable hΩ).congr he) hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    (MemLp.ae_eq he' hf)
  filter_upwards [ht, kernel_ae he he'] with x hx hk
  intro ε hε
  apply (hx ε hε).congr
  exact hk.symm.filter_mono (ae_mono (Measure.prod_mono le_rfl Measure.restrict_le_self))

lemma fubini_radial {Ω : Direction (n + 2) → ℂ} {f : Space (n + 2) → ℂ}
    {x : Space (n + 2)} {S : Set ℝ}
    (hi : Integrable (kernel Ω f x) ((sigma (n + 2)).prod (volume.restrict S))) :
    (∫ θ, Ω θ * (∫ r in S, r⁻¹ • f (x - r • θ.val)) ∂sigma (n + 2)) =
      ∫ r in S, radial Ω f x r := by
  have he := (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)
  simp only [kernel, integral_const_mul] at he
  exact he

lemma outer_limit {Ω : Direction (n + 2) → ℂ} {f : Space (n + 2) → ℂ}
    {x : Space (n + 2)} (ht : HasTails Ω f x) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (annulus Ω f x ε) atTop (𝓝 (tail Ω f x ε)) := by
  have hi : Integrable (kernel Ω f x) ((sigma (n + 2)).prod (volume.restrict (Ioi ε))) :=
    ht ε hε
  have hr : IntegrableOn (radial Ω f x) (Ioi ε) volume := hi.integral_prod_right
  unfold tail
  rw [fubini_radial hi]
  refine (intervalIntegral_tendsto_integral_Ioi ε hr tendsto_id).congr' ?_
  filter_upwards [eventually_ge_atTop ε] with R hR
  have hi' := hi.mono_measure (Measure.prod_mono le_rfl
    (Measure.restrict_mono (show Ioo ε R ⊆ Ioi ε from Ioo_subset_Ioi_self) le_rfl))
  unfold annulus
  rw [id_eq, intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo, fubini_radial hi']

lemma annulus_diff {Ω : Direction (n + 2) → ℂ} {f : Space (n + 2) → ℂ}
    {x : Space (n + 2)} (ht : HasTails Ω f x) {ε R : ℝ} (hε : 0 < ε) (hR : ε < R) :
    annulus Ω f x ε R = tail Ω f x ε - tail Ω f x R := by
  have hi : Integrable (kernel Ω f x) ((sigma (n + 2)).prod (volume.restrict (Ioi ε))) :=
    ht ε hε
  have hr : IntegrableOn (radial Ω f x) (Ioi ε) volume := hi.integral_prod_right
  have hi' := hi.mono_measure (Measure.prod_mono le_rfl
    (Measure.restrict_mono (show Ioo ε R ⊆ Ioi ε from Ioo_subset_Ioi_self) le_rfl))
  unfold annulus tail
  rw [fubini_radial hi', fubini_radial hi, fubini_radial (S := Ioi R) (Ω := Ω) (f := f)
    (x := x) (ht R (hε.trans hR)), intervalIntegral.integral_Ioi_sub_Ioi hr hR.le,
    intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]

lemma tail_continuous {Ω : Direction (n + 2) → ℂ} {f : Space (n + 2) → ℂ}
    {x : Space (n + 2)} (ht : HasTails Ω f x) :
    ContinuousOn (tail Ω f x) (Ioi (0 : ℝ)) := by
  have hi (a : ℝ) (ha : 0 < a) :
      Integrable (kernel Ω f x) ((sigma (n + 2)).prod (volume.restrict (Ioi a))) := ht a ha
  have he : EqOn (tail Ω f x) (fun b => ∫ r in Ioi b, radial Ω f x r) (Ioi (0 : ℝ)) :=
    fun b hb => fubini_radial (hi b hb)
  refine ContinuousOn.congr ?_ he
  intro b hb
  have hb' : 0 < b := hb
  have hr : IntegrableOn (radial Ω f x) (Ioi (b / 2)) volume :=
    (hi (b / 2) (by positivity)).integral_prod_right
  exact ((hr.continuousOn_Ici_primitive_Ioi b (by change b / 2 ≤ b; linarith)).continuousAt
    (Ici_mem_nhds (by linarith : b / 2 < b))).continuousWithinAt

/-- Lower semicontinuity in the parameters reduces the supremum to a
    countable dense subset. Empty parameter spaces are allowed. -/
lemma ae_param_sup {X T : Type} [MeasurableSpace X] [TopologicalSpace T]
    [SecondCountableTopology T] {μ : Measure X}
    (v : T → X → ℝ≥0∞) (hm : ∀ t, Measurable (v t))
    (hc : ∀ᵐ x ∂μ, ∀ b, IsClosed {t | v t x ≤ b}) :
    AEMeasurable (fun x => ⨆ t, v t x) μ := by
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense T
  letI : Countable D := hD.to_subtype
  have hme : Measurable (fun x => ⨆ t : D, v t.val x) :=
    Measurable.iSup (fun t => hm t.val)
  apply hme.aemeasurable.congr
  filter_upwards [hc] with x hx
  apply le_antisymm (iSup_le fun t : D => le_iSup (fun u : T => v u x) t.val)
  let b := ⨆ t : D, v t.val x
  have hsub : D ⊆ {t | v t x ≤ b} := fun t ht =>
    le_iSup (fun u : D => v u.val x) ⟨t, ht⟩
  exact iSup_le fun t => closure_minimal hsub (hx b) (hd t)

abbrev Pairs (m : ℕ) :=
  {z : (Fin m → ℝ) × (Fin m → ℝ) // OrderedPairs z.1 z.2}

def inc {m : ℕ} (a : ℝ → ℂ) (z : Pairs m) (i : Fin m) :=
  ‖a (z.val.2 i) - a (z.val.1 i)‖

lemma inc_continuous {m : ℕ} {a : ℝ → ℂ}
    (hc : ContinuousOn a (Ioi 0)) (i : Fin m) :
    Continuous fun z : Pairs m => inc a z i := by
  have hs : Continuous fun z : Pairs m => a (z.val.1 i) :=
    hc.comp_continuous ((continuous_apply i).comp continuous_subtype_val.fst)
      (fun z => (z.property.1 i).1)
  have ht : Continuous fun z : Pairs m => a (z.val.2 i) :=
    hc.comp_continuous ((continuous_apply i).comp continuous_subtype_val.snd)
      (fun z => (z.property.1 i).1.trans (z.property.1 i).2)
  exact (ht.sub hs).norm

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {a : X → ℝ → ℂ}

lemma variation_meas (hm : ∀ r, Measurable (fun x => a x r))
    (hc : ∀ᵐ x ∂μ, ContinuousOn (a x) (Ioi 0)) (q : ℝ) :
    AEMeasurable (fun x => variation q (a x)) μ := by
  let V (m : ℕ) (z : Pairs m) (x : X) :=
    (∑ i, ENNReal.ofReal (inc (a x) z i) ^ q) ^ (1 / q)
  have he : (fun x => variation q (a x)) =
      (fun x => ⨆ (m : ℕ) (_ : 1 ≤ m) (z : Pairs m), V m z x) := by
    funext x
    simp only [variation, Pairs, iSup_subtype, iSup_prod, V, inc]
  rw [he]
  refine AEMeasurable.iSup fun m => AEMeasurable.iSup fun _ => ae_param_sup (V m) ?_ ?_
  · intro z
    exact (Finset.measurable_sum _ fun i _ =>
      (((hm (z.val.2 i)).sub (hm (z.val.1 i))).norm.ennreal_ofReal.pow_const q)).pow_const _
  · filter_upwards [hc] with x hx
    intro b
    have hv : Continuous (fun z : Pairs m => V m z x) :=
      ENNReal.continuous_rpow_const.comp (continuous_finsetSum _ fun i _ =>
        ENNReal.continuous_rpow_const.comp
          (ENNReal.continuous_ofReal.comp (inc_continuous hx i)))
    exact isClosed_le hv continuous_const

lemma jumps_meas (hm : ∀ r, Measurable (fun x => a x r))
    (hc : ∀ᵐ x ∂μ, ContinuousOn (a x) (Ioi 0)) (lam : ℝ) :
    AEMeasurable (fun x => jumps lam (a x)) μ := by
  let J (m : ℕ) (z : Pairs m) (x : X) : ℝ≥0∞ :=
    if ∀ i, lam < inc (a x) z i then (m : ℝ≥0∞) else 0
  have he : (fun x => jumps lam (a x)) =
      (fun x => ⨆ (m : ℕ) (z : Pairs m), J m z x) := by
    funext x
    unfold jumps
    apply le_antisymm
    · refine iSup_le fun m => iSup_le fun s => iSup_le fun t => iSup_le fun h =>
        iSup_le fun hLam => ?_
      let z : Pairs m := ⟨(s,t),h⟩
      refine le_iSup_of_le m (le_iSup_of_le z ?_)
      have hz : ∀ i, lam < inc (a x) z i := hLam
      simp only [J,if_pos hz,le_refl]
    · refine iSup_le fun m => iSup_le fun z => ?_
      dsimp only [J]
      split_ifs with hLam
      · refine le_iSup_of_le m <| le_iSup_of_le z.val.1 <| le_iSup_of_le z.val.2 <|
          le_iSup_of_le z.property <| le_iSup_of_le (show ∀ i, lam < ‖a x (z.val.2 i) - a x (z.val.1 i)‖ from hLam) le_rfl
      · exact bot_le
  rw [he]
  refine AEMeasurable.iSup fun m => ae_param_sup (J m) ?_ ?_
  · intro z
    refine Measurable.ite ?_ measurable_const measurable_const
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_lt measurable_const ((hm _).sub (hm _)).norm
  · filter_upwards [hc] with x hx
    intro b
    by_cases h : (m : ℝ≥0∞) ≤ b
    · have hU : {z : Pairs m | J m z x ≤ b} = univ := by
        apply Set.eq_univ_of_forall
        intro z
        change J m z x ≤ b
        unfold J
        split <;> first | exact h | exact bot_le
      rw [hU]
      exact isClosed_univ
    · have hu : IsOpen {z : Pairs m | ∀ i, lam < inc (a x) z i} := by
        rw [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun i =>
          isOpen_lt continuous_const (inc_continuous hx i)
      have hs : {z : Pairs m | J m z x ≤ b} =
          {z : Pairs m | ∀ i, lam < inc (a x) z i}ᶜ := by
        ext z
        by_cases hz : ∀ i, lam < inc (a x) z i <;> simp [J, hz, h]
      rw [hs]
      exact hu.isClosed_compl

def diam (b : ℝ → ℂ) : ℝ≥0∞ :=
  ⨆ (s : ℝ) (t : ℝ) (_ : 0 < s) (_ : s < t), ENNReal.ofReal ‖b s - b t‖

lemma diam_meas (hm : ∀ r, Measurable (fun x => a x r))
    (hc : ∀ᵐ x ∂μ, ContinuousOn (a x) (Ioi 0)) :
    AEMeasurable (fun x => diam (a x)) μ := by
  let T := {z : ℝ × ℝ // 0 < z.1 ∧ z.1 < z.2}
  let D (z : T) (x : X) := ENNReal.ofReal ‖a x z.val.1 - a x z.val.2‖
  have he : (fun x => diam (a x)) = (fun x => ⨆ z : T, D z x) := by
    funext x
    simp only [diam, T, iSup_subtype, iSup_prod, iSup_and, D]
  rw [he]
  refine ae_param_sup D (fun z => ((hm _).sub (hm _)).norm.ennreal_ofReal) ?_
  filter_upwards [hc] with x hx
  intro b
  have hs : Continuous fun z : T => a x z.val.1 :=
    hx.comp_continuous continuous_subtype_val.fst (fun z => z.property.1)
  have ht : Continuous fun z : T => a x z.val.2 :=
    hx.comp_continuous continuous_subtype_val.snd (fun z => z.property.1.trans z.property.2)
  exact isClosed_le (ENNReal.continuous_ofReal.comp (hs.sub ht).norm) continuous_const

lemma tail_representative {Ω : Direction (n + 2) → ℂ} {f : Space (n + 2) → ℂ}
    {p : ℝ} (hp : 1 < p) (hΩ : Angular Ω) (hf : MemLp f (ENNReal.ofReal p) volume) :
    ∃ b : Space (n + 2) → ℝ → ℂ, (∀ r, Measurable (fun x => b x r)) ∧
      (∀ᵐ x ∂volume, ContinuousOn (b x) (Ioi 0)) ∧
      (∀ᵐ x ∂volume, tail Ω f x = b x) := by
  let K := hΩ.1.mk Ω
  let F := hf.aestronglyMeasurable.mk f
  have hmK : Measurable K := hΩ.1.stronglyMeasurable_mk.measurable
  have hmF : Measurable F := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : Ω =ᵐ[sigma (n + 2)] K := hΩ.1.ae_eq_mk
  have he' : f =ᵐ[volume] F := hf.aestronglyMeasurable.ae_eq_mk
  refine ⟨tail K F, ?_, ?_, ?_⟩
  · intro r
    have hm : Measurable (fun z : (Space (n + 2) × Direction (n + 2)) × ℝ =>
        z.2⁻¹ • F (z.1.1 - z.2 • z.1.2.val)) :=
      measurable_snd.inv.smul (hmF.comp (measurable_fst.fst.sub
        (measurable_snd.smul (measurable_subtypeVal.comp measurable_fst.snd))))
    have hinner := hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi r))
    exact ((hmK.comp measurable_snd).mul hinner.measurable).stronglyMeasurable.integral_prod_right'
      (ν := sigma (n + 2)) |>.measurable
  · exact (measurable_tails hp hmK ((angular_integrable hΩ).congr he)
      hmF (MemLp.ae_eq he' hf)).mono fun _ ht => tail_continuous ht
  · filter_upwards [translated_ae he'] with x hx
    funext ε
    apply integral_congr_ae
    filter_upwards [he, Measure.ae_ae_of_ae_prod hx] with θ hθ hθ'
    rw [hθ]
    apply congrArg (fun z : ℂ => K θ * z)
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hθ'] with r hr
    exact congrArg (fun v : ℂ => r⁻¹ • v) hr

def maximal (Ω : Direction d → ℂ) (f : Space d → ℂ) (x : Space d) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (R : ℝ) (_ : 0 < ε) (_ : ε < R), ENNReal.ofReal ‖annulus Ω f x ε R‖

lemma path_measurability {Ω : Direction (n + 2) → ℂ} {f : Space (n + 2) → ℂ}
    {p : ℝ} (hp : 1 < p) (hΩ : Angular Ω) (hf : MemLp f (ENNReal.ofReal p) volume) (q : ℝ) :
    AEMeasurable (maximal Ω f) volume ∧
    AEMeasurable (fun x => variation q (tail Ω f x)) volume ∧
    ∀ lam : ℝ, AEMeasurable (fun x => jumps lam (tail Ω f x)) volume := by
  obtain ⟨b, hm, hc, he⟩ := tail_representative hp hΩ hf
  refine ⟨(diam_meas hm hc).congr ?_, (variation_meas hm hc q).congr ?_,
    fun lam => (jumps_meas hm hc lam).congr ?_⟩
  · filter_upwards [he, all_tails hp hΩ hf] with x hx ht
    rw [← hx]
    unfold diam maximal
    exact iSup_congr fun s => iSup_congr fun t => iSup_congr fun hs =>
      iSup_congr fun hst => by rw [annulus_diff ht hs hst]
  · filter_upwards [he] with x hx
    rw [hx]
  · filter_upwards [he] with x hx
    rw [hx]

lemma variation_congr {u v : ℝ → ℂ} (he : ∀ r, 0 < r → u r = v r) (q : ℝ) :
    variation q u = variation q v := by
  unfold variation
  refine iSup_congr fun m => iSup_congr fun _ => iSup_congr fun s =>
    iSup_congr fun t => iSup_congr fun h => ?_
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [he _ (h.1 i).1, he _ ((h.1 i).1.trans (h.1 i).2)]

lemma jumps_congr {u v : ℝ → ℂ} (he : ∀ r, 0 < r → u r = v r) (lam : ℝ) :
    jumps lam u = jumps lam v := by
  unfold jumps
  refine iSup_congr fun m => iSup_congr fun s => iSup_congr fun t =>
    iSup_congr fun h => iSup_congr_Prop ?_ (fun _ => rfl)
  apply forall_congr'
  intro i
  rw [he _ (h.1 i).1, he _ ((h.1 i).1.trans (h.1 i).2)]

/-- The source moments need only be upper bounds. The measurable embedding
    formula for the Lebesgue integral is valid even for a non-Borel majorant. -/
lemma norm_transport {p : ℝ} (hp : 0 < p) {u : Space d → ℝ≥0∞}
    (hu : AEMeasurable u volume) (G : R324.Vec d → ℝ≥0∞)
    (hle : ∀ᵐ x ∂volume, u x ^ p ≤ G (coord d x)) :
    eLpNorm u (ENNReal.ofReal p) volume ≤ (∫⁻ y, G y) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hu.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
    ← (coord_volume d).lintegral_comp_emb (coord d).measurableEmbedding G]
  exact ENNReal.rpow_le_rpow (lintegral_mono_ae hle) (by positivity)

lemma maximal_transport {p : ℝ} (hp : 0 < p)
    {Ω : Direction (n + 2) → ℂ} {f : Space (n + 2) → ℂ}
    {K F : R324.Vec (n + 2) → ℂ}
    (hm : AEMeasurable (maximal Ω f) volume)
    (he : ∀ᵐ x ∂volume, ∀ ε R : ℝ,
      annulus Ω f x ε R = R324.angularTruncation K F ε R (coord (n + 2) x)) :
    maximalNorm p Ω f ≤ (∫⁻ y, R324.actualFullAngularMaxSq K F y ^ (p / 2)) ^ (1 / p) := by
  apply norm_transport hp hm (fun y => R324.actualFullAngularMaxSq K F y ^ (p / 2))
  filter_upwards [he] with x hx
  have hsq : maximal Ω f x ^ (2 : ℝ) ≤ R324.actualFullAngularMaxSq K F (coord (n + 2) x) := by
    unfold maximal R324.actualFullAngularMaxSq
    simp_rw [ENNReal.iSup_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine iSup_le fun ε => iSup_le fun R => iSup_le fun hε => iSup_le fun hR =>
      le_iSup_of_le ⟨ε, hε⟩ <| le_iSup_of_le ⟨R, hε.trans hR⟩ ?_
    rw [hx, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
  have h := ENNReal.rpow_le_rpow hsq (by positivity : 0 ≤ p / 2)
  rwa [← ENNReal.rpow_mul, show 2 * (p / 2) = p by ring] at h

/-- All dimensions ≥ 2, with one coordinate realization for the three
    estimates and for the limit as the inner radius decreases. -/
theorem physical_estimates {p q : ℝ} (hp : 1 < p) (hq : 2 < q)
    {Ω : Direction (n + 2) → ℂ} {f : Space (n + 2) → ℂ}
    (hΩ : Angular Ω) (hf : MemLp f (ENNReal.ofReal p) volume) :
    let A := lux Ω * eLpNorm f (ENNReal.ofReal p) volume
    maximalNorm p Ω f + variationNorm p q Ω f + jumpNorm p Ω f ≤
      R324.sourceNormCpq p q * A ∧
    ∃ g : Space (n + 2) → ℂ,
      (∀ᵐ x ∂volume, Tendsto (tail Ω f x) (𝓝[>] 0) (𝓝 (g x))) ∧
      MemLp g (ENNReal.ofReal p) volume ∧
      eLpNorm g (ENNReal.ofReal p) volume ≤ R324.sourceMaxCp p ^ (1 / p) * A := by
  have hp0 : 0 < p := by linarith
  obtain ⟨K, hK, hKΩ, hz, hA, hlux⟩ := angular_representative hΩ
  obtain ⟨F, hF, hFf, hLp, hnorm⟩ := physical_representative hf
  obtain ⟨houter, hbound, P, hP, hlim, hpn⟩ := coordinate_model_bounds hp hq hK hF hz hA hLp
  have hann := annulus_of_coord hKΩ hFf
  have he : ∀ᵐ x ∂volume, ∀ r : ℝ, 0 < r →
      tail Ω f x r = R324.actualAngularTail K F r (coord (n + 2) x) := by
    filter_upwards [all_tails hp hΩ hf, hann,
      (coord_volume (n + 2)).quasiMeasurePreserving.ae houter] with x ht ha ho
    intro r hr
    exact tendsto_nhds_unique_of_forall (outer_limit ht hr) (ho r hr) (ha r)
  obtain ⟨hm, hv, hj⟩ := path_measurability hp hΩ hf q
  dsimp only
  rw [hlux, ← hnorm]
  constructor
  · refine le_trans ?_ hbound
    refine add_le_add (add_le_add (maximal_transport hp0 hm hann) ?_) ?_
    · apply norm_transport hp0 hv
        (fun y => variation q (fun r => R324.actualAngularTail K F r y) ^ p)
      filter_upwards [he] with x hx
      exact le_of_eq (congrArg (fun t : ℝ≥0∞ => t ^ p)
        (variation_congr (v := fun r => R324.actualAngularTail K F r (coord (n + 2) x)) hx q))
    · unfold jumpNorm
      refine iSup_le fun lam => iSup_le fun hlam =>
        le_iSup_of_le lam <| le_iSup_of_le hlam ?_
      apply norm_transport hp0 (aemeasurable_const.mul ((hj lam).pow_const (1 / 2 : ℝ)))
        (fun y => (ENNReal.ofReal lam *
          jumps lam (fun r => R324.actualAngularTail K F r y) ^ (1 / 2 : ℝ)) ^ p)
      filter_upwards [he] with x hx
      change (ENNReal.ofReal lam * jumps lam (tail Ω f x) ^ (1/2:ℝ))^p ≤ _
      rw [jumps_congr (v := fun r => R324.actualAngularTail K F r (coord (n + 2) x)) hx lam]
  · refine ⟨P ∘ coord (n + 2), ?_, hP.comp_measurePreserving (coord_volume _), ?_⟩
    · filter_upwards [he, (coord_volume (n + 2)).quasiMeasurePreserving.ae hlim] with x hx hx'
      apply hx'.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hx r hr).symm
    · rw [eLpNorm_comp_measurePreserving hP.aestronglyMeasurable (coord_volume _)]
      exact hpn

def cp (p : ℝ) : ℝ :=
  1 + (R324.sourceNormCpq p 3).toReal + (R324.sourceMaxCp p ^ (1 / p)).toReal

lemma norm_majorant {c : ℝ≥0∞} {C : ℝ} (hc : c ≠ ⊤) (hle : c.toReal ≤ C) :
    c ≤ ENNReal.ofReal C := by
  simpa only [ENNReal.ofReal_toReal hc] using ENNReal.ofReal_le_ofReal hle

end PTZ.R324.Bridge

namespace PTZ.R324
open Bridge
set_option maxHeartbeats 2400000

/-- Theorem 2.1. The annular maximal function, variation, jumps and principal value
satisfy dimension-free bounds. Only the bound involving variation needs q. -/
theorem theorem_2_1 (p : ℝ) (hp : 1 < p) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ q : ℝ, 2 < q → ∃ Cpq : ℝ, 0 < Cpq ∧
      ∀ (d : ℕ) (_ : 2 ≤ d) (Ω : Direction d → ℂ) (f : Space d → ℂ),
        Angular Ω → MemLp f (ENNReal.ofReal p) volume →
        let A := lux Ω * eLpNorm f (ENNReal.ofReal p) volume
        (∀ᵐ x ∂volume, HasTails Ω f x) ∧
        maximalNorm p Ω f + variationNorm p q Ω f + jumpNorm p Ω f ≤ ENNReal.ofReal Cpq * A ∧
        maximalNorm p Ω f + jumpNorm p Ω f ≤ ENNReal.ofReal Cp * A ∧
        ∃ g : Space d → ℂ, (∀ᵐ x ∂volume, Tendsto (tail Ω f x) (𝓝[>] 0) (𝓝 (g x))) ∧
          MemLp g (ENNReal.ofReal p) volume ∧
          eLpNorm g (ENNReal.ofReal p) volume ≤ ENNReal.ofReal Cp * A := by
  have hp0 : 0 < p := by linarith
  refine ⟨cp p, by unfold cp; positivity, ?_⟩
  intro q hq
  refine ⟨1 + (R324.sourceNormCpq p q).toReal, by positivity, ?_⟩
  intro d hd Ω f hΩ hf
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨hall, g, hg, hmem, hbound⟩ := physical_estimates hp hq hΩ hf
  have hthree := (physical_estimates hp (by norm_num : (2 : ℝ) < 3) hΩ hf).1
  have hqC : R324.sourceNormCpq p q ≤ ENNReal.ofReal (1 + (R324.sourceNormCpq p q).toReal) :=
    norm_majorant (R324.sourceNormCpq_finite hp) (by linarith)
  have hC : R324.sourceNormCpq p 3 ≤ ENNReal.ofReal (cp p) :=
    norm_majorant (R324.sourceNormCpq_finite hp) (by
      unfold cp
      have hNN : 0 ≤ (R324.sourceMaxCp p ^ (1/p)).toReal := ENNReal.toReal_nonneg
      linarith)
  have hP : R324.sourceMaxCp p ^ (1 / p) ≤ ENNReal.ofReal (cp p) :=
    norm_majorant (ENNReal.rpow_ne_top_of_nonneg (by positivity) (R324.sourceMaxCp_finite p))
      (by unfold cp
          have hNN : 0 ≤ (R324.sourceNormCpq p 3).toReal := ENNReal.toReal_nonneg
          linarith)
  refine ⟨all_tails hp hΩ hf, hall.trans (mul_le_mul_left hqC _), ?_,
    g, hg, hmem, hbound.trans (mul_le_mul_left hP _)⟩
  exact (add_le_add le_self_add le_rfl).trans (hthree.trans (mul_le_mul_left hC _))

end PTZ.R324
