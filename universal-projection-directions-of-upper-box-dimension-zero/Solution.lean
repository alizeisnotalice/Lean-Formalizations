module

public import Mathlib
public import R339.FullOriginalPaper

@[expose] public section

/-! Universal Projection Directions of Upper Box Dimension Zero, Hexagon 2612.07287v2. -/

namespace PalomarR339

open MeasureTheory
open scoped ENNReal Classical

noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A plane is represented by its orthogonal projector, with the operator norm metric. -/
abbrev Grassmann (d k : ℕ) :=
  {P : Space d →L[ℝ] Space d //
    ∃ V : Submodule ℝ (Space d), Module.finrank ℝ V = k ∧ P = V.starProjection}

/-- The covering criterion for upper box dimension zero on a nonempty compact set. -/
def upperBoxZero {X : Type*} [MetricSpace X] (S : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
    ∃ C : Finset X, (C.card : ℝ) ≤ r ^ (-ε) ∧ ∀ x ∈ S, ∃ y ∈ C, dist x y < r

/-- The infimum over Borel sets of positive mass, denoted by d_* in Section 1. -/
def lowerHausdorffDim {d : ℕ} (σ : Measure (Space d)) : ℝ≥0∞ :=
  ⨅ (F : Set (Space d)) (_ : MeasurableSet F) (_ : 0 < σ F), dimH F

/-- Sections 2–3. All affine hyperplanes are allowed. -/
def singularAt {D : ℕ} (Θ : Set (Space D)) (θ : Space D) (β r : ℝ) : Prop :=
  ∃ u : Space D, ‖u‖ = 1 ∧ ∃ t : ℝ, ∀ x ∈ Θ, dist x θ < r →
    |inner ℝ u x - t| ≤ β * r

/-- Distinct dyadic radii between the resolution 2^(-j) and 1, inclusive. -/
def singularScales {D : ℕ} (Θ : Set (Space D)) (θ : Space D) (β : ℝ) (j ℓ : ℕ) : Prop :=
  ∃ I : Finset ℕ, ℓ ≤ I.card ∧ ∀ i ∈ I, i ≤ j ∧ singularAt Θ θ β ((2 : ℝ) ^ i)⁻¹

def base (B : ℕ) : ℝ := (2 : ℝ) ^ B

/-- Index n of A corresponds to the (n+1)-st digit after the radix point. -/
def digitPoint (D B : ℕ) (A : Set ℕ) (ω : ℕ × Fin D → ℝ) : Space D :=
  WithLp.toLp 2 (fun i : Fin D =>
    ∑' n : ℕ, if n ∈ A then ω (n, i) / (base B) ^ (n + 1) else 0)

/-- Independent fair choices of 0 and b-1, ignoring the choices at inactive levels. -/
def digitLaw (D B : ℕ) (A : Set ℕ) : Measure (Space D) :=
  (Measure.infinitePi (X := fun _ : ℕ × Fin D => ℝ)
    (fun _ => ProbabilityTheory.bernoulliMeasure (0 : ℝ) (base B - 1) unitInterval.half)).map
      (digitPoint D B A)

/-- Each length-M block contained in the first N levels meets A. -/
def blocksMeet (A : Set ℕ) (M N : ℕ) : Prop :=
  ∀ a : ℕ, a + M ≤ N → ∃ n ∈ A, a ≤ n ∧ n < a + M

def K (B M : ℕ) : ℕ := M * (B + 1)

def H (D B M : ℕ) : ℕ :=
  B * (M + 3) + ⌈Real.logb 2 (2 * Real.sqrt (D : ℝ))⌉₊ + 3

def c (D : ℕ) : ℝ := -Real.logb 2 (1 - 1 / (2 : ℝ) ^ D)

def beta (D B M : ℕ) : ℝ :=
  min (((base B) ^ M)⁻¹ / (32 * Real.sqrt (D : ℝ)))
    (min (c D / (K B M : ℝ)) (1 / 2))

def prefactor (D B M : ℕ) : ℝ := (2 : ℝ) ^ (beta D B M * (H D B M : ℝ))


namespace Transfer

open R339.Actual Metric Set
open scoped NNReal Topology
set_option maxHeartbeats 3500000

/-- The two coordinate conventions for the source Euclidean space. -/
def coords (d : ℕ) : Space d ≃L[ℝ] Param d :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)

lemma lower_map {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃L[ℝ] Y) (σ : Measure X) :
    lowerMeasureDim (σ.map e) = lowerMeasureDim σ := by
  have emb : MeasurableEmbedding e :=
    ⟨e.injective, e.continuous.measurable, fun ⦃S⦄ hS => by
      rw [show e '' S = e.symm ⁻¹' S by
        ext y
        constructor
        · rintro ⟨x,hx,rfl⟩
          simpa only [mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hx
        · intro hy
          exact ⟨e.symm y,hy,e.apply_symm_apply y⟩]
      exact e.symm.continuous.measurable hS⟩
  apply le_antisymm
  · refine le_iInf fun S => le_iInf fun hS => le_iInf fun hpos => ?_
    have hm : 0 < σ.map e (e '' S) := by
      rw [emb.map_apply, Set.preimage_image_eq _ e.injective]
      exact hpos
    exact (lowerMeasureDim_le _ (emb.measurableSet_image' hS) hm).trans_eq
      (e.dimH_image S)
  · refine le_iInf fun S => le_iInf fun hS => le_iInf fun hpos => ?_
    rw [emb.map_apply] at hpos
    exact (lowerMeasureDim_le _ (emb.measurable hS) hpos).trans_eq (e.dimH_preimage S)

/-- For a finite Borel measure on a second countable metric space an atom
would force a singleton of positive mass. -/
lemma noAtoms_of_points {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (h : ∀ x, μ {x} = 0) : NoAtoms μ := by
  refine ⟨fun S ha => ?_⟩
  let ρ := μ.restrict S
  have hpos : 0 < ρ univ := by simpa [ρ] using ha.pos
  obtain ⟨x, hx⟩ := Measure.nonempty_support (Measure.measure_univ_pos.mp hpos)
  have hsub : ρ.support ⊆ {x} := by
    intro y hy
    by_contra hne
    have hxy : x ≠ y := Ne.symm (show y ≠ x from hne)
    obtain ⟨U, V, hU, hV, hxU, hyV, hd⟩ := t2_separation hxy
    have hp := (Measure.mem_support_iff_forall x).mp hx _ (hU.mem_nhds hxU)
    have hq := (Measure.mem_support_iff_forall y).mp hy _ (hV.mem_nhds hyV)
    have he : ρ U = ρ univ := by
      change 0 < μ.restrict S U at hp
      rw [Measure.restrict_apply hU.measurableSet] at hp
      change μ.restrict S U = μ.restrict S univ
      rw [Measure.restrict_apply hU.measurableSet, Measure.restrict_apply_univ]
      exact (ha.measure_eq_zero_or_eq (Set.inter_subset_right (s := U) (t := S))).resolve_left hp.ne'
    have hle : ρ (U ∪ V) ≤ ρ univ := measure_mono (subset_univ _)
    rw [measure_union hd hV.measurableSet, he] at hle
    exact (ENNReal.lt_add_right (measure_ne_top ρ univ) hq.ne').not_ge hle
  have hpt : ρ {x} = 0 := by
    change μ.restrict S {x} = 0
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null Set.inter_subset_left (h x)
  have hfull : ∀ᵐ z ∂ρ, z ∈ ({x} : Set X) := by
    filter_upwards [Measure.support_mem_ae (μ := ρ)] with z hz using hsub hz
  have he : ρ ({x} ∩ univ) = ρ univ := Measure.measure_inter_eq_of_ae hfull
  rw [Set.inter_univ, hpt] at he
  exact hpos.ne he

variable {k m : ℕ}

abbrev Flat (k m : ℕ) := Param ((k+m)*(k+m))
abbrev Split (k m : ℕ) := (Fin k ⊕ Fin m) → ℝ

def join (k m : ℕ) : Split k m ≃ₗ[ℝ] Space (k+m) where
  toFun x := (coords (k+m)).symm (spatialUnindex x)
  invFun x := spatialReindex (coords (k+m) x)
  left_inv x := spatialReindex_right x
  right_inv x := by
    change (coords (k+m)).symm (spatialUnindex (spatialReindex (k:=k) (m:=m)
      (coords (k+m) x))) = x
    rw [spatialReindex_left, ContinuousLinearEquiv.symm_apply_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The flat matrix acts by conjugation with the coordinate reindexing. -/
def op (k m : ℕ) (p : Flat k m) : Space (k+m) →L[ℝ] Space (k+m) :=
  ((join k m).toLinearMap.comp (((matrixOfFlat (k:=k) (m:=m) p).mulVecLin).comp
    (join k m).symm.toLinearMap)).toContinuousLinearMap

lemma op_apply (p : Flat k m) (x : Space (k+m)) :
    op k m p x = (coords (k+m)).symm
      (orthogonalAction (k:=k) (m:=m) p (coords (k+m) x)) := rfl

def opLinear (k m : ℕ) : Flat k m →ₗ[ℝ] (Space (k+m) →L[ℝ] Space (k+m)) where
  toFun := op k m
  map_add' p q := by
    apply ContinuousLinearMap.ext
    intro x
    let e := join k m
    let P := matrixOfFlat (k:=k) (m:=m) p
    let Q := matrixOfFlat (k:=k) (m:=m) q
    change e ((P + Q).mulVec (e.symm x)) =
      e (P.mulVec (e.symm x)) + e (Q.mulVec (e.symm x))
    rw [Matrix.add_mulVec, map_add]
  map_smul' a p := by
    apply ContinuousLinearMap.ext
    intro x
    let e := join k m
    let P := matrixOfFlat (k:=k) (m:=m) p
    change e ((a • P).mulVec (e.symm x)) = a • e (P.mulVec (e.symm x))
    rw [Matrix.smul_mulVec, map_smul]

lemma op_injective (k m : ℕ) : Function.Injective (op k m) := by
  intro p q hpq
  have h : matrixOfFlat (k:=k) (m:=m) p = matrixOfFlat (k:=k) (m:=m) q := by
    apply Matrix.mulVec_injective
    funext v
    apply (join k m).injective
    have h' := DFunLike.congr_fun hpq (join k m v)
    change join k m ((matrixOfFlat (k:=k) (m:=m) p).mulVec
        ((join k m).symm (join k m v))) =
      join k m ((matrixOfFlat (k:=k) (m:=m) q).mulVec
        ((join k m).symm (join k m v))) at h'
    simpa only [LinearEquiv.symm_apply_apply] using h'
  funext z
  let ij := finProdFinEquiv.symm z
  have h' := congrFun (congrFun h (finSumFinEquiv.symm ij.1)) (finSumFinEquiv.symm ij.2)
  have hh : p (finProdFinEquiv ij)=q (finProdFinEquiv ij):=by simpa [matrixOfFlat] using h'
  rw [show finProdFinEquiv ij=z from finProdFinEquiv.apply_symm_apply z] at hh
  exact hh

lemma dot_split (x y : Space (k+m)) :
    inner ℝ x y = dotProduct ((join k m).symm x) ((join k m).symm y) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ i : Fin (k+m), y i * star (x i)) =
    ∑ i : Fin k ⊕ Fin m, x (finSumFinEquiv i) * y (finSumFinEquiv i)
  simpa only [star_trivial, mul_comm] using
    ((finSumFinEquiv (m:=k) (n:=m)).sum_comp (fun i => x i * y i)).symm

lemma op_plane (p : Flat k m) (hp : p ∈ GrassmannMatrices k m) :
    ∃ V : Submodule ℝ (Space (k+m)), Module.finrank ℝ V = k ∧
      op k m p = V.starProjection := by
  let A := matrixOfFlat (k:=k) (m:=m) p
  let e := join k m
  let V := A.mulVecLin.range.map e.toLinearMap
  refine ⟨V, (e.finrank_map_eq A.mulVecLin.range).trans
    (A.finrank_range_mulVecLin.trans hp.2.2), ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨A.mulVec (e.symm x), ⟨e.symm x, rfl⟩, rfl⟩
  · rintro w ⟨z, ⟨v, rfl⟩, rfl⟩
    rw [dot_split (k:=k) (m:=m)]
    have hw : e (A.mulVec v) = op k m p (e v) := by
      change e (A.mulVec v) = e (A.mulVec (e.symm (e v)))
      rw [LinearEquiv.symm_apply_apply]
    change dotProduct (e.symm (x - op k m p x)) (e.symm (e (A.mulVec v))) = 0
    rw [hw]
    exact orthogonalAction_orthogonality p hp (coords (k+m) x) (coords (k+m) (e v))

/-- Recenter each small closed ball in the covered set. Using radius r²
also absorbs the Lipschitz constant and gives strict open covers. -/
lemma box_image {D : ℕ} {S : Set (Param D)} (hS : UpperBoxZero S)
    {X : Type} [MetricSpace X] (f : S → X) {L : ℝ≥0} (hf : LipschitzWith L f)
    {T : Set X} (hT : T ⊆ Set.range f) : upperBoxZero T := by
  intro ε hε
  obtain ⟨r₁, hr₁, hcover⟩ := hS (ε/2) (by positivity)
  refine ⟨min (min r₁ 1) (1 / (2 * ((L : ℝ) + 1))), by positivity, ?_⟩
  intro r hr hr₀
  obtain ⟨hr₀', hrL⟩ := lt_min_iff.mp hr₀
  obtain ⟨hrr, hr1⟩ := lt_min_iff.mp hr₀'
  have hrr₂ : r ^ 2 < r₁ := by nlinarith [mul_lt_mul_of_pos_right hr1 hr]
  obtain ⟨C, hc, hcard⟩ := hcover (r^2) (by positivity) hrr₂
  let A := C.filter fun c => (S ∩ closedBall c (r^2)).Nonempty
  have hA (c : A) : ∃ z : S, dist z.val c.val ≤ r^2 := by
    obtain ⟨z,hz,hzc⟩ := (Finset.mem_filter.mp c.property).2
    exact ⟨⟨z,hz⟩, hzc⟩
  choose z hz using hA
  refine ⟨A.attach.image (fun c => f (z c)), ?_, ?_⟩
  · have hbound : (A.attach.image (fun c => f (z c))).card ≤ C.card :=
      Finset.card_image_le.trans (by
        rw [Finset.card_attach]
        exact Finset.card_le_card (Finset.filter_subset _ _))
    have hpow : (r^2) ^ (-(ε/2)) = r ^ (-ε) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
      push_cast
      ring_nf
    rw [hpow] at hcard
    exact (Nat.cast_le.mpr hbound).trans hcard
  · intro y hy
    obtain ⟨x, rfl⟩ := hT hy
    obtain ⟨c, hc'⟩ := Set.mem_iUnion.mp (hc x.property)
    obtain ⟨hcC, hxc⟩ := Set.mem_iUnion.mp hc'
    let a : A := ⟨c,Finset.mem_filter.mpr ⟨hcC,x.val,x.property,hxc⟩⟩
    refine ⟨f (z a), Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩, ?_⟩
    have hdist : dist x (z a) ≤ 2 * r^2 := by
      change dist x.val (z a).val ≤ _
      have hh : dist c (z a).val ≤ r^2 := (dist_comm _ _).le.trans (hz a)
      have hh' : dist x.val c ≤ r^2 := hxc
      linarith [dist_triangle x.val c (z a).val]
    refine (hf.dist_le_mul x (z a)).trans_lt
      ((mul_le_mul_of_nonneg_left hdist L.coe_nonneg).trans_lt ?_)
    rw [lt_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))] at hrL
    nlinarith [mul_lt_mul_of_pos_right hrL hr, sq_nonneg r]

/-- Transport each fixed source separately through the same embedded
compact support. This avoids any measurability assumption on the
exceptional set of directions. -/
theorem universal_sum (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    ∃ ν : Measure (Grassmann (k+m) k), IsProbabilityMeasure ν ∧ NoAtoms ν ∧
      IsCompact ν.support ∧ upperBoxZero ν.support ∧
      (∀ E : Set (Space (k+m)), AnalyticSet E →
        ∀ᵐ V ∂ν, dimH (V.val '' E) = min (k : ℝ≥0∞) (dimH E)) ∧
      (∀ σ : Measure (Space (k+m)), IsFiniteMeasure σ → σ ≠ 0 →
        ∀ᵐ V ∂ν, lowerHausdorffDim (σ.map V.val) = min (k : ℝ≥0∞) (lowerHausdorffDim σ)) := by
  obtain ⟨μ, ⟨hprob,hpts,hcompact,hbox,hplanes,hfull⟩,hmass,hset⟩ :=
    R339.CSWZ.actual_grassmann_full_law k m hk hm
  letI : IsProbabilityMeasure μ := hprob
  let S := lawSupport μ
  have hs : MeasurableSet S := hcompact.measurableSet
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hcompact
  letI : PolishSpace S := hcompact.isClosed.polishSpace
  let ρ : Measure S := μ.comap Subtype.val
  let f : S → Grassmann (k+m) k := fun p =>
    ⟨op k m p.val, op_plane p.val (hplanes p.property)⟩
  have hf : LipschitzWith ‖(opLinear k m).toContinuousLinearMap‖₊ f := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    exact (opLinear k m).toContinuousLinearMap.lipschitz.dist_le_mul p.val q.val
  have hi : Function.Injective f := by
    intro p q hpq
    exact Subtype.ext (op_injective k m (congrArg Subtype.val hpq))
  have he := hf.continuous.measurableEmbedding hi
  letI : IsProbabilityMeasure ρ := (MeasurableEmbedding.subtypeVal hs).isProbabilityMeasure_comap
    (by rw [Subtype.range_coe]; exact (mem_ae_iff_prob_eq_one hs).mpr hfull)
  let ν := ρ.map f
  have hrc : IsCompact (range f) := isCompact_range hf.continuous
  have hsub : ν.support ⊆ range f := by
    apply Measure.support_subset_of_isClosed hrc.isClosed
    change ∀ᵐ y ∂ρ.map f, y ∈ range f
    exact he.ae_map_iff.mpr (ae_of_all _ fun x => mem_range_self x)
  have hpts' (p : S) : ρ {p} = 0 := by
    change μ.comap (Subtype.val : S → Flat k m) {p} = 0
    rw [(MeasurableEmbedding.subtypeVal hs).comap_apply, image_singleton]
    exact hpts _
  refine ⟨ν, inferInstance, noAtoms_of_points ν ?_, hrc.of_isClosed_subset
    Measure.isClosed_support hsub, box_image hbox f hf hsub, ?_, ?_⟩
  · intro y
    change ρ.map f {y} = 0
    rw [he.map_apply]
    by_cases hy : y ∈ range f
    · obtain ⟨p,rfl⟩ := hy
      rw [show f ⁻¹' {f p} = {p} by ext q; simp [hi.eq_iff], hpts']
    · rw [show f ⁻¹' {y} = ∅ by
            ext q
            exact iff_of_false (fun h => hy ⟨q,h⟩) (Set.notMem_empty _), measure_empty]
  · intro E hE
    let e := coords (k+m)
    have ha := hset (e '' E) (hE.image_of_continuous e.continuous)
    apply he.ae_map_iff.mpr
    filter_upwards [(ae_restrict_iff_subtype hs).mp (ae_restrict_of_ae ha)] with p hp
    have him : (f p).val '' E =
        e.symm '' (orthogonalAction (k:=k) (m:=m) p.val '' (e '' E)) := by
      rw [Set.image_image, Set.image_image] <;> rfl
    rw [him, e.symm.dimH_image, hp, e.dimH_image]
  · intro σ hσ hn
    letI : IsFiniteMeasure σ := hσ
    let e := coords (k+m)
    have hpos : 0 < σ.map e univ := by
      rw [Measure.map_apply e.continuous.measurable MeasurableSet.univ, preimage_univ]
      exact Measure.measure_univ_pos.mpr hn
    have ha := hmass (σ.map e) (by infer_instance) hpos
    apply he.ae_map_iff.mpr
    filter_upwards [(ae_restrict_iff_subtype hs).mp (ae_restrict_of_ae ha)] with p hp
    let g := orthogonalAction (k:=k) (m:=m) p.val
    obtain ⟨_, hg⟩ := orthogonalAction_lipschitz (k:=k) (m:=m) p.val
    have him : σ.map (f p).val = ((σ.map e).map g).map e.symm := by
      rw [Measure.map_map e.symm.continuous.measurable hg.continuous.measurable,
          Measure.map_map (e.symm.continuous.measurable.comp hg.continuous.measurable)
            e.continuous.measurable] <;> rfl
    change lowerMeasureDim (σ.map (f p).val) = min (k : ℝ≥0∞) (lowerMeasureDim σ)
    rw [him, lower_map, hp, lower_map]

end Transfer

/-- Theorem 1.1. The same probability law works for each fixed source. -/
theorem universal_projection_directions (d k : ℕ) (hk : 1 ≤ k) (hkd : k < d) :
    ∃ ν : Measure (Grassmann d k), IsProbabilityMeasure ν ∧ NoAtoms ν ∧
      IsCompact ν.support ∧ upperBoxZero ν.support ∧
      (∀ E : Set (Space d), AnalyticSet E →
        ∀ᵐ V ∂ν, dimH (V.val '' E) = min (k : ℝ≥0∞) (dimH E)) ∧
      (∀ σ : Measure (Space d), IsFiniteMeasure σ → σ ≠ 0 →
        ∀ᵐ V ∂ν, lowerHausdorffDim (σ.map V.val) = min (k : ℝ≥0∞) (lowerHausdorffDim σ)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hkd.le
  subst d
  exact Transfer.universal_sum k m hk (by omega)


namespace Transfer

open R339.Actual R339.CSWZ ProbabilityTheory Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 3500000

/-- One level of independent fair bits has exactly the uniform word law. -/
def coin : Measure Bool := bernoulliMeasure false true unitInterval.half

instance coin_probability : IsProbabilityMeasure coin := by unfold coin; infer_instance

lemma coin_singleton (b : Bool) : coin {b} = (2 : ℝ≥0∞)⁻¹ := by
  have hhalf : (unitInterval.toNNReal unitInterval.half : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_half,
      one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  unfold coin
  cases b
  · rw [bernoulliMeasure_apply_singleton_left _ (by decide : false ≠ true), hhalf]
  · rw [bernoulliMeasure_apply_singleton_right _ (by decide : false ≠ true),
      unitInterval.symm_half, hhalf]

lemma uniform_word (D : ℕ) :
    wordMeasure D = Measure.infinitePi (fun _ : Fin D => coin) := by
  apply Measure.ext_of_singleton
  intro w
  rw [wordMeasure_singleton, Measure.infinitePi_singleton_of_fintype]
  simp [coin_singleton, ENNReal.rpow_neg, ENNReal.rpow_natCast, ENNReal.inv_pow]

variable {D B : ℕ}

/-- All levels are sampled, even when only a subsequence will be used. -/
def digitValue (B : ℕ) (v : Bool) : ℝ := if v then base B - 1 else 0

def sample (D B : ℕ) (ω : Paths D) (u : ℕ × Fin D) : ℝ :=
  digitValue B (ω u.1 u.2)

lemma sample_measurable (D B : ℕ) : Measurable (sample D B) := by
  have hd : Measurable (digitValue B) := measurable_of_finite _
  apply Measurable.of_eval
  intro u
  exact hd.comp ((measurable_pi_apply u.2).comp (measurable_pi_apply u.1))

lemma sample_law (D B : ℕ) : (pathMeasure D).map (sample D B) =
    Measure.infinitePi (X := fun _ : ℕ × Fin D => ℝ)
      (fun _ => bernoulliMeasure (0 : ℝ) (base B - 1) unitInterval.half) := by
  let e := (MeasurableEquiv.curry ℕ (Fin D) Bool).symm
  let f := fun (ω : ℕ × Fin D → Bool) (u : ℕ × Fin D) => digitValue B (ω u)
  have hd : Measurable (digitValue B) := measurable_of_finite _
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro u
    exact hd.comp (measurable_pi_apply u)
  have he : (pathMeasure D).map e = Measure.infinitePi (fun _ : ℕ × Fin D => coin) := by
    unfold pathMeasure
    rw [uniform_word D]
    exact Measure.infinitePi_map_curry_symm (fun (_ : ℕ) (_ : Fin D) => coin)
  have hcoin : coin.map (digitValue B) =
      bernoulliMeasure (0 : ℝ) (base B - 1) unitInterval.half := by
    unfold coin
    rw [map_bernoulliMeasure' _ _ hd] <;> rfl
  change (pathMeasure D).map (f ∘ e) = _
  rw [← Measure.map_map hf e.measurable, he]
  unfold f
  rw [Measure.infinitePi_map_pi (f := fun _ : ℕ × Fin D => digitValue B) _ (fun _ => hd)]
  simp_rw [hcoin]

/-- Discarding inactive levels is measure preserving, by cylinder probabilities. -/
def selectWords (D : ℕ) (n : ℕ → ℕ) (ω : Paths D) : Paths D := fun a => ω (n a)

lemma select_measurable (D : ℕ) (n : ℕ → ℕ) : Measurable (selectWords D n) :=
  Measurable.of_eval fun a => measurable_pi_apply (n a)

lemma select_law (D : ℕ) (n : ℕ → ℕ) (hn : Function.Injective n) :
    (pathMeasure D).map (selectWords D n) = pathMeasure D := by
  unfold pathMeasure
  apply Measure.eq_infinitePi
  intro s t ht
  let r := Function.invFun n
  have hr : Function.LeftInverse r n := Function.leftInverse_invFun hn
  let T := fun j => t (r j)
  have hT : ∀ j ∈ s.image n, MeasurableSet (T j) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    change MeasurableSet (t (r (n i)))
    rw [hr i]
    exact ht i hi
  have hpre : selectWords D n ⁻¹' Set.pi (s : Set ℕ) t =
      Set.pi (↑(s.image n) : Set ℕ) T := by
    ext ω
    simp only [mem_preimage, mem_pi, Finset.mem_coe]
    constructor
    · intro h j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      change ω (n i)∈t (r (n i))
      rw [hr i]
      exact h i hi
    · intro h i hi
      have HH:=h (n i) (Finset.mem_image_of_mem n hi)
      change ω (n i)∈t (r (n i)) at HH
      rw [hr i] at HH
      exact HH
  rw [Measure.map_apply (select_measurable D n) (MeasurableSet.pi s.countable_toSet ht),
    hpre, Measure.infinitePi_pi _ hT, Finset.prod_image hn.injOn]
  exact Finset.prod_congr rfl (fun i _ => by rw [show T (n i) = t i from congrArg t (hr i)])

lemma point_measurable (D B : ℕ) (A : Set ℕ) :
    Measurable (PalomarR339.digitPoint D B A) := by
  apply (coords D).symm.continuous.measurable.comp
    (f := fun ω : ℕ × Fin D → ℝ => fun i : Fin D =>
      ∑' n : ℕ, if n ∈ A then ω (n,i) / base B ^ (n+1) else 0)
  apply Measurable.of_eval
  intro i
  apply Measurable.tsum
  intro n
  by_cases hn : n ∈ A
  · simp only [if_pos hn]
    exact (measurable_pi_apply (n,i)).div_const _
  · simp only [if_neg hn]
    exact measurable_const

lemma sample_point (hb : 4 ≤ (2^B : ℕ)) {A : Set ℕ} (n : ℕ → ℕ)
    (hn : StrictMono n) (hA : range n = A) (ω : Paths D) :
    PalomarR339.digitPoint D B A (sample D B ω) =
      (coords D).symm (endpointPoint (2^B) (fun i => n i + 1) (selectWords D n ω)) := by
  apply (coords D).injective
  funext i
  let f := fun a : ℕ => if a ∈ A then sample D B ω (a,i) / base B ^ (a+1) else 0
  have hs : Function.support f ⊆ range n := by
    intro a ha
    rw [hA]
    by_contra h
    change f a ≠ 0 at ha
    exact ha (by simp [f,h])
  change (∑' a, f a) = ∑' a, endpointTerm (2^B) (fun i => n i + 1) (selectWords D n ω) i a
  rw [← hn.injective.tsum_eq (f := f) hs]
  apply tsum_congr
  intro a
  have ha : n a ∈ A := by rw [← hA]; exact mem_range_self a
  have hv : digitValue B (ω (n a) i) = (endpointDigitNat (2^B) (ω (n a) i) : ℝ) := by
    cases ω (n a) i <;>
      simp [digitValue, base, endpointDigitNat, Nat.cast_sub (show 1 ≤ (2^B : ℕ) by omega)]
  simp only [f, if_pos ha, sample, hv, endpointTerm, selectWords, baseInv, base, inv_pow,
    div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]

lemma digit_law_eq (D : ℕ) (hb : 4 ≤ (2^B : ℕ)) {A : Set ℕ} (n : ℕ → ℕ)
    (hn : StrictMono n) (hA : range n = A) :
    PalomarR339.digitLaw D B A =
      (endpointLaw (D:=D) (2^B) (fun i => n i + 1)).map (coords D).symm := by
  let N := fun i => n i + 1
  have hN : StrictMono N := fun _ _ h => Nat.succ_lt_succ (hn h)
  have hp := (endpointPoint_continuous (D:=D) hb N hN).measurable
  have he := (coords D).symm.continuous.measurable
  unfold PalomarR339.digitLaw endpointLaw
  rw [← sample_law, Measure.map_map (point_measurable D B A) (sample_measurable D B),
    Measure.map_map he hp]
  have hcomp : PalomarR339.digitPoint D B A ∘ sample D B =
      ((coords D).symm ∘ endpointPoint (2^B) N) ∘ selectWords D n :=
    funext (sample_point hb n hn hA)
  rw [hcomp, ← Measure.map_map (he.comp hp) (select_measurable D n), select_law D n hn.injective]

lemma endpoint_beta_eq (D B M : ℕ) : endpointBeta D B M = beta D B M := by
  simp only [endpointBeta, endpointGeomBeta, endpointC, endpointK, baseInv, beta, base, c, K,
    Real.logb, one_div, neg_div, Nat.cast_pow, Nat.cast_ofNat, inv_pow]

lemma endpoint_const_eq (D B M : ℕ) : endpointConst D B M = prefactor D B M := by
  rw [endpointConst, endpoint_beta_eq] <;> rfl

lemma coords_support (μ : Measure (Param D)) (x : Param D)
    (hx : (coords D).symm x ∈ (μ.map (coords D).symm).support) :
    x ∈ lawSupport μ := by
  intro r hr
  let e := coords D
  have hU : IsOpen (e ⁻¹' ball x r) := isOpen_ball.preimage e.continuous
  have hh := (Measure.mem_support_iff_forall _).mp hx _
    (hU.mem_nhds (show e.symm x ∈ e ⁻¹' ball x r by simp [hr]))
  rw [Measure.map_apply e.symm.continuous.measurable hU.measurableSet] at hh
  have hpre : e.symm ⁻¹' (e ⁻¹' ball x r) = ball x r := by ext z; simp
  rwa [hpre] at hh

lemma inner_coords (v x : Param D) :
    inner ℝ ((coords D).symm v) ((coords D).symm x) = scalarDot v x := by
  change inner ℝ (WithLp.toLp 2 v : Space D) (WithLp.toLp 2 x) = _
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, Pi.star_apply, star_trivial, scalarDot, mul_comm]

/-- The endpoint theorem counts every binary scale, including partial
base-b digits. There is no division of the scale index i by B here. -/
lemma transfer_scales {Θ : Set (Space D)} {x : Param D} {j ℓ : ℕ} {β : ℝ}
    (hs : singularScales Θ ((coords D).symm x) β j ℓ) :
    ℓ ≤ (endpointSingularScales ((coords D).symm ⁻¹' Θ) x j β).card := by
  obtain ⟨I, hI, hsing⟩ := hs
  refine hI.trans (Finset.card_le_card ?_)
  intro i hi
  obtain ⟨hij, u, hu, t, ht⟩ := hsing i hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hij), coords D u, t, ?_, ?_⟩
  · rw [euclideanDist_eq]
    change dist u (0 : Space D) = 1
    rwa [dist_zero_right]
  · intro y hy hdist
    rw [euclideanDist_eq, dyScale, inv_pow] at hdist
    have h := ht ((coords D).symm y) hy hdist
    rw [dyScale, inv_pow, ← inner_coords]
    exact h

end Transfer

set_option maxHeartbeats 3500000

/-- Lemma 3.1. A finite branching estimate, with singularity tested against Θ itself. -/
theorem finite_branching_estimate (D B M j ℓ : ℕ) (hD : 0 < D)
    (hb : 32 * Real.sqrt (D : ℝ) ≤ base B) (hM : 0 < M)
    (A : Set ℕ) (hA : A.Infinite) (hblocks : blocksMeet A M (j / B))
    (Θ : Set (Space D)) (hΘ : MeasurableSet Θ) (hsub : Θ ⊆ (digitLaw D B A).support)
    (hsing : ∀ θ ∈ Θ, singularScales Θ θ (beta D B M) j ℓ) :
    digitLaw D B A Θ ≤
      ENNReal.ofReal (prefactor D B M * (2 : ℝ) ^ (-(beta D B M * (ℓ : ℝ)))) := by
  let n := Nat.nth (fun i => i ∈ A)
  have hn : StrictMono n := Nat.nth_strictMono (p := fun i => i ∈ A) hA
  have hrange : Set.range n = A := Nat.range_nth_of_infinite (p := fun i => i ∈ A) hA
  let N := fun i => n i + 1
  have hN : StrictMono N := fun _ _ h => Nat.succ_lt_succ (hn h)
  have hgap : ∀ a : ℕ, a + M ≤ j/B → ∃ i, a < N i ∧ N i ≤ a + M := by
    intro a ha
    obtain ⟨u,hu,hl,hr⟩ := hblocks a ha
    obtain ⟨i,rfl⟩ := (show u ∈ Set.range n by rwa [hrange])
    exact ⟨i, Nat.lt_succ_of_le hl, Nat.succ_le_of_lt hr⟩
  have hb' : 32 * Real.sqrt (D : ℝ) ≤ ((2^B : ℕ) : ℝ) := by simpa [base] using hb
  have hb4 : 4 ≤ (2^B : ℕ) := by
    have hd : 1 ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
    have hs : 1 ≤ Real.sqrt (D : ℝ) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hd
    have hh : 4 ≤ ((2^B : ℕ) : ℝ) := by linarith
    exact_mod_cast hh
  let e := Transfer.coords D
  have he := e.symm.continuous.measurable
  rw [Transfer.digit_law_eq D hb4 n hn hrange] at hsub ⊢
  rw [Measure.map_apply he hΘ]
  have hs : e.symm ⁻¹' Θ ⊆ R339.Actual.lawSupport (R339.Actual.endpointLaw (2^B) N) :=
    fun x hx => Transfer.coords_support _ _ (hsub hx)
  have hcount : ∀ x ∈ e.symm ⁻¹' Θ,
      ℓ ≤ (R339.Actual.endpointSingularScales (e.symm ⁻¹' Θ) x j
        (R339.Actual.endpointBeta D B M)).card := by
    intro x hx
    rw [Transfer.endpoint_beta_eq]
    exact Transfer.transfer_scales (hsing (e.symm x) hx)
  have h := R339.Actual.manuscript_lemma_3_1 hD hM hb' N hN (Nat.succ_pos _) hgap
    ℓ (e.symm ⁻¹' Θ) (he hΘ) hs hcount
  rw [Transfer.endpoint_const_eq, Transfer.endpoint_beta_eq, neg_mul] at h
  exact h

end

end PalomarR339
